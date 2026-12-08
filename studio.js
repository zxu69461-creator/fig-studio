/* ==========================================================================
   Figure Review Studio — Zero-Plaintext Envelope-Encrypted Client Runtime
   - Strict CSP compatible (zero inline scripts / handlers, zero external CDNs)
   - Catalog (./data/c.enc):  FSC1 | iter(u32be) | salt(16) | iv(12) | flags(1) | AES-256-GCM(AAD=hdr)
   - Blobs   (./data/<id>.enc): FSB1 | iv(12) | flags(1) | AES-256-GCM(AAD=hdr)
   - Memory-safe blob URL tracking: revoked on page switch & immediately on lock
   - Optional encrypted cloud write-back to a private GitHub repo (single-repo PAT
     encrypted at rest in localStorage using a KEK-derived storage key)
   ========================================================================== */
(function () {
  "use strict";

  const CATALOG_URL = "./data/c.enc";
  const SESSION_KEK_KEY = "fs_tab_kek_v1";
  const THEME_KEY = "fs_theme_v1";
  const STATE_PREFIX = "fs_draft_v1_";
  const PAT_KEY = "fs_enc_pat_v1";
  const FLAG_GZIP = 0x01;
  const IDLE_LOCK_MS = 60 * 60 * 1000; // 60 minutes inactivity auto-lock

  const APP = {
    kekRaw: null,         // Uint8Array(32) held in RAM while unlocked
    storageKey: null,     // CryptoKey for optional encrypted local PAT
    catalog: null,        // Decrypted catalog object
    pages: [],
    activeSlug: null,
    activeEntry: null,
    activeSpec: null,
    assetUrls: new Map(), // asset_key -> blob: URL (revoked on switch/lock)
    assetBusy: 0,
    assetTotal: 0,
    assetDone: 0,
    state: { picks: {}, group_notes: {}, note: "", submitted: false },
    curIdx: 0,
    viewMode: "single",   // "single" | "byfig" | "summary"
    pvMode: "auto",       // "auto" | "<fid>" | "all"
    lbScale: 1,
    lbMode: "img",
    failedTries: 0,
    idleTimer: null,
    toastTimer: null,
    pendingSlug: null,
    openSeq: 0,
    patCache: null,       // Decrypted single-repo fine-grained PAT in RAM only
  };

  const $ = (id) => document.getElementById(id);

  function esc(s) {
    return String(s ?? "").replace(/[&<>"']/g, (m) => ({
      "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
    }[m]));
  }

  function showToast(msg, ms = 2400) {
    const el = $("toast");
    if (!el || !msg) return;
    el.textContent = msg;
    el.hidden = false;
    clearTimeout(APP.toastTimer);
    APP.toastTimer = setTimeout(() => { el.hidden = true; }, ms);
  }

  /* ---------------- Theme ---------------- */
  function initTheme() {
    let t = "light";
    try {
      const saved = localStorage.getItem(THEME_KEY);
      if (saved === "dark" || saved === "light") t = saved;
      else if (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) t = "dark";
    } catch (_) {}
    document.documentElement.dataset.theme = t;
  }

  function toggleTheme() {
    const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
    document.documentElement.dataset.theme = next;
    try { localStorage.setItem(THEME_KEY, next); } catch (_) {}
  }

  /* ---------------- Base64 / Binary helpers ---------------- */
  function b64ToBytes(b64) {
    const bin = atob(b64.replace(/\s+/g, ""));
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function bytesToB64(bytes) {
    let bin = "";
    const chunk = 0x8000;
    for (let i = 0; i < bytes.length; i += chunk) {
      bin += String.fromCharCode.apply(null, bytes.subarray(i, i + chunk));
    }
    return btoa(bin);
  }

  function bytesToAscii(bytes, start, len) {
    let s = "";
    for (let i = 0; i < len; i++) s += String.fromCharCode(bytes[start + i]);
    return s;
  }

  async function maybeGunzip(plainBuf, flags) {
    if ((flags & FLAG_GZIP) === 0) return new Uint8Array(plainBuf);
    if (typeof DecompressionStream === "undefined") {
      throw new Error("当前浏览器不支持 gzip 解压，请升级至较新版本 Chrome / Safari / Edge / Firefox。");
    }
    const ds = new DecompressionStream("gzip");
    const stream = new Blob([plainBuf]).stream().pipeThrough(ds);
    const out = await new Response(stream).arrayBuffer();
    return new Uint8Array(out);
  }

  /* ---------------- WebCrypto Envelope Decryption ---------------- */
  async function deriveKekRaw(password, salt, iterations) {
    if (!window.crypto || !window.crypto.subtle) {
      throw new Error("WebCrypto 不可用，请确保通过 HTTPS 访问本页面。");
    }
    const enc = new TextEncoder();
    const baseKey = await crypto.subtle.importKey(
      "raw", enc.encode(password), "PBKDF2", false, ["deriveBits"]
    );
    const bits = await crypto.subtle.deriveBits(
      { name: "PBKDF2", hash: "SHA-256", salt, iterations },
      baseKey,
      256
    );
    return new Uint8Array(bits);
  }

  async function deriveStorageKey(kekRaw) {
    // Domain-separated key via SHA-256("fs-local-pat-v1" || kekRaw)
    const tag = new TextEncoder().encode("fs-local-pat-v1:");
    const buf = new Uint8Array(tag.length + kekRaw.length);
    buf.set(tag, 0);
    buf.set(kekRaw, tag.length);
    const digest = await crypto.subtle.digest("SHA-256", buf);
    return crypto.subtle.importKey("raw", digest, { name: "AES-GCM" }, false, ["encrypt", "decrypt"]);
  }

  function parseCatalogHeader(buf) {
    const u8 = new Uint8Array(buf);
    if (u8.length < 37 + 16 || bytesToAscii(u8, 0, 4) !== "FSC1") {
      throw new Error("加密目录格式异常。");
    }
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    const iterations = dv.getUint32(4, false);
    const salt = u8.subarray(8, 24);
    const iv = u8.subarray(24, 36);
    const flags = u8[36];
    const aad = u8.subarray(0, 37);
    const ct = u8.subarray(37);
    return { iterations, salt, iv, flags, aad, ct };
  }

  async function decryptCatalogWithKek(buf, kekRaw) {
    const h = parseCatalogHeader(buf);
    const key = await crypto.subtle.importKey("raw", kekRaw, { name: "AES-GCM" }, false, ["decrypt"]);
    const plain = await crypto.subtle.decrypt(
      { name: "AES-GCM", iv: h.iv, additionalData: h.aad },
      key,
      h.ct
    );
    const raw = await maybeGunzip(plain, h.flags);
    return JSON.parse(new TextDecoder().decode(raw));
  }

  async function decryptBlobBytes(buf, dekB64) {
    const u8 = new Uint8Array(buf);
    if (u8.length < 17 + 16 || bytesToAscii(u8, 0, 4) !== "FSB1") {
      throw new Error("加密数据块格式异常。");
    }
    const iv = u8.subarray(4, 16);
    const flags = u8[16];
    const aad = u8.subarray(0, 17);
    const ct = u8.subarray(17);
    const dek = b64ToBytes(dekB64);
    const key = await crypto.subtle.importKey("raw", dek, { name: "AES-GCM" }, false, ["decrypt"]);
    const plain = await crypto.subtle.decrypt(
      { name: "AES-GCM", iv, additionalData: aad },
      key,
      ct
    );
    return maybeGunzip(plain, flags);
  }

  async function encryptBlobBytes(plainU8, dekB64) {
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const header = new Uint8Array(17);
    header[0] = 0x46; header[1] = 0x53; header[2] = 0x42; header[3] = 0x31; // "FSB1"
    header.set(iv, 4);
    header[16] = 0x00; // raw UTF-8 JSON
    const dek = b64ToBytes(dekB64);
    const key = await crypto.subtle.importKey("raw", dek, { name: "AES-GCM" }, false, ["encrypt"]);
    const ct = new Uint8Array(
      await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: header }, key, plainU8)
    );
    const out = new Uint8Array(header.length + ct.length);
    out.set(header, 0);
    out.set(ct, header.length);
    return out;
  }

  async function fetchCatalogBuffer() {
    const resp = await fetch(`${CATALOG_URL}?t=${Date.now()}`, { cache: "no-store" });
    if (!resp.ok) throw new Error(`无法加载加密目录（HTTP ${resp.status}）。`);
    return resp.arrayBuffer();
  }

  /* ---------------- Idle Auto-Lock & Memory Cleanup ---------------- */
  function revokeAllAssets() {
    for (const url of APP.assetUrls.values()) {
      try { URL.revokeObjectURL(url); } catch (_) {}
    }
    APP.assetUrls.clear();
  }

  function resetIdleTimer() {
    if (!APP.kekRaw) return;
    clearTimeout(APP.idleTimer);
    APP.idleTimer = setTimeout(() => {
      lockStudio("已超过 60 分钟无操作，出于安全考虑已自动锁定。");
    }, IDLE_LOCK_MS);
  }

  function lockStudio(reasonMsg) {
    APP.openSeq += 1;
    clearTimeout(APP.idleTimer);
    if (APP.kekRaw) APP.kekRaw.fill(0);
    APP.kekRaw = null;
    APP.storageKey = null;
    APP.patCache = null;
    APP.catalog = null;
    APP.pages = [];
    APP.activeSlug = null;
    APP.activeEntry = null;
    APP.activeSpec = null;
    revokeAllAssets();
    try { sessionStorage.removeItem(SESSION_KEK_KEY); } catch (_) {}
    $("contentCol").innerHTML = "";
    $("navList").innerHTML = "";
    $("stickyBar").hidden = true;
    $("appRoot").hidden = true;
    $("submitModal").hidden = true;
    $("syncModal").hidden = true;
    closeLightbox();
    $("lockView").hidden = false;
    $("pwdInput").value = "";
    if (reasonMsg) {
      $("lockError").textContent = reasonMsg;
      $("lockError").hidden = false;
    } else {
      $("lockError").hidden = true;
    }
    $("pwdInput").focus();
  }

  /* ---------------- Optional Encrypted Local PAT ---------------- */
  async function loadStoredPat() {
    APP.patCache = null;
    if (!APP.storageKey) return null;
    let raw = null;
    try { raw = localStorage.getItem(PAT_KEY); } catch (_) {}
    if (!raw) return null;
    try {
      const obj = JSON.parse(raw);
      const iv = b64ToBytes(obj.iv);
      const ct = b64ToBytes(obj.ct);
      const pt = await crypto.subtle.decrypt({ name: "AES-GCM", iv }, APP.storageKey, ct);
      APP.patCache = new TextDecoder().decode(pt).trim() || null;
      return APP.patCache;
    } catch (_) {
      return null;
    }
  }

  async function saveStoredPat(pat) {
    if (!APP.storageKey) return;
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const ct = new Uint8Array(
      await crypto.subtle.encrypt({ name: "AES-GCM", iv }, APP.storageKey, new TextEncoder().encode(pat))
    );
    localStorage.setItem(PAT_KEY, JSON.stringify({ iv: bytesToB64(iv), ct: bytesToB64(ct) }));
    APP.patCache = pat;
    updateSyncFoot();
  }

  function clearStoredPat() {
    try { localStorage.removeItem(PAT_KEY); } catch (_) {}
    APP.patCache = null;
    updateSyncFoot();
  }

  function getPicksRepo() {
    return (APP.catalog && APP.catalog.picks_repo) ? String(APP.catalog.picks_repo).trim() : "";
  }

  function updateSyncFoot() {
    const el = $("syncStatusFoot");
    if (!el) return;
    const repo = getPicksRepo();
    if (APP.patCache && repo) {
      el.textContent = "回传模式：私有仓 AES 加密自动回传";
    } else {
      el.textContent = "回传模式：本地摘要复制（可选云回传）";
    }
  }

  async function pushEncryptedPickToCloud(entry, payload) {
    const repo = getPicksRepo();
    if (!APP.patCache || !repo || !entry || !entry.pick_dek || !entry.opaque_id) {
      return { ok: false, skipped: true };
    }
    const path = `picks/${entry.opaque_id}.enc`;
    const apiUrl = `https://api.github.com/repos/${repo}/contents/${path}`;
    const headers = {
      "Authorization": `Bearer ${APP.patCache}`,
      "Accept": "application/vnd.github+json",
      "X-GitHub-Api-Version": "2022-11-28",
    };
    let sha = undefined;
    try {
      const check = await fetch(`${apiUrl}?t=${Date.now()}`, { headers, cache: "no-store" });
      if (check.ok) {
        const info = await check.json();
        sha = info.sha;
      }
    } catch (_) {}

    const plain = new TextEncoder().encode(JSON.stringify(payload));
    const cipher = await encryptBlobBytes(plain, entry.pick_dek);
    const body = {
      message: `Update encrypted pick ${entry.opaque_id}`,
      content: bytesToB64(cipher),
    };
    if (sha) body.sha = sha;
    const put = await fetch(apiUrl, {
      method: "PUT",
      headers: Object.assign({ "Content-Type": "application/json" }, headers),
      body: JSON.stringify(body),
    });
    if (!put.ok) {
      const errTxt = await put.text().catch(() => "");
      return { ok: false, status: put.status, error: errTxt.slice(0, 180) };
    }
    return { ok: true };
  }

  async function pullEncryptedPickFromCloud(entry) {
    const repo = getPicksRepo();
    if (!APP.patCache || !repo || !entry || !entry.pick_dek || !entry.opaque_id) return null;
    const apiUrl = `https://api.github.com/repos/${repo}/contents/picks/${entry.opaque_id}.enc?t=${Date.now()}`;
    try {
      const resp = await fetch(apiUrl, {
        headers: {
          "Authorization": `Bearer ${APP.patCache}`,
          "Accept": "application/vnd.github+json",
          "X-GitHub-Api-Version": "2022-11-28",
        },
        cache: "no-store",
      });
      if (!resp.ok) return null;
      const obj = await resp.json();
      if (!obj.content) return null;
      const encBytes = b64ToBytes(obj.content);
      const plainBytes = await decryptBlobBytes(encBytes.buffer, entry.pick_dek);
      return JSON.parse(new TextDecoder().decode(plainBytes));
    } catch (_) {
      return null;
    }
  }

  /* ---------------- Hash Routing (fragment never sent over HTTP) ---------------- */
  function readHashSlug() {
    const h = location.hash || "";
    const m = h.match(/^#\/p\/([^/?#]+)/);
    return m ? decodeURIComponent(m[1]) : null;
  }

  function writeHashSlug(slug) {
    try {
      history.replaceState(null, "", `#/p/${encodeURIComponent(slug)}`);
    } catch (_) {}
  }

  /* ---------------- Unlock Flow ---------------- */
  async function enterPortal(catalog, kekRaw, saveTabSession) {
    APP.kekRaw = kekRaw;
    APP.storageKey = await deriveStorageKey(kekRaw);
    APP.catalog = catalog;
    APP.pages = (catalog.pages || []).slice();
    APP.pages.sort((a, b) => String(b.updated_at || "").localeCompare(String(a.updated_at || "")));
    APP.pages.sort((a, b) => Number(Boolean(a.archived)) - Number(Boolean(b.archived)));

    if (saveTabSession) {
      try {
        sessionStorage.setItem(SESSION_KEK_KEY, bytesToB64(kekRaw));
      } catch (_) {}
    } else {
      try { sessionStorage.removeItem(SESSION_KEK_KEY); } catch (_) {}
    }

    await loadStoredPat();
    updateSyncFoot();

    const built = catalog.built_at ? catalog.built_at.replace("T", " ").slice(0, 16) + " UTC" : "";
    $("catalogMeta").textContent = built ? `已更新 ${built}` : "E2E Encrypted";

    $("lockView").hidden = true;
    $("appRoot").hidden = false;
    resetIdleTimer();
    renderSidebar();

    const target = APP.pendingSlug || readHashSlug();
    APP.pendingSlug = null;
    if (target && APP.pages.some((p) => p.slug === target || p.opaque_id === target)) {
      const hit = APP.pages.find((p) => p.slug === target || p.opaque_id === target);
      await openPage(hit.slug, true);
    } else if (APP.pages.length > 0) {
      const first = APP.pages.find((p) => !p.archived) || APP.pages[0];
      await openPage(first.slug, true);
    } else {
      $("stickyBar").hidden = true;
      $("contentCol").innerHTML = `<div class="empty-msg">当前暂无已推送的作图选择页。</div>`;
    }
  }

  async function tryResumeTabSession() {
    let savedB64 = null;
    try { savedB64 = sessionStorage.getItem(SESSION_KEK_KEY); } catch (_) {}
    if (!savedB64) return false;
    try {
      const kekRaw = b64ToBytes(savedB64);
      if (kekRaw.length !== 32) return false;
      const buf = await fetchCatalogBuffer();
      const cat = await decryptCatalogWithKek(buf, kekRaw);
      await enterPortal(cat, kekRaw, true);
      return true;
    } catch (_) {
      try { sessionStorage.removeItem(SESSION_KEK_KEY); } catch (_) {}
      return false;
    }
  }

  async function handleUnlockSubmit(ev) {
    ev.preventDefault();
    const pwd = $("pwdInput").value.trim();
    if (!pwd) return;
    const btn = $("unlockBtn");
    const btnTxt = $("unlockBtnText");
    const errEl = $("lockError");
    errEl.hidden = true;
    btn.disabled = true;
    btnTxt.textContent = "正在派生密钥并解密…";

    try {
      const buf = await fetchCatalogBuffer();
      const h = parseCatalogHeader(buf);
      const kekRaw = await deriveKekRaw(pwd, h.salt, h.iterations);
      const cat = await decryptCatalogWithKek(buf, kekRaw);
      APP.failedTries = 0;
      await enterPortal(cat, kekRaw, $("rememberTab").checked);
    } catch (e) {
      APP.failedTries += 1;
      const waitSec = Math.min(8, Math.pow(2, Math.max(0, APP.failedTries - 2)));
      const isAuth = e && (e.name === "OperationError" || String(e.message || "").includes("decrypt"));
      errEl.textContent = isAuth
        ? `密码错误或密文校验失败（第 ${APP.failedTries} 次）。`
        : String(e.message || e);
      errEl.hidden = false;
      const card = $("lockCard");
      card.classList.remove("shake");
      void card.offsetWidth;
      card.classList.add("shake");
      if (APP.failedTries >= 2) {
        await new Promise((r) => setTimeout(r, waitSec * 1000));
      }
      $("pwdInput").select();
    } finally {
      btn.disabled = false;
      btnTxt.textContent = "本地解密进入";
    }
  }

  async function refreshCatalog() {
    if (!APP.kekRaw) return;
    try {
      showToast("正在拉取最新加密目录…", 1600);
      const buf = await fetchCatalogBuffer();
      const cat = await decryptCatalogWithKek(buf, APP.kekRaw);
      const cur = APP.activeSlug;
      APP.pendingSlug = cur;
      await enterPortal(cat, APP.kekRaw, Boolean(sessionStorage.getItem(SESSION_KEK_KEY)));
      showToast("目录已刷新", 1800);
    } catch (e) {
      if (e && e.name === "OperationError") {
        lockStudio("远端访问密码已轮换，请使用新密码重新解锁。");
      } else {
        showToast("刷新失败：" + (e.message || e), 3000);
      }
    }
  }

  /* ---------------- Local Draft State ---------------- */
  function readLocalState(opaqueId) {
    try {
      const s = localStorage.getItem(STATE_PREFIX + opaqueId);
      if (s) return JSON.parse(s);
    } catch (_) {}
    return null;
  }

  function writeLocalState(opaqueId, st) {
    try {
      localStorage.setItem(STATE_PREFIX + opaqueId, JSON.stringify(st));
    } catch (_) {}
  }

  function isSubmittedFor(entry) {
    const loc = readLocalState(entry.opaque_id);
    return Boolean((loc && loc.submitted) || entry.submitted);
  }

  /* ---------------- Sidebar ---------------- */
  function renderSidebar() {
    const q = ($("searchBox").value || "").trim().toLowerCase();
    const list = $("navList");
    const grouped = new Map();
    for (const p of APP.pages) {
      const hay = `${p.project || ""} ${p.stage || ""} ${p.title || ""} ${p.slug || ""}`.toLowerCase();
      if (q && !hay.includes(q)) continue;
      const proj = p.project || "general";
      if (!grouped.has(proj)) grouped.set(proj, []);
      grouped.get(proj).push(p);
    }
    let html = "";
    for (const [proj, items] of grouped.entries()) {
      html += `<div class="proj-label">${esc(proj)}</div>`;
      for (const p of items) {
        const act = p.slug === APP.activeSlug ? "active" : "";
        const sub = isSubmittedFor(p);
        const bd = sub
          ? `<span class="badge badge-done">已提交</span>`
          : `<span class="badge badge-pending">待拍板</span>`;
        html += `<button class="nav-item ${act}" type="button" data-action="open-page" data-slug="${esc(p.slug)}">
          <div class="nav-top"><span class="nav-title">${esc(p.title)}</span>${bd}</div>
          <div class="nav-meta">${esc(p.stage || "")} &middot; ${esc((p.updated_at || "").slice(0, 10))}</div>
        </button>`;
      }
    }
    list.innerHTML = html || `<div class="empty-msg" style="padding:16px">无匹配页面</div>`;
  }

  /* ---------------- Open & Lazy-Decrypt Page ---------------- */
  function groupFig(g, figIds) {
    return g.fig || g.figure || figIds[0] || "fig1";
  }

  function assetSrc(key) {
    if (!key) return "";
    return APP.assetUrls.get(key) || "";
  }

  async function decryptAssetsInPool(assetMap, seq) {
    const entries = Object.entries(assetMap || {});
    APP.assetTotal = entries.length;
    APP.assetDone = 0;
    APP.assetBusy = entries.length;
    if (entries.length === 0) return;

    // Prioritize current group + companion layout assets first
    const sp = APP.activeSpec;
    const prio = new Set();
    const g0 = (sp.groups || [])[APP.curIdx] || (sp.groups || [])[0];
    if (g0) {
      for (const o of g0.options || []) {
        if (o.fig_asset) prio.add(o.fig_asset);
        if (o.ref_asset) prio.add(o.ref_asset);
      }
    }
    for (const ly of Object.values(sp.layouts || {})) {
      for (const bx of ly.boxes || []) {
        if (bx.fixed_asset) prio.add(bx.fixed_asset);
      }
    }
    entries.sort((a, b) => Number(prio.has(b[0])) - Number(prio.has(a[0])));

    let cursor = 0;
    let rafQueued = false;
    function schedulePatch() {
      if (rafQueued || seq !== APP.openSeq) return;
      rafQueued = true;
      requestAnimationFrame(() => {
        rafQueued = false;
        if (seq !== APP.openSeq) return;
        patchDecryptedImages();
      });
    }

    async function worker() {
      while (cursor < entries.length && seq === APP.openSeq) {
        const idx = cursor++;
        const [key, meta] = entries[idx];
        try {
          const resp = await fetch(`./data/${meta.blob}.enc`, { cache: "force-cache" });
          if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
          const buf = await resp.arrayBuffer();
          if (seq !== APP.openSeq) return;
          const plain = await decryptBlobBytes(buf, meta.dek);
          if (seq !== APP.openSeq) return;
          const url = URL.createObjectURL(new Blob([plain], { type: meta.mime || "image/png" }));
          APP.assetUrls.set(key, url);
        } catch (err) {
          APP.assetUrls.set(key, "");
        } finally {
          APP.assetDone += 1;
          APP.assetBusy = Math.max(0, APP.assetTotal - APP.assetDone);
          schedulePatch();
        }
      }
    }

    const workers = [];
    const nConc = Math.min(4, entries.length);
    for (let i = 0; i < nConc; i++) workers.push(worker());
    await Promise.all(workers);
    if (seq === APP.openSeq) patchDecryptedImages();
  }

  function patchDecryptedImages() {
    const pill = $("decryptPill");
    if (pill) {
      if (APP.assetDone < APP.assetTotal) {
        pill.textContent = `解密图片 ${APP.assetDone}/${APP.assetTotal}`;
        pill.hidden = false;
      } else {
        pill.hidden = true;
      }
    }
    document.querySelectorAll("[data-asset-key]").forEach((el) => {
      const k = el.getAttribute("data-asset-key");
      const url = APP.assetUrls.get(k);
      if (!url) return;
      if (el.tagName === "IMG") {
        if (el.getAttribute("src") !== url) {
          el.setAttribute("src", url);
          el.hidden = false;
          const ph = el.parentElement?.querySelector(".img-placeholder");
          if (ph) ph.hidden = true;
        }
      } else if (el.tagName === "image") {
        if (el.getAttribute("href") !== url) el.setAttribute("href", url);
      }
    });
  }

  async function openPage(slug, updateHash) {
    const entry = APP.pages.find((p) => p.slug === slug);
    if (!entry) return;
    const seq = ++APP.openSeq;
    revokeAllAssets();
    APP.activeSlug = slug;
    APP.activeEntry = entry;
    APP.activeSpec = null;
    APP.curIdx = 0;
    APP.viewMode = "single";
    APP.pvMode = "auto";
    if (updateHash) writeHashSlug(slug);
    renderSidebar();
    $("contentCol").innerHTML = `<div class="empty-msg">正在本地解密页面配置与图片…</div>`;
    $("stickyBar").hidden = true;

    try {
      const resp = await fetch(`./data/${entry.spec_blob}.enc?t=${encodeURIComponent(entry.updated_at || "1")}`, {
        cache: "no-store",
      });
      if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
      const buf = await resp.arrayBuffer();
      if (seq !== APP.openSeq) return;
      const raw = await decryptBlobBytes(buf, entry.spec_dek);
      if (seq !== APP.openSeq) return;
      const spec = JSON.parse(new TextDecoder().decode(raw));
      APP.activeSpec = spec;

      // Merge state: baseline from catalog < localStorage draft < optional cloud encrypted pick (if newer)
      let st = Object.assign({ picks: {}, group_notes: {}, note: "", submitted: false }, entry.initial_state || {});
      const loc = readLocalState(entry.opaque_id);
      if (loc && (!st.saved_at || (loc.saved_at || "") >= st.saved_at)) {
        st = Object.assign({}, st, loc);
      }
      if (APP.patCache) {
        const cloud = await pullEncryptedPickFromCloud(entry);
        if (seq !== APP.openSeq) return;
        if (cloud && (!st.saved_at || (cloud.saved_at || "") >= (st.saved_at || ""))) {
          st = Object.assign({}, st, cloud);
          writeLocalState(entry.opaque_id, st);
        }
      }
      if (!st.picks) st.picks = {};
      if (!st.group_notes) st.group_notes = {};
      for (const g of spec.groups || []) {
        if (!st.picks[g.id]) {
          const rec = (g.options || []).find((o) => o.recommended) || (g.options || [])[0];
          if (rec) st.picks[g.id] = rec.id;
        }
      }
      APP.state = st;
      renderActive();
      decryptAssetsInPool(spec._enc_assets || {}, seq);
    } catch (err) {
      $("contentCol").innerHTML = `<div class="empty-msg">解密失败：${esc(err.message || err)}</div>`;
    }
  }

  /* ---------------- To-Scale Live Figure SVG Preview ---------------- */
  function buildFigureSvg(fid, activePid) {
    const sp = APP.activeSpec;
    const L = sp?.layouts?.[fid];
    if (!L) return "";
    const groupsById = new Map((sp.groups || []).map((g) => [g.id, g]));
    let inner = `<rect x="0" y="0" width="${L.W}" height="${L.H}" fill="#ffffff"/>`;
    (L.boxes || []).forEach((bx, idx) => {
      const isHere = bx.id === activePid;
      const g = groupsById.get(bx.id);
      const pick = APP.state.picks[bx.id];
      let assetKey = null;
      let tagTxt = `${bx.label}`;
      if (bx.fixed_asset) {
        assetKey = bx.fixed_asset;
        tagTxt = `${bx.label}·定`;
      } else if (g && pick && pick !== "none") {
        const opt = (g.options || []).find((o) => o.id === pick);
        if (opt && opt.fig_asset) assetKey = opt.fig_asset;
        tagTxt = `${bx.label}=${pick}`;
      } else if (pick === "none") {
        tagTxt = `${bx.label}·重画`;
      }
      const imgUrl = assetKey ? assetSrc(assetKey) : "";
      const cid = `clip_${fid}_${idx}_${Math.random().toString(36).slice(2, 6)}`;
      const actAttrs = g
        ? `data-action="jump-group" data-gid="${esc(bx.id)}"`
        : (bx.fixed_asset
          ? `data-action="zoom-single" data-key="${esc(bx.fixed_asset)}" data-title="${esc(bx.id.toUpperCase() + " · " + (bx.fixed_label || "配套面板"))}"`
          : "");
      const strokeCol = isHere ? "#c84b31" : (bx.fixed_asset ? "#64748b" : (pick === "none" ? "#b45309" : "#1b6b93"));
      const strokeW = isHere ? 1.8 : (bx.fixed_asset ? 0.55 : 0.75);
      const dash = bx.fixed_asset ? 'stroke-dasharray="2.2,1.6"' : "";
      const fillBg = isHere ? "rgba(200,75,49,0.06)" : (assetKey ? "#ffffff" : "#f1f4f8");
      const hdrH = 4.8;
      const tagW = Math.min(bx.w, Math.max(16.5, tagTxt.length * 2.25 + 3.5));
      inner += `<g class="pv-slot" ${actAttrs}>
        <title>${esc(bx.id.toUpperCase())}${bx.fixed_label ? " (" + esc(bx.fixed_label) + ")" : " — 点击跳转选择"}</title>
        <defs><clipPath id="${cid}"><rect x="${bx.x + 0.4}" y="${bx.y + hdrH}" width="${Math.max(1, bx.w - 0.8)}" height="${Math.max(1, bx.h - hdrH - 0.4)}"/></clipPath></defs>
        <rect class="slot-frame" x="${bx.x}" y="${bx.y}" width="${bx.w}" height="${bx.h}" fill="${fillBg}" stroke="${strokeCol}" stroke-width="${strokeW}" ${dash} rx="0.8"/>
        ${assetKey ? `<image data-asset-key="${esc(assetKey)}" ${imgUrl ? `href="${esc(imgUrl)}"` : ""} x="${bx.x + 0.5}" y="${bx.y + hdrH}" width="${Math.max(1, bx.w - 1.0)}" height="${Math.max(1, bx.h - hdrH - 0.5)}" preserveAspectRatio="xMidYMid meet" clip-path="url(#${cid})"/>` : ""}
        <rect x="${bx.x}" y="${bx.y}" width="${tagW}" height="${hdrH}" fill="${strokeCol}" rx="0.5"/>
        <text x="${bx.x + 1.5}" y="${bx.y + 3.55}" font-size="3.2" font-family="Arial,sans-serif" font-weight="bold" fill="#ffffff">${esc(tagTxt)}</text>
      </g>`;
    });
    return `<svg viewBox="0 0 ${L.W} ${L.H}" xmlns="http://www.w3.org/2000/svg">${inner}</svg>`;
  }

  /* ---------------- Render Choice Workspace ---------------- */
  function badgeClass(tone) {
    if (tone === "ok") return "badge-ok";
    if (tone === "warn") return "badge-warn";
    if (tone === "rec") return "badge-rec";
    return "badge-neutral";
  }

  function renderActive() {
    const sp = APP.activeSpec;
    if (!sp) return;
    $("stickyBar").hidden = false;
    $("globalNote").value = APP.state.note || "";
    updateStatusLabel();

    const groups = sp.groups || [];
    const layouts = sp.layouts || {};
    const figIds = Object.keys(layouts);
    const hasLayouts = figIds.length > 0;
    if (APP.curIdx >= groups.length) APP.curIdx = 0;
    const curG = groups[APP.curIdx];
    const curFid = curG ? groupFig(curG, figIds) : (figIds[0] || "fig1");
    const answered = groups.filter((g) => APP.state.picks[g.id]).length;

    // Top sticky Figure + Panel pills
    let figNavHtml = "";
    if (hasLayouts) {
      const boxGroupIds = new Set();
      for (const fid of figIds) {
        const L = layouts[fid];
        const isCurF = fid === curFid && APP.viewMode !== "summary";
        const fLabel = fid.replace(/^fig/i, "Fig.");
        let pills = "";
        for (const bx of L.boxes || []) {
          const gi = groups.findIndex((g) => g.id === bx.id);
          if (gi >= 0) {
            boxGroupIds.add(bx.id);
            const isHere = APP.viewMode === "single" && gi === APP.curIdx;
            const hasPick = Boolean(APP.state.picks[bx.id]);
            const cls = isHere ? "here" : (hasPick ? "done" : "");
            pills += `<button class="p-pill ${cls}" type="button" title="${esc(groups[gi].title)}" data-action="go-idx" data-idx="${gi}">${esc(bx.label.toLowerCase())}</button>`;
          } else if (bx.fixed_asset) {
            pills += `<button class="p-pill fixed" type="button" title="${esc(bx.label.toLowerCase() + " 配套：" + (bx.fixed_label || ""))}" data-action="zoom-single" data-key="${esc(bx.fixed_asset)}" data-title="${esc(bx.id.toUpperCase() + " · " + (bx.fixed_label || ""))}">${esc(bx.label.toLowerCase())}*</button>`;
          }
        }
        // Any extra groups belonging to this figure that aren't in L.boxes (e.g. fig1_full_preview)
        groups.forEach((g, gi) => {
          if (groupFig(g, figIds) === fid && !boxGroupIds.has(g.id)) {
            boxGroupIds.add(g.id);
            const isHere = APP.viewMode === "single" && gi === APP.curIdx;
            const hasPick = Boolean(APP.state.picks[g.id]);
            const cls = isHere ? "here" : (hasPick ? "done" : "");
            const lbl = g.panel || g.id;
            pills += `<button class="p-pill ${cls}" type="button" title="${esc(g.title)}" data-action="go-idx" data-idx="${gi}">${esc(lbl)}</button>`;
          }
        });
        figNavHtml += `<div class="fig-cluster ${isCurF ? "cur-fig" : ""}">
          <button class="fig-tag" type="button" data-action="jump-fig" data-fid="${esc(fid)}">${esc(fLabel)}</button>${pills}
        </div>`;
      }
    } else {
      let pills = "";
      groups.forEach((g, gi) => {
        const isHere = APP.viewMode === "single" && gi === APP.curIdx;
        const cls = isHere ? "here" : (APP.state.picks[g.id] ? "done" : "");
        pills += `<button class="p-pill ${cls}" type="button" data-action="go-idx" data-idx="${gi}">${esc(g.panel || String(gi + 1))}</button>`;
      });
      figNavHtml = `<div class="fig-cluster cur-fig"><span class="fig-tag">面板</span>${pills}</div>`;
    }

    const decryptBusy = APP.assetDone < APP.assetTotal;
    const topbar = `<div class="studio-topbar">
      ${figNavHtml}
      <span class="prog-count">${answered}/${groups.length}</span>
      <span class="decrypt-pill" id="decryptPill" ${decryptBusy ? "" : "hidden"}>解密图片 ${APP.assetDone}/${APP.assetTotal}</span>
      <div class="view-tabs">
        <button class="vtab ${APP.viewMode === "single" ? "on" : ""}" type="button" data-action="set-view" data-mode="single">逐面板并排</button>
        <button class="vtab ${APP.viewMode === "byfig" ? "on" : ""}" type="button" data-action="set-view" data-mode="byfig">整图展开</button>
        <button class="vtab ${APP.viewMode === "summary" ? "on" : ""}" type="button" data-action="set-view" data-mode="summary">全部汇总</button>
      </div>
    </div>`;

    let leftHtml = "";
    if (sp.kicker || sp.subtitle) {
      leftHtml += `<div class="page-banner ${sp.draft_bypass ? "is-draft" : ""}">
        ${sp.kicker ? `<div class="page-kicker">${esc(sp.kicker)}</div>` : ""}
        ${sp.subtitle ? `<div class="page-banner-sub">${esc(sp.subtitle)}</div>` : ""}
      </div>`;
    }

    if (APP.viewMode === "summary") {
      leftHtml += `<div class="panel-header-bar">
        <div>
          <h1>全部 ${groups.length} 组已选汇总</h1>
          <div class="sub">点击任意卡片可跳回修改；确认无误后点击右下角「确认提交」。</div>
        </div>
        <div class="hdr-actions">
          ${figIds.map((f) => `<button class="btn btn-sec btn-sm" type="button" data-action="zoom-fig" data-fid="${esc(f)}">放大 ${esc(f.replace(/^fig/i, "Fig. "))}</button>`).join("")}
        </div>
      </div>
      <div class="sum-grid">`;
      groups.forEach((g, i) => {
        const pk = APP.state.picks[g.id];
        const opt = (g.options || []).find((o) => o.id === pk);
        const key = opt && opt.fig_asset ? opt.fig_asset : "";
        const url = key ? assetSrc(key) : "";
        const gn = (APP.state.group_notes[g.id] || "").trim();
        leftHtml += `<button class="sum-card" type="button" data-action="go-idx" data-idx="${i}">
          ${key
            ? `<img data-asset-key="${esc(key)}" ${url ? `src="${esc(url)}"` : "hidden"} alt="${esc(g.id)}" />${url ? "" : `<div class="img-placeholder">解密中…</div>`}`
            : `<div class="sum-none">${pk === "none" ? "标记：都不行 / 需重画" : "未选择"}</div>`}
          <b>${esc(g.id)} &middot; 选 ${esc(pk || "未选")}</b>
          <small>${esc(opt ? opt.title : (pk === "none" ? "需重画" : "未选"))}</small>
          ${gn ? `<small class="sum-note">“${esc(gn)}”</small>` : ""}
        </button>`;
      });
      leftHtml += `</div>`;
    } else {
      const showList = APP.viewMode === "byfig"
        ? groups.filter((g) => groupFig(g, figIds) === curFid)
        : (curG ? [curG] : []);

      for (const g of showList) {
        const gi = groups.indexOf(g);
        const pk = APP.state.picks[g.id];
        const gNote = APP.state.group_notes[g.id] || "";
        const opts = g.options || [];
        const gridCls = opts.length === 2 ? "abcd-grid cols-2" : (opts.length >= 4 ? "abcd-grid cols-4" : "abcd-grid");
        const isFullPreview = /full/i.test(String(g.panel || g.id));
        const slotTxt = g.slot_mm ? `${g.slot_mm[0]}×${g.slot_mm[1]} mm` : groupFig(g, figIds).replace(/^fig/i, "Fig. ");

        leftHtml += `<div class="panel-header-bar">
          <div>
            <h1><span class="hdr-idx">[${gi + 1}/${groups.length}]</span>${esc(g.title)}</h1>
            ${g.subtitle ? `<div class="sub">${esc(g.subtitle)}</div>` : ""}
          </div>
          <div class="hdr-actions">
            <span class="slot-chip">${esc(slotTxt)}</span>
            ${APP.viewMode === "single" ? `
              <button class="icon-btn" type="button" ${gi === 0 ? "disabled" : ""} data-action="go-idx" data-idx="${gi - 1}">← 上一组</button>
              <button class="btn btn-sm" type="button" data-action="${gi === groups.length - 1 ? "set-view" : "go-idx"}" ${gi === groups.length - 1 ? 'data-mode="summary"' : `data-idx="${gi + 1}"`}>${gi === groups.length - 1 ? "看汇总 →" : "下一组 →"}</button>
            ` : ""}
          </div>
        </div>
        <div class="${gridCls}">`;

        opts.forEach((o, oi) => {
          const isSel = pk === o.id;
          const figKey = o.fig_asset || "";
          const refKey = o.ref_asset || "";
          const figUrl = assetSrc(figKey);
          const refUrl = assetSrc(refKey);
          const figCap = o.fig_caption || `${g.id} · ${o.id}`;
          const refCap = o.ref_caption || "参考原图";
          const zoomAttrs = refKey
            ? `data-action="zoom-pair" data-ref-key="${esc(refKey)}" data-ref-cap="${esc(refCap)}" data-fig-key="${esc(figKey)}" data-fig-cap="${esc(figCap)}"`
            : `data-action="zoom-single" data-key="${esc(figKey)}" data-title="${esc(o.title)}"`;
          const badgesHtml = (o.badges || [])
            .map((b) => `<span class="badge ${badgeClass(b.tone)}">${esc(b.text)}</span>`)
            .join("");
          const detailsHtml = (o.details || [])
            .map((d) => `<div class="opt-detail-row ${d.muted ? "muted" : ""}"><b>${esc(d.label)}：</b>${esc(d.text)}</div>`)
            .join("");

          leftHtml += `<article class="opt-tile ${isSel ? "selected" : ""}" data-action="pick-opt" data-gid="${esc(g.id)}" data-oid="${esc(o.id)}">
            <div class="opt-tile-top">
              <span class="opt-key-badge">
                <span class="opt-letter">${esc(String(oi + 1))}</span>
                <span>${esc(o.id)}</span>
                ${o.recommended ? `<span class="badge badge-rec">推荐</span>` : ""}
              </span>
              ${isSel ? `<span class="badge badge-ok">当前已选</span>` : `<span class="badge badge-neutral">真比例</span>`}
            </div>
            <div class="opt-tile-name">${esc(o.title)}</div>
            ${o.subtitle ? `<div class="opt-tile-sub">${esc(o.subtitle)}</div>` : ""}
            ${badgesHtml ? `<div class="opt-badges">${badgesHtml}</div>` : ""}
            <div class="img-main-box ${isFullPreview ? "tall" : ""}" ${zoomAttrs}>
              <img data-asset-key="${esc(figKey)}" ${figUrl ? `src="${esc(figUrl)}"` : "hidden"} alt="${esc(o.title)}" />
              <div class="img-placeholder" ${figUrl ? "hidden" : ""}>AES-256-GCM 解密中…</div>
              <span class="img-zoom-hint">点击 1:1 放大对比</span>
            </div>
            ${refKey ? `
              <div class="img-ref-strip" ${zoomAttrs}>
                <div class="img-ref-thumb">
                  <img data-asset-key="${esc(refKey)}" ${refUrl ? `src="${esc(refUrl)}"` : "hidden"} alt="ref" />
                  <div class="img-placeholder" style="font-size:9px;padding:2px" ${refUrl ? "hidden" : ""}>…</div>
                </div>
                <div class="img-ref-meta">
                  <b title="${esc(refCap)}">${esc(refCap)}</b>
                  点击左右并排 1:1 放大对比
                </div>
              </div>` : ""}
            ${detailsHtml ? `<div class="opt-details">${detailsHtml}</div>` : ""}
            <button class="pick-btn" type="button" data-action="pick-opt" data-gid="${esc(g.id)}" data-oid="${esc(o.id)}">
              ${isSel ? `✓ 已选 ${esc(o.id)}` : `选 ${esc(o.id)}`}
            </button>
          </article>`;
        });

        leftHtml += `</div>
          <div class="panel-foot-row ${APP.viewMode === "byfig" ? "gap-bottom" : ""}">
            <button class="none-btn ${pk === "none" ? "on" : ""}" type="button" data-action="pick-opt" data-gid="${esc(g.id)}" data-oid="none">都不行（需重画）</button>
            <input type="text" data-group-note="${esc(g.id)}" value="${esc(gNote)}" placeholder="对 ${esc(g.id)} 的备注（如：A 的形式但字号再大一点）…" />
            <span class="kb-hint">快捷键：1/2/3/4 快选 &middot; ←/→ 切组</span>
          </div>`;
      }
    }

    // Right persistent sticky live to-scale Figure SVG preview
    let pvDock = "";
    if (hasLayouts) {
      const showFid = APP.pvMode === "auto" ? curFid : APP.pvMode;
      let pvBody = "";
      if (showFid === "all") {
        pvBody = `<div class="pv-mini-grid">${figIds.map((f) => `
          <div>
            <div class="pv-fig-title">
              <span>${esc(f.replace(/^fig/i, "Fig. "))}</span>
              <button class="icon-btn" style="padding:1px 5px;font-size:9.5px" type="button" data-action="zoom-fig" data-fid="${esc(f)}">放大</button>
            </div>
            <div class="pv-svg-wrap">${buildFigureSvg(f, curG?.id)}</div>
          </div>`).join("")}</div>`;
      } else {
        const L = layouts[showFid] || layouts[figIds[0]];
        pvBody = `<div class="pv-fig-title">
            <span>${esc(L.title || showFid)}</span>
            <span style="font-family:var(--mono);font-size:10px;color:var(--muted)">${L.W}×${L.H} mm</span>
          </div>
          <div class="pv-svg-wrap">${buildFigureSvg(L.id || showFid, curG?.id)}</div>
          <div class="pv-foot">
            <span>点击预览框任意槽位跳转</span>
            <button class="icon-btn" type="button" data-action="zoom-fig" data-fid="${esc(L.id || showFid)}">全屏看整图</button>
          </div>`;
      }
      pvDock = `<aside class="pv-dock" aria-label="已选面板实时拼图预览">
        <div class="pv-head">
          <h3>实时整图拼装预览</h3>
          <span class="badge ${APP.state.submitted ? "badge-done" : "badge-pending"}">${APP.state.submitted ? "已提交" : "实时联动"}</span>
        </div>
        ${figIds.length > 1 ? `<div class="pv-tabs">
          <button class="pv-tab ${APP.pvMode === "auto" ? "on" : ""}" type="button" data-action="set-pv" data-pv="auto">跟随</button>
          ${figIds.map((f) => `<button class="pv-tab ${APP.pvMode === f ? "on" : ""}" type="button" data-action="set-pv" data-pv="${esc(f)}">${esc(f.replace(/^fig/i, "F"))}</button>`).join("")}
          <button class="pv-tab ${APP.pvMode === "all" ? "on" : ""}" type="button" data-action="set-pv" data-pv="all">全部</button>
        </div>` : ""}
        ${pvBody}
        <div class="pv-legend">
          <span><b style="color:#c84b31">■</b> 当前在选</span>
          <span><b style="color:#1b6b93">■</b> 已选预览</span>
          <span><b style="color:#64748b">▢</b> 配套/已锁定(*)</span>
        </div>
      </aside>`;
    }

    $("contentCol").innerHTML = `${topbar}
      <div class="studio-body ${hasLayouts ? "" : "no-pv"}">
        <div style="min-width:0">${leftHtml}</div>
        ${pvDock}
      </div>`;
  }

  /* ---------------- Selection & Submit ---------------- */
  function buildSummaryText() {
    const groups = APP.activeSpec?.groups || [];
    const parts = groups.map((g) => {
      const pk = APP.state.picks[g.id] || "";
      const gn = (APP.state.group_notes[g.id] || "").trim();
      return `${g.id}=${pk}${gn ? `(${gn})` : ""}`;
    });
    const note = ($("globalNote")?.value || APP.state.note || "").trim();
    return `[${APP.activeSlug}] ` + parts.join(", ") + (note ? `｜备注：${note}` : "");
  }

  function collectPayload(submitted) {
    const note = ($("globalNote")?.value || "").trim();
    const now = new Date().toISOString();
    APP.state.note = note;
    APP.state.saved_at = now;
    if (submitted) {
      APP.state.submitted = true;
      APP.state.submitted_at = now;
    }
    return {
      slug: APP.activeSlug,
      project: APP.activeEntry?.project || "",
      stage: APP.activeEntry?.stage || "",
      picks: Object.assign({}, APP.state.picks),
      group_notes: Object.assign({}, APP.state.group_notes),
      note,
      summary_text: buildSummaryText(),
      submitted: Boolean(APP.state.submitted),
      submitted_at: APP.state.submitted_at || null,
      saved_at: now,
    };
  }

  function persistDraft() {
    if (!APP.activeEntry) return;
    const payload = collectPayload(false);
    writeLocalState(APP.activeEntry.opaque_id, payload);
    updateStatusLabel("草稿已暂存本机浏览器");
  }

  function updateStatusLabel(msg) {
    const el = $("saveStatus");
    if (!el) return;
    if (msg) { el.textContent = msg; return; }
    el.textContent = APP.state.submitted
      ? "已确认提交"
      : (APP.patCache ? "云端加密回传已就绪" : "点选即暂存本机");
  }

  function downloadPicksJson() {
    const payload = collectPayload(APP.state.submitted);
    const blob = new Blob([JSON.stringify(payload, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `${APP.activeSlug || "studio"}_picks.json`;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 2000);
  }

  async function copyText(txt) {
    try {
      await navigator.clipboard.writeText(txt);
      return true;
    } catch (_) {
      return false;
    }
  }

  async function handleSubmit() {
    if (!APP.activeEntry) return;
    const payload = collectPayload(true);
    writeLocalState(APP.activeEntry.opaque_id, payload);
    renderSidebar();
    renderActive();

    const btn = $("submitBtn");
    btn.disabled = true;
    let desc = "";
    if (APP.patCache && getPicksRepo()) {
      updateStatusLabel("正在加密回传至私有仓库…");
      const r = await pushEncryptedPickToCloud(APP.activeEntry, payload);
      if (r.ok) {
        desc = "已使用 AES-256-GCM 加密回传至你的私有仓库！回到对话回复“选好了”（或粘贴下方摘要）即可继续下一步。";
        updateStatusLabel("已加密回传至私有仓库 ✓");
      } else {
        desc = `本机已保存，但云端回传失败（HTTP ${r.status || "ERR"}：${r.error || "网络错误"}）。请直接复制下方摘要粘贴回对话即可。`;
        updateStatusLabel("已暂存本机（请复制摘要）");
      }
    } else {
      desc = "选择已保存在当前浏览器并生成下方摘要。点击「一键复制回复」粘贴回对话即可继续；如需免复制自动同步，可点「配置云端自动回传」。";
      updateStatusLabel("已确认（已复制摘要）");
    }
    btn.disabled = false;

    const reply = payload.summary_text;
    const copied = await copyText(reply);
    $("submitModalTitle").textContent = copied ? "选择已确认并复制到剪贴板" : "选择已确认";
    $("submitModalDesc").textContent = desc;
    $("submitReplyBox").value = reply;
    $("submitModal").hidden = false;
  }

  /* ---------------- Lightbox ---------------- */
  function openSingleZoom(key, title) {
    const src = assetSrc(key);
    if (!src) { showToast("图片仍在解密中，请稍候…", 1500); return; }
    APP.lbMode = "img";
    APP.lbScale = 1;
    $("lbTitle").textContent = title || key;
    $("lbZoomLabel").textContent = "适应";
    $("lbMinus").hidden = false;
    $("lbPlus").hidden = false;
    $("lbReset").hidden = false;
    $("lbStage").innerHTML = `<img id="lbImg" src="${esc(src)}" alt="zoom" />`;
    $("lightbox").hidden = false;
  }

  function openPairZoom(refKey, refCap, figKey, figCap) {
    const refSrc = assetSrc(refKey);
    const figSrc = assetSrc(figKey);
    if (!figSrc) { showToast("图片仍在解密中，请稍候…", 1500); return; }
    APP.lbMode = "pair";
    $("lbTitle").textContent = "参考原图 vs 真数据候选（点单图继续 1:1 放大）";
    $("lbZoomLabel").textContent = "并排";
    $("lbMinus").hidden = true;
    $("lbPlus").hidden = true;
    $("lbReset").hidden = true;
    $("lbStage").innerHTML = `<div class="lb-pair">
      <figure>
        <figcaption>${esc(refCap)}</figcaption>
        ${refSrc ? `<img src="${esc(refSrc)}" data-action="zoom-single" data-key="${esc(refKey)}" data-title="${esc(refCap)}" alt="ref" />` : `<div class="img-placeholder">解密中…</div>`}
      </figure>
      <figure>
        <figcaption>${esc(figCap)}</figcaption>
        <img src="${esc(figSrc)}" data-action="zoom-single" data-key="${esc(figKey)}" data-title="${esc(figCap)}" alt="candidate" />
      </figure>
    </div>`;
    $("lightbox").hidden = false;
  }

  function openFigZoom(fid) {
    const L = APP.activeSpec?.layouts?.[fid];
    if (!L) return;
    APP.lbMode = "svg";
    $("lbTitle").textContent = `${L.title || fid} · 实时拼装整图预览（${L.W} × ${L.H} mm）`;
    $("lbZoomLabel").textContent = "整图";
    $("lbMinus").hidden = true;
    $("lbPlus").hidden = true;
    $("lbReset").hidden = true;
    $("lbStage").innerHTML = `<div class="lb-svg-big">${buildFigureSvg(fid, null)}</div>`;
    $("lightbox").hidden = false;
  }

  function closeLightbox() {
    $("lightbox").hidden = true;
    $("lbStage").innerHTML = "";
  }

  function zoomStep(d) {
    const img = $("lbImg");
    if (!img) return;
    APP.lbScale = Math.max(0.5, Math.min(4.0, APP.lbScale + d));
    img.classList.add("zoomed");
    img.style.transform = `scale(${APP.lbScale})`;
    $("lbZoomLabel").textContent = `${Math.round(APP.lbScale * 100)}%`;
  }

  function resetZoom() {
    const img = $("lbImg");
    if (!img) return;
    APP.lbScale = 1;
    img.classList.remove("zoomed");
    img.style.transform = "scale(1)";
    $("lbZoomLabel").textContent = "适应";
  }

  /* ---------------- Event Delegation (strict CSP, zero inline onclick) ---------------- */
  function goIdx(i) {
    const n = (APP.activeSpec?.groups || []).length;
    if (i < 0 || i >= n) return;
    APP.curIdx = i;
    if (APP.viewMode === "summary") APP.viewMode = "single";
    renderActive();
    window.scrollTo({ top: 0, behavior: "instant" });
  }

  document.addEventListener("click", (ev) => {
    resetIdleTimer();
    const target = ev.target.closest("[data-action]");
    if (!target) return;
    const act = target.getAttribute("data-action");
    if (act === "zoom-single") {
      ev.stopPropagation();
      openSingleZoom(target.getAttribute("data-key"), target.getAttribute("data-title"));
    } else if (act === "zoom-pair") {
      ev.stopPropagation();
      openPairZoom(
        target.getAttribute("data-ref-key"),
        target.getAttribute("data-ref-cap"),
        target.getAttribute("data-fig-key"),
        target.getAttribute("data-fig-cap")
      );
    } else if (act === "zoom-fig") {
      ev.stopPropagation();
      openFigZoom(target.getAttribute("data-fid"));
    } else if (act === "pick-opt") {
      ev.stopPropagation();
      const gid = target.getAttribute("data-gid");
      const oid = target.getAttribute("data-oid");
      APP.state.picks[gid] = oid;
      persistDraft();
      renderActive();
    } else if (act === "open-page") {
      openPage(target.getAttribute("data-slug"), true);
    } else if (act === "go-idx") {
      goIdx(Number(target.getAttribute("data-idx")));
    } else if (act === "jump-group") {
      const gid = target.getAttribute("data-gid");
      const gi = (APP.activeSpec?.groups || []).findIndex((g) => g.id === gid);
      if (gi >= 0) goIdx(gi);
    } else if (act === "jump-fig") {
      const fid = target.getAttribute("data-fid");
      const figIds = Object.keys(APP.activeSpec?.layouts || {});
      const gi = (APP.activeSpec?.groups || []).findIndex((g) => groupFig(g, figIds) === fid);
      if (gi >= 0) goIdx(gi);
    } else if (act === "set-view") {
      APP.viewMode = target.getAttribute("data-mode");
      renderActive();
      window.scrollTo(0, 0);
    } else if (act === "set-pv") {
      APP.pvMode = target.getAttribute("data-pv");
      renderActive();
    }
  });

  document.addEventListener("input", (ev) => {
    resetIdleTimer();
    const t = ev.target;
    if (t && t.hasAttribute("data-group-note")) {
      const gid = t.getAttribute("data-group-note");
      APP.state.group_notes[gid] = t.value;
      persistDraft();
    }
  });

  document.addEventListener("keydown", (ev) => {
    if (!APP.kekRaw) return;
    resetIdleTimer();
    if (ev.key === "Escape") {
      if (!$("lightbox").hidden) { closeLightbox(); return; }
      if (!$("submitModal").hidden) { $("submitModal").hidden = true; return; }
      if (!$("syncModal").hidden) { $("syncModal").hidden = true; return; }
      return;
    }
    if (!$("lightbox").hidden) {
      if (ev.key === "+" || ev.key === "=") zoomStep(0.25);
      if (ev.key === "-") zoomStep(-0.25);
      if (ev.key === "0") resetZoom();
      return;
    }
    if (!$("submitModal").hidden || !$("syncModal").hidden) return;
    if (["INPUT", "TEXTAREA"].includes(document.activeElement?.tagName)) return;
    const groups = APP.activeSpec?.groups || [];
    if (!groups.length) return;
    if (ev.key === "ArrowRight") goIdx(APP.curIdx + 1);
    if (ev.key === "ArrowLeft") goIdx(APP.curIdx - 1);
    if (APP.viewMode === "single" && ["1", "2", "3", "4"].includes(ev.key)) {
      const g = groups[APP.curIdx];
      const o = (g?.options || [])[Number(ev.key) - 1];
      if (o) {
        APP.state.picks[g.id] = o.id;
        persistDraft();
        renderActive();
      }
    }
  });

  /* ---------------- Wire Static Controls ---------------- */
  function openSyncModal() {
    $("syncRepoLabel").textContent = getPicksRepo() || "（目录未配置私有回传仓库）";
    $("patInput").value = "";
    const msg = $("syncModalMsg");
    if (APP.patCache) {
      msg.textContent = "当前设备已保存加密 Token（可覆盖更新或清除）。";
      msg.className = "modal-msg";
      msg.hidden = false;
    } else {
      msg.hidden = true;
    }
    $("syncModal").hidden = false;
  }

  async function saveAndTestPat() {
    const repo = getPicksRepo();
    const pat = $("patInput").value.trim();
    const msg = $("syncModalMsg");
    if (!repo) {
      msg.textContent = "未配置目标私有仓库。";
      msg.className = "modal-msg err";
      msg.hidden = false;
      return;
    }
    if (!pat) {
      msg.textContent = "请输入 Fine-grained GitHub Token。";
      msg.className = "modal-msg err";
      msg.hidden = false;
      return;
    }
    msg.textContent = "正在验证仓库访问权限…";
    msg.className = "modal-msg";
    msg.hidden = false;
    try {
      const r = await fetch(`https://api.github.com/repos/${repo}`, {
        headers: {
          "Authorization": `Bearer ${pat}`,
          "Accept": "application/vnd.github+json",
          "X-GitHub-Api-Version": "2022-11-28",
        },
        cache: "no-store",
      });
      if (!r.ok) throw new Error(`HTTP ${r.status}（请确认 Token 具备 ${repo} 的 Contents 读写权限）`);
      const info = await r.json();
      if (!info.private) throw new Error("安全拒绝：目标回传仓库必须是 Private！");
      await saveStoredPat(pat);
      $("patInput").value = "";
      msg.textContent = "验证通过，Token 已用主密码派生密钥 AES-256-GCM 加密保存在本机！";
      msg.className = "modal-msg";
      updateStatusLabel();
    } catch (e) {
      msg.textContent = "验证失败：" + (e.message || e);
      msg.className = "modal-msg err";
    }
  }

  function wire() {
    initTheme();
    APP.pendingSlug = readHashSlug();

    $("lockThemeBtn").addEventListener("click", toggleTheme);
    $("portalThemeBtn").addEventListener("click", toggleTheme);
    $("togglePwdBtn").addEventListener("click", () => {
      const inp = $("pwdInput");
      const show = inp.type === "password";
      inp.type = show ? "text" : "password";
      $("togglePwdBtn").textContent = show ? "隐藏" : "显示";
      inp.focus();
    });
    $("unlockForm").addEventListener("submit", handleUnlockSubmit);
    $("refreshBtn").addEventListener("click", refreshCatalog);
    $("lockNowBtn").addEventListener("click", () => lockStudio(""));
    $("syncCfgBtn").addEventListener("click", openSyncModal);
    $("searchBox").addEventListener("input", renderSidebar);
    $("toggleSbBtn").addEventListener("click", () => $("appRoot").classList.toggle("sb-collapsed"));
    $("globalNote").addEventListener("input", persistDraft);
    $("copyBtn").addEventListener("click", async () => {
      const ok = await copyText(buildSummaryText());
      showToast(ok ? "已复制选择摘要" : "复制失败，请点确认提交手动复制");
    });
    $("exportBtn").addEventListener("click", downloadPicksJson);
    $("submitBtn").addEventListener("click", handleSubmit);

    $("closeSubmitModalBtn").addEventListener("click", () => { $("submitModal").hidden = true; });
    $("submitModal").addEventListener("click", (e) => { if (e.target === $("submitModal")) $("submitModal").hidden = true; });
    $("modalCopyReplyBtn").addEventListener("click", async () => {
      const ok = await copyText($("submitReplyBox").value);
      showToast(ok ? "已复制，直接粘贴回对话即可！" : "请手动全选复制");
    });
    $("modalDownloadBtn").addEventListener("click", downloadPicksJson);
    $("modalOpenSyncBtn").addEventListener("click", () => {
      $("submitModal").hidden = true;
      openSyncModal();
    });

    $("closeSyncModalBtn").addEventListener("click", () => { $("syncModal").hidden = true; });
    $("syncModal").addEventListener("click", (e) => { if (e.target === $("syncModal")) $("syncModal").hidden = true; });
    $("savePatBtn").addEventListener("click", saveAndTestPat);
    $("clearPatBtn").addEventListener("click", () => {
      clearStoredPat();
      $("patInput").value = "";
      $("syncModalMsg").textContent = "已清除本机保存的 Token。";
      $("syncModalMsg").className = "modal-msg";
      $("syncModalMsg").hidden = false;
      updateStatusLabel();
    });

    $("lbMinus").addEventListener("click", () => zoomStep(-0.25));
    $("lbPlus").addEventListener("click", () => zoomStep(0.25));
    $("lbReset").addEventListener("click", resetZoom);
    $("lbClose").addEventListener("click", closeLightbox);
    $("lightbox").addEventListener("click", (e) => { if (e.target === $("lightbox") || e.target === $("lbStage")) closeLightbox(); });

    window.addEventListener("beforeunload", revokeAllAssets);

    tryResumeTabSession();
  }

  wire();
})();
