const http = require("http");
const WebSocket = require("ws");
const { Pool } = require("pg");
const bcrypt = require("bcryptjs");

const GRID_SIZE = 200;
const COOLDOWN_MS = 10 * 1000; // 10 saniye - client'taki süreyle eşleşmeli
const CHAT_COOLDOWN_MS = 2 * 1000; // spam'i onlemek icin kisa bir sohbet bekleme suresi
const CHAT_HISTORY_LIMIT = 50;
const HEX_COLOR_REGEX = /^#[0-9A-Fa-f]{6}$/;
// Izin verilen palet (istemcideki ile ayni olmali): baska renk gonderilirse reddedilir
const PALETTE = new Set(["#FF0000", "#FFFFFF", "#00FF00", "#0000FF", "#FFFF00", "#FF00FF", "#00FFFF", "#000000", "#FFA500", "#800080", "#008000", "#808080", "#A52A2A", "#ADD8E6", "#FFC0CB", "#FFD700", "#7B1E1E", "#FF6B6B", "#FF69B4", "#F5DEB3", "#D2A679", "#8B5A2B", "#006400", "#90EE90", "#556B2F", "#008080", "#000080", "#4169E1", "#87CEEB", "#9370DB", "#4B0082", "#C0C0C0"]);
const USERNAME_REGEX = /^[A-Za-z0-9ÇçĞğİıÖöŞşÜü_]{3,20}$/;
const AUTH_COOLDOWN_MS = 3 * 1000; // ayni IP'den art arda kayit/giris denemesini yavaslat
const CLAN_NAME_REGEX = /^[A-Za-z0-9ÇçĞğİıÖöŞşÜü_ ]{3,30}$/;
const DM_COOLDOWN_MS = 2 * 1000;
const CLAN_CHAT_COOLDOWN_MS = 2 * 1000;
const CLAN_HISTORY_PAGE = 100;   // klan sohbeti: bir seferde yuklenen mesaj
const MAX_CLANS_PER_USER = 5;
const RANK = { member: 0, senior: 1, mod: 2, owner: 3 }; // Uye < Kidemli Uye < Moderator < Kurucu
const CLAN_NEW_NAME_REGEX = /^[A-Za-z0-9._-]{2,30}$/;
const MAX_CLAN_PHOTO_BYTES = 120 * 1024; // data URI olarak ~300KB sinir (depolamayi korumak icin)
const MAX_AVATAR_BYTES = 150 * 1024;
const CHANNELS = ["tr", "int", "europe", "asia", "america"];
// Moderatorler: kullanici adlari (buyuk/kucuk harf fark etmez). Render'da
// MODERATORS ortam degiskeniyle (virgulle ayirarak) degistirilebilir.
const MODERATORS = new Set(
  (process.env.MODERATORS || "PixelTurV2,Deneme")
    .split(",").map((x) => x.trim().toLocaleLowerCase("tr")).filter(Boolean)
);
// Kurucu hesap(lar): tum moderator islemleri + moderator atama + ban. FOUNDERS ortam degiskeniyle degistirilebilir.
const FOUNDERS = new Set(
  (process.env.FOUNDERS || "PixelTur")
    .split(",").map((x) => x.trim().toLocaleLowerCase("tr")).filter(Boolean)
);
const dynMods = new Set();          // kurucunun atadigi moderatorler (veritabaninda kalici)
const userBans = new Map();         // usernameLower -> bitis (ms) ; Infinity = kalici
// --- Girdi temizleme / dogrulama ---
const IMG_URI_REGEX = /^data:image\/(png|jpeg|gif|webp);base64,[A-Za-z0-9+\/]+={0,2}$/;
function isImageUri(v) { return typeof v === "string" && IMG_URI_REGEX.test(v); }
// kontrol karakterleri, sifir genislikli ve yon degistiren (RTL override) karakterler
const BAD_CHARS = /[\u0000-\u0009\u000b-\u001f\u007f\u200b-\u200f\u2028-\u202e\u2060-\u2069\ufeff]/g;
const RECHECK_PIXELS = Number(process.env.RECHECK_PIXELS) || 60;   // her N pikselde bir insan dogrulamasi
const RECHECK_MS = 30 * 60 * 1000;                                 // veya 30 dakikada bir
const loginFailsByIp = new Map();                                  // ip -> {n, ts}
const COMMON_PASSWORDS = new Set(["12345678","123456789","1234567890","password","password1","qwerty123","11111111","iloveyou","87654321","qwertyuiop","abcd1234","pixeltur","pixeltur1"]);
const failedLogins = new Map(); // usernameLower -> {n, ts, until}
const LOGIN_FAIL_LIMIT = 8, LOGIN_LOCK_MS = 5 * 60 * 1000;
const MAX_TOTAL_CONN = 1500;
const mutedUntil = new Map(); // usernameLower -> bitis zamani (ms)

const pool = new Pool({
  connectionString: process.env.DATABASE_URL,
  ssl: { rejectUnauthorized: false },
  max: 10,                        // Neon ucretsiz plan baglanti sinirina saygi
  idleTimeoutMillis: 30000,
  connectionTimeoutMillis: 15000, // Neon uyanma suresi + havuz doluysa sonsuza kadar bekleme
  statement_timeout: 8000,        // takilan sorgu 8 sn'de iptal
  query_timeout: 10000
});
pool.on("error", (e) => console.error("[pg] havuz hatasi:", e.message));
process.on("uncaughtException", (e) => console.error("[fatal-yakalandi]", e));
process.on("unhandledRejection", (e) => console.error("[reddedilen-promise]", e));

// bcrypt CPU'yu bogmasin: ayni anda en fazla 3 islem, kuyruk dolarsa "yogun" de
let bcryptActive = 0; const bcryptQueue = [];
function bcryptLimited(fn) {
  return new Promise((resolve, reject) => {
    const run = () => { bcryptActive++; fn().then(resolve, reject).finally(() => { bcryptActive--; const n = bcryptQueue.shift(); if (n) n(); }); };
    if (bcryptActive < 3) run();
    else if (bcryptQueue.length < 15) bcryptQueue.push(run);
    else reject(new Error("busy"));
  });
}
let DUMMY_HASH = "";  // kullanici yokken sure sizintisini onler (acilista gercek hash uretilir)
setTimeout(() => { bcrypt.hash("dummy-" + Date.now(), 10).then((h) => { DUMMY_HASH = h; }).catch(() => {}); }, 100);
const regLog = []; // genel kayit hizi
// Saldiri modu: kisa surede cok baglanti gelirse limitler otomatik sikilasir
let connWinStart = 0, connWinN = 0, attackUntil = 0;
const ATTACK_CONN_PER_10S = Number(process.env.ATTACK_CONN_PER_10S) || 250;
function noteConn() {
  const now = Date.now();
  if (now - connWinStart > 10000) { connWinStart = now; connWinN = 0; }
  if (++connWinN > ATTACK_CONN_PER_10S && now > attackUntil) { attackUntil = now + 5 * 60000; console.warn("[guard] SALDIRI MODU acildi (5 dk)"); }
}
const underAttack = () => Date.now() < attackUntil;
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || "").split(",").map((x) => x.trim()).filter(Boolean);
let onlineTimer = null;
function scheduleOnline() { // baglanti firtinasinda herkese tek tek yayin yapma
  if (onlineTimer) return;
  onlineTimer = setTimeout(() => { onlineTimer = null; broadcast({ type: "online", count: wss.clients.size, total: totalPlaced }); }, 1500);
}

// Basit bir HTTP sunucu: hem WebSocket'i taşımak hem de
// dış bir servisin (cron-job.org, UptimeRobot vb.) sunucuyu
// uyanık tutmak için "ping" atabileceği bir healthcheck sağlamak için.
const server = http.createServer({ connectionsCheckingInterval: 2000, headersTimeout: 10000, requestTimeout: 15000, keepAliveTimeout: 5000, maxHeaderSize: 8192 }, (req, res) => {
  res.setHeader("X-Content-Type-Options", "nosniff");
  res.setHeader("X-Frame-Options", "DENY");
  res.setHeader("Referrer-Policy", "no-referrer");
  if (req.url === "/health") {
    res.writeHead(200, { "Content-Type": "text/plain" });
    res.end("ok");
    return;
  }
  res.writeHead(200, { "Content-Type": "text/plain" });
  res.end("PixelTur V2 backend calisiyor");
});

// maxPayload: avatar (base64) + biyografi sigacak, ama devasa mesajlar reddedilir.
server.headersTimeout = 10000;   // slowloris: basliklar 10 sn'de gelmeli
server.requestTimeout = 15000;
server.keepAliveTimeout = 5000;
server.maxHeadersCount = 50;
server.maxHeaderSize = 8192;
server.on("clientError", (err, sock) => { try { sock.destroy(); } catch {} });
const wss = new WebSocket.Server({ server, maxPayload: 256 * 1024, perMessageDeflate: false, clientTracking: true });

/* ================= BOT / DoS KORUMASI ================= */
const MAX_CONN_PER_IP = 6;          // ayni IP'den en fazla eszamanli baglanti
const MAX_NEW_CONN_PER_MIN = 20;    // ayni IP'den dakikada yeni baglanti
const MSG_BURST = 30;               // baglanti basina anlik mesaj hakki
const MSG_REFILL_PER_SEC = 10;      // saniyede dolan mesaj hakki
const IP_MSG_PER_SEC = 40;          // IP basina toplam mesaj/sn (tum baglantilar)
const STRIKE_LIMIT = 5;             // bu kadar ihlalde gecici ban
const BAN_MS = 10 * 60 * 1000;      // 10 dk

const bannedUntil = new Map();      // ip -> ts
const connCountByIp = new Map();    // ip -> sayi
const newConnLog = new Map();       // ip -> [ts,...]
const ipMsgBucket = new Map();      // ip -> {sec, n}
const strikesByIp = new Map();      // ip -> {n, ts}

function isBanned(ip) {
  const t = bannedUntil.get(ip);
  if (!t) return false;
  if (Date.now() > t) { bannedUntil.delete(ip); return false; }
  return true;
}
function banIp(ip, reason) {
  bannedUntil.set(ip, Date.now() + BAN_MS);
  console.warn(`[guard] ${ip} ${BAN_MS / 60000} dk banlandi: ${reason}`);
  for (const c of wss.clients) {
    if (c.clientIp === ip) { try { c.close(1008, "Cok fazla istek"); } catch {} setTimeout(() => { try { c.terminate(); } catch {} }, 1000); }
  }
}
function addStrike(ws, reason, weight = 1) {
  const ip = ws.clientIp;
  const now = Date.now();
  ws.strikes = (ws.strikes || 0) + weight;       // IP sahtelense bile baglanti kapanir
  if (ws.strikes >= STRIKE_LIMIT * 2) { try { ws.close(1008, "Cok fazla ihlal"); } catch {} setTimeout(() => { try { ws.terminate(); } catch {} }, 500); }
  const st = strikesByIp.get(ip) || { n: 0, ts: now };
  if (now - st.ts > 60 * 1000) { st.n = 0; st.ts = now; } // 1 dk icinde say
  st.n += weight;
  strikesByIp.set(ip, st);
  if (st.n >= STRIKE_LIMIT) { strikesByIp.delete(ip); banIp(ip, reason); return true; }
  return false;
}
// Baglanti basina token bucket
function allowMessage(ws) {
  const now = Date.now();
  if (!ws.bucket) ws.bucket = { tokens: MSG_BURST, ts: now };
  const b = ws.bucket;
  b.tokens = Math.min(MSG_BURST, b.tokens + ((now - b.ts) / 1000) * MSG_REFILL_PER_SEC);
  b.ts = now;
  if (b.tokens < 1) return false;
  b.tokens -= 1;
  // IP basina toplam
  const sec = Math.floor(now / 1000);
  const ib = ipMsgBucket.get(ws.clientIp);
  if (!ib || ib.sec !== sec) ipMsgBucket.set(ws.clientIp, { sec, n: 1 });
  else if (++ib.n > IP_MSG_PER_SEC) return false;
  return true;
}
// DB'ye dokunan agir islemler icin ayri (daha siki) limitler: baglanti basina + tum sunucu
const HEAVY_TYPES = new Set(["get_profile","get_avatar","get_user_clan","founder_set_mod","founder_ban","list_clans","clan_history","list_friends","refresh_clans","list_clan_invites","send_friend_request","respond_friend_request","create_clan","join_clan","update_profile","invite_to_clan"]);
const HEAVY_GLOBAL_PER_SEC = Number(process.env.HEAVY_GLOBAL_PER_SEC) || 150;
const GLOBAL_MSG_PER_SEC = Number(process.env.GLOBAL_MSG_PER_SEC) || 1500;
let heavySec = 0, heavyN = 0, globSec = 0, globN = 0;
function allowGlobal(heavy) {
  const sec = Math.floor(Date.now() / 1000);
  if (sec !== heavySec) { heavySec = sec; heavyN = 0; }
  if (sec !== globSec) { globSec = sec; globN = 0; }
  if (++globN > GLOBAL_MSG_PER_SEC) return false;
  if (heavy && ++heavyN > HEAVY_GLOBAL_PER_SEC) return false;
  return true;
}
function allowHeavy(ws) {
  const now = Date.now();
  if (!ws.hb) ws.hb = { t: 20, ts: now };
  ws.hb.t = Math.min(20, ws.hb.t + ((now - ws.hb.ts) / 1000) * 4);
  ws.hb.ts = now;
  if (ws.hb.t < 1) return false;
  ws.hb.t -= 1;
  return true;
}
// Haritalarin sinirsiz buyumesini onle (sahte IP seli)
function capMaps() {
  for (const m of [lastChatAt, repeatTracker, lastAuthAt, lastDmAt, lastClanChatAt, lastInviteAt, lastCaptchaAt, humanIps, lastPlacedAt]) if (m.size > 20000) m.clear();
}
setInterval(() => { try { capMaps(); } catch {} }, 60 * 1000).unref();
// Bellek temizligi
setInterval(() => {
  const now = Date.now();
  for (const [ip, t] of bannedUntil) if (now > t) bannedUntil.delete(ip);
  for (const [ip, arr] of newConnLog) {
    const f = arr.filter((t) => now - t < 60000);
    if (f.length) newConnLog.set(ip, f); else newConnLog.delete(ip);
  }
  for (const [ip, st] of strikesByIp) if (now - st.ts > 60000) strikesByIp.delete(ip);
  for (const [ip, f] of loginFailsByIp) if (now - f.ts > 10 * 60 * 1000) loginFailsByIp.delete(ip);
  for (const [u, f] of failedLogins) if (now - f.ts > 15 * 60 * 1000 && !(f.until > now)) failedLogins.delete(u);
  for (const [ip, b] of ipMsgBucket) if (Math.floor(now / 1000) - b.sec > 5) ipMsgBucket.delete(ip);
  for (const [ip, t] of lastPlacedAt) if (now - t > 5 * 60 * 1000) lastPlacedAt.delete(ip);
  for (const [u, t] of lastPlacedByUser) if (now - t > 5 * 60 * 1000) lastPlacedByUser.delete(u);
  for (const [ip, a] of ipPlaceLog) if (!a.length || now - a[a.length - 1] > 60 * 1000) ipPlaceLog.delete(ip);
}, 60 * 1000).unref();


/* ================= INSAN DOGRULAMA (captcha) =================
   Disaridan hesap/anahtar gerektirmez; GitHub Pages ve exe'de de calisir.
   Kayit olurken ve (hesapsiz) ilk piksel basarken istenir.
   Dogrulanan IP 6 saat dogrulanmis sayilir; giris yapan hesap da dogrulanmistir. */
const CAPTCHA_TTL_MS = 3 * 60 * 1000;
const HUMAN_TTL_MS = 6 * 60 * 60 * 1000;
const CAPTCHA_CHARS = "ABCDEFGHJKLMNPRSTUVWXYZ23456789";
const captchas = new Map();      // id -> {answer, exp, tries}
const humanIps = new Map();      // ip -> expiry ts
const lastCaptchaAt = new Map(); // ip -> ts
const crypto = require("crypto");

function rnd(n) { return crypto.randomInt(n); }
function makeCaptcha() {
  let text = "";
  for (let i = 0; i < 5; i++) text += CAPTCHA_CHARS[rnd(CAPTCHA_CHARS.length)];
  const W = 190, H = 64;
  const colors = ["#c0392b", "#1f6fb2", "#1e8449", "#8e44ad", "#d35400", "#2c3e50"];
  let svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}"><rect width="100%" height="100%" fill="#f1f1f1"/>`;
  for (let i = 0; i < 7; i++) {
    svg += `<path d="M${rnd(W)} ${rnd(H)} C${rnd(W)} ${rnd(H)},${rnd(W)} ${rnd(H)},${rnd(W)} ${rnd(H)}" stroke="${colors[rnd(colors.length)]}" stroke-width="${1 + rnd(2)}" fill="none" opacity="0.65"/>`;
  }
  for (let i = 0; i < 40; i++) {
    svg += `<circle cx="${rnd(W)}" cy="${rnd(H)}" r="${1 + rnd(2)}" fill="${colors[rnd(colors.length)]}" opacity="0.5"/>`;
  }
  for (let i = 0; i < text.length; i++) {
    const x = 18 + i * 32 + rnd(6);
    const y = 42 + rnd(12);
    const rot = rnd(50) - 25;
    const size = 30 + rnd(10);
    svg += `<text x="${x}" y="${y}" font-family="Arial,Helvetica,sans-serif" font-weight="bold" font-size="${size}" fill="${colors[rnd(colors.length)]}" transform="rotate(${rot} ${x} ${y})">${text[i]}</text>`;
  }
  for (let i = 0; i < 3; i++) {
    svg += `<path d="M0 ${10 + rnd(H - 20)} Q${W / 2} ${rnd(H)} ${W} ${10 + rnd(H - 20)}" stroke="#222" stroke-width="1.5" fill="none" opacity="0.55"/>`;
  }
  svg += "</svg>";
  const id = crypto.randomBytes(12).toString("hex");
  if (captchas.size > 3000) captchas.clear(); // asiri dolmaya karsi
  if (captchas.size > 3000) captchas.delete(captchas.keys().next().value);
  captchas.set(id, { answer: text, exp: Date.now() + CAPTCHA_TTL_MS, tries: 0 });
  return { id, svg };
}
function isHuman(ws) {
  if (ws.human) return true;
  const t = humanIps.get(ws.clientIp);
  if (t && Date.now() < t) { ws.human = true; return true; }
  return false;
}
setInterval(() => {
  const now = Date.now();
  for (const [id, c] of captchas) if (now > c.exp) captchas.delete(id);
  for (const [ip, t] of humanIps) if (now > t) humanIps.delete(ip);
  for (const [ip, t] of lastCaptchaAt) if (now - t > 60000) lastCaptchaAt.delete(ip);
}, 60 * 1000).unref();

// Olu baglantilari at (ping/pong)
setInterval(() => {
  for (const c of wss.clients) {
    if (c.isAlive === false) {
      // Yavas baglantida buyuk tahta verisi hala iniyor olabilir: pong gecikir, hemen atma
      c.missed = (c.missed || 0) + 1;
      if (c.bufferedAmount === 0 || c.missed >= 4) { c.terminate(); continue; }
    } else c.missed = 0;
    c.isAlive = false;
    try { c.ping(); } catch {}
  }
}, 30 * 1000).unref();

// IP başına son piksel basma zamanı (server tarafı cooldown - client tarafı
// atlatılamaz hale getirmek için). Basit bir bellek içi harita; sunucu
// yeniden başlarsa sıfırlanır, bu da bu ölçekte sorun değil.
const lastPlacedAt = new Map();      // (eski) ip -> son piksel zamani; artik sadece temizlik icin
const lastPlacedByUser = new Map();  // hesap -> son piksel zamani (bekleme suresi HESABA baglidir)
const ipPlaceLog = new Map();        // ip -> son pencere icindeki piksel zamanlari (ortak internet icin genis tavan)
const IP_PIXEL_BURST = 12;           // ayni IP (okul/kafe/aile) pencere basina en fazla piksel
// Sadece gelistirme/test icin: Render'da (RENDER ortam degiskeni varken) asla etkinlesmez
const DEV_NO_COOLDOWN = process.env.DEV_NO_COOLDOWN === "1" && !process.env.RENDER;
if (DEV_NO_COOLDOWN) console.log("[UYARI] DEV_NO_COOLDOWN acik: piksel bekleme suresi KAPALI (sadece test icin)");

// Sohbet: sadece bellekte tutuluyor, kalici degil (sunucu yeniden
// baslarsa - orn. uykudan uyanirken - sifirlanir). Bu olcekte bir
// veritabani tablosuna gerek yok, basit ve yeterli. Her kanalin
// (tr/int/europe/asia/america) kendi ayri gecmisi var.
const chatHistoryByChannel = new Map(CHANNELS.map((c) => [c, []]));
const lastChatAt = new Map();
let nextChatId = 1;
// IP basina "ayni mesaji ust uste kac kez yazdi" takibi (spam tespiti icin)
const repeatTracker = new Map(); // ip -> { text, count, ids:[] }

// Kayit/giris denemelerini IP basina yavaslatmak icin (brute-force/spam onleme)
const lastAuthAt = new Map();

// --- DM ve Klan altyapisi icin bellek ici onbellekler ---
// usernameLower -> ws (DM yonlendirme ve "cevrimici mi" kontrolu icin)
const onlineByUsername = new Map();
// usernameLower -> Set<clanNameLower>: bir kullanici en fazla MAX_CLANS_PER_USER klana uye olabilir
const userClans = new Map();
// clanNameLower -> Set<usernameLower> (klan sohbetini sadece uyelere yollamak icin)
const clanMembersCache = new Map();
const lastDmAt = new Map();
const lastClanChatAt = new Map();
const lastInviteAt = new Map();
const repClanByUser = new Map(); // usernameLower -> temsil edilen klan (piksel sayaci icin)

// Temsil edilen klana atilan pikseli say: bellekte topla, 10 sn'de bir toplu yaz (DB yukunu azaltir)
const pendingClanPixels = new Map();
function creditClanPixel(lower) {
  const nl = repClanByUser.get(lower);
  if (!nl || !myClanSet(lower).has(nl)) return;
  pendingClanPixels.set(nl, (pendingClanPixels.get(nl) || 0) + 1);
}
// Kullanici basina ve toplam piksel sayaclari (bellekte tutulur, 10 sn'de bir DB'ye yazilir)
const pendingUserPixels = new Map(); // usernameLower -> eklenecek
let totalPlaced = 0, pendingTotal = 0;
async function loadTotalPlaced() {
  const r = await pool.query("SELECT v FROM stats WHERE k='total_placed'");
  if (r.rows.length) totalPlaced = Number(r.rows[0].v);
  else {
    const c = await pool.query("SELECT COUNT(*) AS n FROM pixels");
    totalPlaced = Number(c.rows[0].n);
    await pool.query("INSERT INTO stats (k,v) VALUES ('total_placed',$1) ON CONFLICT (k) DO NOTHING", [totalPlaced]);
  }
}
let lastBroadcastTotal = -1;
setInterval(() => { // toplam sayiyi herkese canli yay (degistiyse)
  if (totalPlaced !== lastBroadcastTotal) { lastBroadcastTotal = totalPlaced; broadcast({ type: "total", n: totalPlaced }); }
}, 5000).unref();
function countPlacement(ws) {
  totalPlaced++; pendingTotal++;
  ws.sinceVerify = (ws.sinceVerify || 0) + 1;
  if (ws.username) {
    const l = ws.username.toLocaleLowerCase("tr");
    pendingUserPixels.set(l, (pendingUserPixels.get(l) || 0) + 1);
    ws.pixels = (ws.pixels || 0) + 1;
    try { ws.send(JSON.stringify({ type: "my_pixels", n: ws.pixels })); } catch {}
  }
}
setInterval(() => {
  if (pendingClanPixels.size) {
    const batch = [...pendingClanPixels]; pendingClanPixels.clear();
    for (const [nl, n] of batch) pool.query("UPDATE clans SET pixels_total = pixels_total + $2 WHERE name_lower=$1", [nl, n]).catch(() => {});
  }
  if (pendingUserPixels.size) {
    const batch = [...pendingUserPixels]; pendingUserPixels.clear();
    for (const [l, n] of batch) pool.query("UPDATE users SET pixels_placed = pixels_placed + $2 WHERE username_lower=$1", [l, n]).catch(() => {});
  }
  if (pendingTotal) {
    const n = pendingTotal; pendingTotal = 0;
    pool.query("INSERT INTO stats (k,v) VALUES ('total_placed',$1) ON CONFLICT (k) DO UPDATE SET v = stats.v + $1", [n]).catch(() => {});
  }
}, 10000).unref();
async function loadRepClan(ws) {
  const lower = ws.username.toLocaleLowerCase("tr");
  const r = await pool.query("SELECT rep_clan FROM users WHERE username_lower=$1", [lower]);
  if (r.rows.length && r.rows[0].rep_clan) repClanByUser.set(lower, r.rows[0].rep_clan);
  else repClanByUser.delete(lower);
  const pc = await pool.query("SELECT pixels_placed FROM users WHERE username_lower=$1", [lower]);
  ws.pixels = (pc.rows.length ? Number(pc.rows[0].pixels_placed) : 0) + (pendingUserPixels.get(lower) || 0);
  try { ws.send(JSON.stringify({ type: "my_pixels", n: ws.pixels })); } catch {}
}

function myClanSet(lower) { return userClans.get(lower) || new Set(); }
function cacheAddMember(clan, lower) {
  if (!userClans.has(lower)) userClans.set(lower, new Set());
  userClans.get(lower).add(clan);
  if (!clanMembersCache.has(clan)) clanMembersCache.set(clan, new Set());
  clanMembersCache.get(clan).add(lower);
}
function cacheRemoveMember(clan, lower) {
  userClans.get(lower)?.delete(clan);
  if (userClans.get(lower)?.size === 0) userClans.delete(lower);
  clanMembersCache.get(clan)?.delete(lower);
}
function normClan(v) { return (typeof v === "string" ? v : "").trim().toLocaleLowerCase("tr"); }
function sendTo(ws, obj) { if (ws && ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(obj)); }
function clanError(ws, reason) { sendTo(ws, { type: "clan_error", reason }); }

async function loadClanCaches() {
  const members = await pool.query("SELECT clan_name_lower, username_lower FROM clan_members");
  userClans.clear();
  clanMembersCache.clear();
  for (const row of members.rows) cacheAddMember(row.clan_name_lower, row.username_lower);
}

async function getClanFullInfo(nameLower, viewerLower) {
  const clanRes = await pool.query("SELECT * FROM clans WHERE name_lower=$1", [nameLower]);
  if (!clanRes.rows.length) return null;
  const clan = clanRes.rows[0];
  const membersRes = await pool.query(
    "SELECT username, role FROM clan_members WHERE clan_name_lower=$1 ORDER BY joined_at ASC",
    [nameLower]
  );
  const me = membersRes.rows.find((m) => m.username.toLocaleLowerCase("tr") === viewerLower);
  const myRank = me ? RANK[me.role] : 0;
  const bansRes = await pool.query("SELECT username FROM clan_bans WHERE clan_name_lower=$1 ORDER BY ts DESC", [nameLower]);
  let invites = [];
  if (myRank >= RANK.senior) {
    const inv = await pool.query(
      `SELECT COALESCE(u.username, i.to_lower) AS username, i.from_username
       FROM clan_invites i LEFT JOIN users u ON u.username_lower = i.to_lower
       WHERE i.clan_name_lower=$1 ORDER BY i.created_at DESC`,
      [nameLower]
    );
    invites = inv.rows.map((r) => ({ username: r.username, from: r.from_username }));
  }
  const pixelsTotal = Number(clan.pixels_total || 0) + (pendingClanPixels.get(nameLower) || 0);
  let rankTotal = null;
  if (pixelsTotal > 0) {
    const rt = await pool.query("SELECT COUNT(*) AS n FROM clans WHERE pixels_total > $1", [pixelsTotal]);
    rankTotal = Number(rt.rows[0].n) + 1;
  }
  return {
    key: nameLower,
    name: clan.name,
    title: clan.title || clan.name,
    description: clan.description,
    photo_data: clan.photo_data,
    owner: clan.owner_username,
    join_mode: clan.join_mode || "open",
    hidden: !!clan.hidden,
    members: membersRes.rows.map((m) => ({
      username: m.username,
      role: m.role,
      online: onlineByUsername.has(m.username.toLocaleLowerCase("tr"))
    })),
    bans: bansRes.rows.map((r) => r.username),
    invites,
    stats: { pixelsTotal, rankTotal }
  };
}

async function getMyRole(nameLower, meLower) {
  const r = await pool.query(
    "SELECT role FROM clan_members WHERE clan_name_lower=$1 AND username_lower=$2",
    [nameLower, meLower]
  );
  return r.rows.length ? r.rows[0].role : null;
}

function wireClanMsg(nameLower, row) {
  return {
    id: row.id, clan: nameLower,
    name: row.system ? "Sistem" : row.username,
    text: row.text, ts: new Date(row.ts).getTime(), system: !!row.system
  };
}

// Klan sohbeti KALICI: veritabaninda saklanir, hicbir zaman otomatik silinmez.
async function sendClanHistory(ws, nameLower, beforeId, prepend) {
  const params = [nameLower, CLAN_HISTORY_PAGE + 1];
  let sql = "SELECT id, username, text, system, ts FROM clan_messages WHERE clan_name_lower=$1";
  if (beforeId) { params.push(beforeId); sql += " AND id < $3"; }
  sql += " ORDER BY id DESC LIMIT $2";
  const r = await pool.query(sql, params);
  const hasMore = r.rows.length > CLAN_HISTORY_PAGE;
  const rows = r.rows.slice(0, CLAN_HISTORY_PAGE).reverse();
  sendTo(ws, {
    type: "clan_history", clan: nameLower, prepend: !!prepend, hasMore,
    messages: rows.map((row) => wireClanMsg(nameLower, row))
  });
}

// history: false | "all" | [clanNameLower,...]
async function sendMyClanInfo(ws, history) {
  if (!ws.username || ws.readyState !== WebSocket.OPEN) return;
  const meLower = ws.username.toLocaleLowerCase("tr");
  const clans = [];
  for (const nl of myClanSet(meLower)) {
    const info = await getClanFullInfo(nl, meLower);
    if (info) clans.push(info);
  }
  const rep = repClanByUser.get(meLower);
  sendTo(ws, { type: "my_clans", clans, rep: rep && myClanSet(meLower).has(rep) ? rep : null });
  if (history) {
    const targets = history === "all" ? clans.map((c) => c.key) : history;
    for (const nl of targets) {
      try { await sendClanHistory(ws, nl, null, false); } catch (e) { console.error("klan gecmisi hatasi:", e); }
    }
  }
}

async function refreshClanMembers(nameLower) {
  for (const memberLower of clanMembersCache.get(nameLower) || []) {
    const mWs = onlineByUsername.get(memberLower);
    if (mWs) { try { await sendMyClanInfo(mWs); } catch {} }
  }
}

async function postClanMessage(nameLower, username, text, system = false) {
  const r = await pool.query(
    "INSERT INTO clan_messages (clan_name_lower, username, text, system) VALUES ($1,$2,$3,$4) RETURNING id, ts",
    [nameLower, username, text, system]
  );
  const payload = JSON.stringify({
    type: "clan_chat",
    ...wireClanMsg(nameLower, { id: r.rows[0].id, username, text, system, ts: r.rows[0].ts })
  });
  for (const memberLower of clanMembersCache.get(nameLower) || []) {
    const mWs = onlineByUsername.get(memberLower);
    if (mWs && mWs.readyState === WebSocket.OPEN) mWs.send(payload);
  }
}
async function clanSystem(nameLower, text) {
  try { await postClanMessage(nameLower, "Sistem", text, true); }
  catch (e) { console.error("klan sistem mesaji hatasi:", e); }
}

async function sendClanInvites(ws) {
  if (!ws.username || ws.readyState !== WebSocket.OPEN) return;
  const lower = ws.username.toLocaleLowerCase("tr");
  const r = await pool.query(
    `SELECT i.clan_name_lower, c.name, i.from_username
     FROM clan_invites i JOIN clans c ON c.name_lower = i.clan_name_lower
     WHERE i.to_lower=$1 ORDER BY i.created_at DESC LIMIT 50`,
    [lower]
  );
  sendTo(ws, {
    type: "clan_invites",
    invites: r.rows.map((x) => ({ key: x.clan_name_lower, clan: x.name, from: x.from_username }))
  });
}

// Bir kullaniciyi klana ekler (limit kontrolu cagirana ait degil, burada yapilir)
async function addMemberToClan(ws, nameLower) {
  const meLower = ws.username.toLocaleLowerCase("tr");
  if (myClanSet(meLower).has(nameLower)) { clanError(ws, "Zaten bu klanın üyesisin."); return false; }
  if (myClanSet(meLower).size >= MAX_CLANS_PER_USER) {
    clanError(ws, `En fazla ${MAX_CLANS_PER_USER} klana üye olabilirsin.`);
    return false;
  }
  const banned = await pool.query("SELECT 1 FROM clan_bans WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, meLower]);
  if (banned.rows.length) { clanError(ws, "Bu klandan yasaklısın."); return false; }
  await pool.query(
    "INSERT INTO clan_members (clan_name_lower, username, username_lower, role) VALUES ($1,$2,$3,'member') ON CONFLICT DO NOTHING",
    [nameLower, ws.username, meLower]
  );
  await pool.query("DELETE FROM clan_invites WHERE clan_name_lower=$1 AND to_lower=$2", [nameLower, meLower]);
  cacheAddMember(nameLower, meLower);
  await sendMyClanInfo(ws, [nameLower]);
  await clanSystem(nameLower, `${ws.username} klana katıldı.`);
  await refreshClanMembers(nameLower);
  return true;
}

// Basit kufur/argo/+18 kelime filtresi. Kelime sinirlarina gore kontrol
// ediyoruz (orn. "sik" gecen "sikayet" gibi masum kelimeleri yanlislikla
// yakalamamak icin). Cekim/kisaltma varyasyonlarinin cogunu tek tek
// listeye ekliyoruz (kok bulma/stemming yapmiyoruz), bu yuzden %100
// kapsama garanti degil - yeni bir kelime/varyasyon fark edersen
// listeye eklemen yeterli.
const BANNED_WORDS = [
  // kisaltmalar
  "amk", "aq", "amq", "mk", "oç", "oc", "sg", "sgt", "oe",
  // kufur/hakaret kokleri ve cekimleri
  "orospu", "orospi", "piç", "pic", "piçkurusu", "kahpe", "pezevenk",
  "şerefsiz", "serefsiz", "namussuz", "yavşak", "yavsak", "sürtük",
  "surtuk", "kancık", "kancik", "kaltak", "ibne", "ibnelik",
  "gerizekalı", "gerizekali", "geri zekalı", "geri zekali", "mal",
  "embesil", "dangalak", "dallama", "aptal şey", "it", "köpek herif",
  "hayvan herif", "şerefsizlik", "serefsizlik",
  // cinsel organ / cinsel icerik kokleri ve cekimleri
  "yarrak", "yarak", "yarrağı", "yarragi", "yarrağım", "yarragim",
  "sik", "sikim", "sikik", "sikeyim", "sikerim", "sikiyim", "sikilmiş",
  "sikilmis", "siktir", "sikiş", "sikis", "sikişmek", "sikismek",
  "götveren", "gotveren", "göt", "got", "götü", "gotu", "amcık",
  "amcik", "am", "taşak", "tasak", "yumurta herif",
  "porno", "porn", "pornografik", "seks", "sex", "sekse", "sexe",
  "orgazm", "fetiş", "fetis",
  "düzüşmek", "duzusmek", "düzerim", "duzerim", "düzeyim", "duzeyim"
];
const BANNED_WORDS_REGEX = new RegExp(
  "(^|[^a-zçğıöşü0-9])(" + BANNED_WORDS.join("|") + ")([^a-zçğıöşü0-9]|$)",
  "i"
);
function containsBannedWord(text) {
  return BANNED_WORDS_REGEX.test(text.toLocaleLowerCase("tr"));
}

const SESSION_MS = 30 * 24 * 3600 * 1000;
const sha256 = (t) => crypto.createHash("sha256").update(t).digest("hex");
async function issueSession(ws, usernameLower) {
  try {
    const token = crypto.randomBytes(24).toString("base64url");
    await pool.query("INSERT INTO sessions (token_hash, username_lower, expires_ts) VALUES ($1,$2,$3)", [sha256(token), usernameLower, Date.now() + SESSION_MS]);
    // Kullanici basina en fazla 8 oturum
    await pool.query(`DELETE FROM sessions WHERE username_lower=$1 AND token_hash NOT IN (SELECT token_hash FROM sessions WHERE username_lower=$1 ORDER BY expires_ts DESC LIMIT 8)`, [usernameLower]);
    ws.send(JSON.stringify({ type: "session", token }));
  } catch (err) { console.error("oturum olusturulamadi:", err && err.message); }
}
function isFounderName(lower) { return FOUNDERS.has(lower); }
function isModName(lower) { return FOUNDERS.has(lower) || MODERATORS.has(lower) || dynMods.has(lower); }
function isFounder(ws) { return !!ws.username && isFounderName(ws.username.toLocaleLowerCase("tr")); }
function isModerator(ws) { return !!ws.username && isModName(ws.username.toLocaleLowerCase("tr")); }
function roleFields(ws) { return { moderator: isModerator(ws), founder: isFounder(ws) }; }
function banLeft(lower) {
  const t = userBans.get(lower);
  if (t === undefined) return 0;
  if (t !== Infinity && t <= Date.now()) { userBans.delete(lower); pool.query("DELETE FROM user_bans WHERE username_lower=$1", [lower]).catch(() => {}); return 0; }
  return t;
}
function banMessage(t) {
  if (t === Infinity) return "Hesabın kalıcı olarak yasaklandı.";
  const m = Math.max(1, Math.ceil((t - Date.now()) / 60000));
  return m >= 1440 ? `Hesabın geçici olarak yasaklandı (yaklaşık ${Math.ceil(m / 1440)} gün kaldı).` : m >= 60 ? `Hesabın geçici olarak yasaklandı (yaklaşık ${Math.ceil(m / 60)} saat kaldı).` : `Hesabın geçici olarak yasaklandı (${m} dk kaldı).`;
}
// Susturulmus kullanici ise mesaji engeller ve bilgi verir
function checkMuted(ws, replyType) {
  const until = mutedUntil.get(ws.username.toLocaleLowerCase("tr"));
  if (until && until > Date.now()) {
    const mins = Math.ceil((until - Date.now()) / 60000);
    if (ws.readyState === WebSocket.OPEN) {
      ws.send(JSON.stringify({ type: replyType || "chat_blocked", reason: `Susturuldun, ${mins} dk sonra tekrar yazabilirsin.` }));
    }
    return true;
  }
  return false;
}

function broadcast(obj) {
  const payload = JSON.stringify(obj);
  wss.clients.forEach((client) => {
    if (client.readyState !== WebSocket.OPEN) return;
    if (client.bufferedAmount > 16 * 1024 * 1024) { client.terminate(); return; } // yavas tuketici bellegi sismesin
    client.send(payload);
  });
}

// Sohbet gecmisini 24 saatte bir otomatik temizle (istek uzerine).
const CHAT_HISTORY_MAX_AGE_MS = 24 * 60 * 60 * 1000;
setInterval(() => {
  for (const c of CHANNELS) chatHistoryByChannel.set(c, []);
  repeatTracker.clear();
  broadcast({ type: "chat_clear" });
  console.log("Sohbet gecmisi 24 saatlik periyotla temizlendi.");
}, CHAT_HISTORY_MAX_AGE_MS);

async function ensureSchema() {
  await pool.query(`
    CREATE TABLE IF NOT EXISTS pixels (
      x INT NOT NULL,
      y INT NOT NULL,
      color TEXT NOT NULL,
      PRIMARY KEY (x, y)
    );
  `);
  // Kullanicilar ayri bir tabloda tutuluyor (piksel verisiyle karismasin
  // diye). username_lower, "Ahmet" ile "ahmet"in ayni kisi sayilip
  // ikinci kez alinamamasini garanti eder; username ekranda gosterilen
  // orijinal (buyuk/kucuk harfli) haldir.
  await pool.query(`
    CREATE TABLE IF NOT EXISTS users (
      username_lower TEXT PRIMARY KEY,
      username TEXT NOT NULL,
      password_hash TEXT NOT NULL,
      created_at TIMESTAMPTZ DEFAULT NOW()
    );
  `);
  // Tablo zaten varolan kullanicilarla birlikte duruyor olabilir, o yuzden
  // yeni sutunlari ALTER ile (var olan veriyi bozmadan) ekliyoruz.
  await pool.query(`ALTER TABLE users ADD COLUMN IF NOT EXISTS avatar_data TEXT;`);
  await pool.query(`ALTER TABLE users ADD COLUMN IF NOT EXISTS bio TEXT NOT NULL DEFAULT '';`);
  // Arkadaslik: tek satirda yon bilgisi (kim istek atti) + durum tutuluyor.
  // accepted olunca iki yonlu arkadaslik anlamina geliyor.
  await pool.query(`
    CREATE TABLE IF NOT EXISTS friend_requests (
      from_lower TEXT NOT NULL,
      to_lower TEXT NOT NULL,
      status TEXT NOT NULL DEFAULT 'pending',
      created_at TIMESTAMPTZ DEFAULT NOW(),
      PRIMARY KEY (from_lower, to_lower)
    );
  `);
  // Klanlar da kendi tablosunda - piksel ve kullanici verisinden ayri.
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clans (
      name_lower TEXT PRIMARY KEY,
      name TEXT NOT NULL,
      description TEXT NOT NULL DEFAULT '',
      photo_data TEXT,
      owner_username TEXT NOT NULL,
      created_at TIMESTAMPTZ DEFAULT NOW()
    );
  `);
  await pool.query(`ALTER TABLE clans ADD COLUMN IF NOT EXISTS join_mode TEXT NOT NULL DEFAULT 'open';`);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clan_members (
      clan_name_lower TEXT NOT NULL REFERENCES clans(name_lower) ON DELETE CASCADE,
      username TEXT NOT NULL,
      username_lower TEXT NOT NULL,
      role TEXT NOT NULL DEFAULT 'member',
      joined_at TIMESTAMPTZ DEFAULT NOW(),
      PRIMARY KEY (clan_name_lower, username_lower)
    );
  `);
  // Klan sohbeti kalici: mesajlar hicbir zaman otomatik silinmez.
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clan_messages (
      id SERIAL PRIMARY KEY,
      clan_name_lower TEXT NOT NULL REFERENCES clans(name_lower) ON DELETE CASCADE,
      username TEXT NOT NULL,
      text TEXT NOT NULL,
      system BOOLEAN NOT NULL DEFAULT FALSE,
      ts TIMESTAMPTZ NOT NULL DEFAULT NOW()
    );
  `);
  await pool.query(`CREATE INDEX IF NOT EXISTS clan_messages_clan_id ON clan_messages (clan_name_lower, id);`);
  await pool.query(`ALTER TABLE clans ADD COLUMN IF NOT EXISTS title TEXT NOT NULL DEFAULT '';`);
  await pool.query(`ALTER TABLE clans ADD COLUMN IF NOT EXISTS hidden BOOLEAN NOT NULL DEFAULT FALSE;`);
  await pool.query(`ALTER TABLE clans ADD COLUMN IF NOT EXISTS pixels_total BIGINT NOT NULL DEFAULT 0;`);
  await pool.query(`ALTER TABLE users ADD COLUMN IF NOT EXISTS rep_clan TEXT;`);
  await pool.query(`ALTER TABLE users ADD COLUMN IF NOT EXISTS pixels_placed BIGINT NOT NULL DEFAULT 0;`);
  await pool.query(`CREATE TABLE IF NOT EXISTS stats (k TEXT PRIMARY KEY, v BIGINT NOT NULL DEFAULT 0);`);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clan_daily (
      clan_name_lower TEXT NOT NULL REFERENCES clans(name_lower) ON DELETE CASCADE,
      day DATE NOT NULL DEFAULT CURRENT_DATE,
      pixels INTEGER NOT NULL DEFAULT 0,
      PRIMARY KEY (clan_name_lower, day)
    );
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clan_bans (
      clan_name_lower TEXT NOT NULL REFERENCES clans(name_lower) ON DELETE CASCADE,
      username_lower TEXT NOT NULL,
      username TEXT NOT NULL,
      banned_by TEXT NOT NULL,
      ts TIMESTAMPTZ NOT NULL DEFAULT NOW(),
      PRIMARY KEY (clan_name_lower, username_lower)
    );
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS clan_invites (
      clan_name_lower TEXT NOT NULL REFERENCES clans(name_lower) ON DELETE CASCADE,
      to_lower TEXT NOT NULL,
      from_username TEXT NOT NULL,
      created_at TIMESTAMPTZ DEFAULT NOW(),
      PRIMARY KEY (clan_name_lower, to_lower)
    );
  `);
  await pool.query(`CREATE TABLE IF NOT EXISTS sessions (token_hash TEXT PRIMARY KEY, username_lower TEXT NOT NULL, expires_ts BIGINT NOT NULL);`);
  await pool.query(`DELETE FROM sessions WHERE expires_ts < $1`, [Date.now()]);
  await pool.query(`CREATE TABLE IF NOT EXISTS site_mods (username_lower TEXT PRIMARY KEY, added_by TEXT NOT NULL, created_at TIMESTAMPTZ DEFAULT NOW());`);
  await pool.query(`CREATE TABLE IF NOT EXISTS user_bans (username_lower TEXT PRIMARY KEY, username TEXT NOT NULL, until_ts BIGINT, banned_by TEXT NOT NULL, created_at TIMESTAMPTZ DEFAULT NOW());`);
  const mr = await pool.query("SELECT username_lower FROM site_mods");
  mr.rows.forEach((r) => dynMods.add(r.username_lower));
  const br = await pool.query("SELECT username_lower, until_ts FROM user_bans");
  br.rows.forEach((r) => userBans.set(r.username_lower, r.until_ts === null ? Infinity : Number(r.until_ts)));
}

// Tahta bellekte tutulur: her baglantida tum tabloyu taramak DoS'a acik olurdu.
let boardMap = null, boardLoading = null, boardJson = null;
async function loadBoard() {
  if (!boardMap) {
    if (!boardLoading) boardLoading = pool.query("SELECT x,y,color FROM pixels").then((res) => {
      boardMap = new Map(res.rows.map((r) => [r.x * 100000 + r.y, r]));
    }).finally(() => { boardLoading = null; });
    await boardLoading;
  }
  // JSON metni bir kez uretilir, piksel degisene kadar her baglantiya ayni metin gider
  if (boardJson === null) boardJson = JSON.stringify([...boardMap.values()]);
  return boardJson;
}

// Cloudflare/Render arkasinda degilse (dogrudan internete aciksa) TRUST_PROXY_HEADERS=0 yapin
const TRUST_PROXY_HEADERS = process.env.TRUST_PROXY_HEADERS !== "0";
function cleanIp(v) {
  if (typeof v !== "string") return null;
  v = v.trim().replace(/^::ffff:/, "");
  return /^[0-9a-fA-F:.]{3,45}$/.test(v) ? v : null;
}
function getClientIp(req) {
  // Render, Cloudflare arkasinda calisir. Cloudflare bu basliklari kendisi
  // yazar (istemci sahteleyemez). X-Forwarded-For'un ILK elemani ise
  // istemci tarafindan sahtelenebilir, bu yuzden sadece son care.
  const h = req.headers;
  return (
    (TRUST_PROXY_HEADERS && cleanIp(h["cf-connecting-ip"])) ||
    (TRUST_PROXY_HEADERS && cleanIp(h["true-client-ip"])) ||
    cleanIp((h["x-forwarded-for"] || "").split(",").pop()) ||
    cleanIp(req.socket.remoteAddress) ||
    "unknown"
  );
}

wss.on("connection", async (ws, req) => {
  ws.clientIp = getClientIp(req);
  ws.isAlive = true;
  ws.on("pong", () => { ws.isAlive = true; });
  ws.on("error", () => {});
  if (!dbReady) { try { ws.close(1013, "Baslatiliyor"); } catch (_) {} return; }

  // --- Bot korumasi: ban / baglanti sayisi / baglanti hizi ---
  noteConn();
  if (ALLOWED_ORIGINS.length && !ALLOWED_ORIGINS.includes(req.headers.origin || "")) { ws.close(1008, "Origin"); return; }
  if (wss.clients.size > MAX_TOTAL_CONN) { ws.close(1013, "Sunucu dolu"); return; }
  if (isBanned(ws.clientIp)) { ws.close(1008, "Gecici olarak engellendin"); return; }
  const cur = connCountByIp.get(ws.clientIp) || 0;
  if (cur >= (underAttack() ? 2 : MAX_CONN_PER_IP)) { ws.close(1008, "Cok fazla baglanti"); return; }
  const nowC = Date.now();
  const log = (newConnLog.get(ws.clientIp) || []).filter((t) => nowC - t < 60000);
  log.push(nowC);
  newConnLog.set(ws.clientIp, log);
  if (log.length > (underAttack() ? 6 : MAX_NEW_CONN_PER_MIN)) { banIp(ws.clientIp, "baglanti seli"); ws.close(1008, "Cok fazla baglanti"); return; }
  connCountByIp.set(ws.clientIp, cur + 1);
  ws.on("close", () => {
    const n = (connCountByIp.get(ws.clientIp) || 1) - 1;
    if (n <= 0) connCountByIp.delete(ws.clientIp); else connCountByIp.set(ws.clientIp, n);
  });
  scheduleOnline();

  ws.on("close", () => {
    // biraz gecikmeyle yayinlayalim ki ws zaten clients setinden cikmis olsun
    scheduleOnline();
    if (ws.username) {
      const lower = ws.username.toLocaleLowerCase("tr");
      if (onlineByUsername.get(lower) === ws) onlineByUsername.delete(lower);
    }
  });

  try {
    const board = await loadBoard();
    ws.send('{"type":"init","board":' + board + ',' + JSON.stringify({
      chatByChannel: Object.fromEntries(chatHistoryByChannel),
      online: wss.clients.size,
      total: totalPlaced,
      version: 5 // 4 = klan penceresi: baslik/gizli/yasak/kidemli uye/temsil/istatistik
    }).slice(1));
  } catch (err) {
    console.error("Tahta yuklenirken hata:", err);
  }

  ws.on("message", async (msg, isBinary) => {
    if (isBinary) { addStrike(ws, "binary mesaj", 2); return; }
    if (!allowMessage(ws)) { addStrike(ws, "mesaj seli"); return; }
    let data;
    try {
      data = JSON.parse(msg);
    } catch {
      addStrike(ws, "gecersiz JSON");
      return;
    }
    if (!data || typeof data !== "object" || Array.isArray(data) || typeof data.type !== "string") {
      addStrike(ws, "gecersiz mesaj");
      return;
    }
    const heavy = HEAVY_TYPES.has(data.type);
    if (!allowGlobal(heavy)) return;            // sunucu geneli asiri yuk: sessizce birak
    if (heavy && !allowHeavy(ws)) { addStrike(ws, "agir islem seli", 0.25); return; }
    for (const k of Object.keys(data)) {
      if (k === "__proto__" || k === "constructor" || k === "prototype") { delete data[k]; continue; }
      if (typeof data[k] === "string" && k !== "password") data[k] = data[k].replace(BAD_CHARS, "");
    }

    if (data.type === "get_captcha") {
      const nowG = Date.now();
      if (nowG - (lastCaptchaAt.get(ws.clientIp) || 0) < 1200) { addStrike(ws, "captcha seli", 0.5); return; }
      lastCaptchaAt.set(ws.clientIp, nowG);
      const c = makeCaptcha();
      ws.send(JSON.stringify({ type: "captcha", id: c.id, svg: c.svg }));
      return;
    }
    if (data.type === "verify_human") {
      const c = typeof data.id === "string" ? captchas.get(data.id) : null;
      const ans = typeof data.answer === "string" ? data.answer.trim().toUpperCase() : "";
      if (!c || Date.now() > c.exp) {
        ws.send(JSON.stringify({ type: "human_fail", reason: "Kodun süresi doldu, yeni kod alındı." }));
        return;
      }
      c.tries++;
      if (ans && ans === c.answer) {
        captchas.delete(data.id);
        ws.human = true;
        ws.verifiedUntil = Date.now() + RECHECK_MS; ws.sinceVerify = 0;
        loginFailsByIp.delete(ws.clientIp);
        humanIps.set(ws.clientIp, Date.now() + HUMAN_TTL_MS);
        ws.send(JSON.stringify({ type: "human_ok" }));
      } else {
        captchas.delete(data.id); // her kod tek kullanimlik
        addStrike(ws, "captcha denemesi", 0.5);
        ws.send(JSON.stringify({ type: "human_fail", reason: "Kod yanlış, yeni kod alındı." }));
      }
      return;
    }

    if (data.type === "register" || data.type === "login") {
      const action = data.type;
      let { username, password } = data;
      username = typeof username === "string" ? username.trim() : "";
      password = typeof password === "string" ? password : "";

      const sendAuthError = (reason) => {
        if (ws.readyState === WebSocket.OPEN) {
          ws.send(JSON.stringify({ type: "auth_error", action, reason }));
        }
      };

      if (action === "register" && !isHuman(ws)) {
        ws.send(JSON.stringify({ type: "need_human", reason: "register" }));
        return;
      }

      // --- IP basina kayit/giris hizini sinirla ---
      const now = Date.now();
      const lastAuth = lastAuthAt.get(ws.clientIp) || 0;
      if (now - lastAuth < AUTH_COOLDOWN_MS) {
        sendAuthError("Çok hızlı deniyorsun, birkaç saniye bekle.");
        return;
      }
      lastAuthAt.set(ws.clientIp, now);

      if (!USERNAME_REGEX.test(username)) {
        sendAuthError("Kullanıcı adı 3-20 karakter olmalı, sadece harf/rakam/_ içerebilir.");
        return;
      }
      if (password.length < 6 || password.length > 72) {
        sendAuthError("Şifre en az 6 karakter olmalı.");
        return;
      }

      const usernameLower = username.toLocaleLowerCase("tr");
      if (action === "login") {
        const lf = loginFailsByIp.get(ws.clientIp);
        if (lf && Date.now() - lf.ts < 10 * 60 * 1000 && lf.n >= 3) { // 3 hatali denemeden sonra insan dogrulamasi
          ws.send(JSON.stringify({ type: "need_human", reason: "login" }));
          return;
        }
      }

      try {
        if (action === "register") {
          if (password.length < 8 || COMMON_PASSWORDS.has(password.toLowerCase()) || password.toLowerCase() === usernameLower) { sendAuthError("Şifre en az 8 karakter olmalı ve kolay tahmin edilebilir olmamalı."); return; }
          if ((MODERATORS.has(usernameLower) || FOUNDERS.has(usernameLower)) && !(FOUNDERS.has(usernameLower) && process.env.ALLOW_FOUNDER_REGISTER === "1")) { sendAuthError("Bu kullanıcı adı zaten alınmış."); return; }
          const nowR = Date.now();
          while (regLog.length && nowR - regLog[0] > 60000) regLog.shift();
          if (regLog.length >= 30) { sendAuthError("Sunucu yoğun, biraz sonra tekrar dene."); return; }
          regLog.push(nowR);
          const hash = await bcryptLimited(() => bcrypt.hash(password, 10));
          const result = await pool.query(
            `INSERT INTO users (username_lower, username, password_hash)
             VALUES ($1, $2, $3)
             ON CONFLICT (username_lower) DO NOTHING
             RETURNING username`,
            [usernameLower, username, hash]
          );
          if (result.rows.length === 0) {
            sendAuthError("Bu kullanıcı adı zaten alınmış.");
            return;
          }
          ws.username = result.rows[0].username;
          onlineByUsername.set(usernameLower, ws);
          ws.send(JSON.stringify({ type: "auth_ok", action, username: ws.username, ...roleFields(ws) }));
        } else {
          const result = await pool.query(
            "SELECT username, password_hash FROM users WHERE username_lower = $1",
            [usernameLower]
          );
          if (result.rows.length === 0) {
            try { await bcryptLimited(() => bcrypt.compare(password, DUMMY_HASH)); } catch {}
            { const f2 = loginFailsByIp.get(ws.clientIp) || { n: 0, ts: Date.now() }; if (Date.now() - f2.ts > 10 * 60 * 1000) { f2.n = 0; f2.ts = Date.now(); } f2.n++; loginFailsByIp.set(ws.clientIp, f2); }
            sendAuthError("Kullanıcı adı veya şifre hatalı.");
            return;
          }
          const row = result.rows[0];
          const bl = banLeft(usernameLower);
          if (bl) { sendAuthError(banMessage(bl)); return; }
          const fl = failedLogins.get(usernameLower);
          if (fl && fl.until && fl.until > Date.now()) {
            sendAuthError("Çok fazla hatalı deneme. Bu hesap birkaç dakika kilitlendi.");
            return;
          }
          const ok = await bcryptLimited(() => bcrypt.compare(password, row.password_hash));
          if (!ok) {
            const f = failedLogins.get(usernameLower) || { n: 0, ts: Date.now(), until: 0 };
            if (Date.now() - f.ts > 10 * 60 * 1000) { f.n = 0; f.ts = Date.now(); }
            f.n++;
            if (f.n >= LOGIN_FAIL_LIMIT) { f.until = Date.now() + LOGIN_LOCK_MS; f.n = 0; }
            failedLogins.set(usernameLower, f);
            addStrike(ws, "hatali giris", 0.5);
            { const f2 = loginFailsByIp.get(ws.clientIp) || { n: 0, ts: Date.now() }; if (Date.now() - f2.ts > 10 * 60 * 1000) { f2.n = 0; f2.ts = Date.now(); } f2.n++; loginFailsByIp.set(ws.clientIp, f2); }
            sendAuthError("Kullanıcı adı veya şifre hatalı.");
            return;
          }
          failedLogins.delete(usernameLower);
          ws.username = row.username;
          onlineByUsername.set(usernameLower, ws);
          ws.human = true; // sifreyle giris yapan hesap dogrulanmis sayilir
          ws.verifiedUntil = Date.now() + RECHECK_MS; ws.sinceVerify = 0;
          loginFailsByIp.delete(ws.clientIp);
          ws.send(JSON.stringify({ type: "auth_ok", action, username: ws.username, ...roleFields(ws) }));
        }
        await issueSession(ws, ws.username.toLocaleLowerCase("tr"));
        // Giris/kayit basarili oldu: klan bilgisi + sohbet gecmisi + bekleyen davetler
        await loadRepClan(ws);
        await sendMyClanInfo(ws, "all");
        await sendClanInvites(ws);
      } catch (err) {
        if (err && err.message === "busy") { sendAuthError("Sunucu yoğun, birkaç saniye sonra tekrar dene."); return; }
        console.error(`${action} hatasi:`, err);
        sendAuthError("Sunucu hatası, tekrar dene.");
      }
      return;
    }

    if (data.type === "resume") {
      const tok = typeof data.token === "string" ? data.token : "";
      if (ws.username || !/^[A-Za-z0-9_-]{20,64}$/.test(tok)) { if (!ws.username) sendTo(ws, { type: "session_invalid" }); return; }
      try {
        const q = await pool.query(
          "SELECT s.username_lower, u.username FROM sessions s JOIN users u ON u.username_lower=s.username_lower WHERE s.token_hash=$1 AND s.expires_ts > $2",
          [sha256(tok), Date.now()]);
        if (!q.rows.length) { addStrike(ws, "gecersiz oturum", 0.5); sendTo(ws, { type: "session_invalid" }); return; }
        const lower = q.rows[0].username_lower;
        const bl = banLeft(lower);
        if (bl) { sendTo(ws, { type: "session_invalid", reason: banMessage(bl) }); return; }
        ws.username = q.rows[0].username;
        onlineByUsername.set(lower, ws);
        ws.human = true; ws.verifiedUntil = Date.now() + RECHECK_MS; ws.sinceVerify = 0;
        ws.send(JSON.stringify({ type: "auth_ok", action: "resume", username: ws.username, ...roleFields(ws) }));
        await loadRepClan(ws);
        await sendMyClanInfo(ws, "all");
        await sendClanInvites(ws);
      } catch (err) { console.error("resume hatasi:", err && err.message); }
      return;
    }

    if (data.type === "logout") {
      if (typeof data.token === "string" && /^[A-Za-z0-9_-]{20,64}$/.test(data.token)) pool.query("DELETE FROM sessions WHERE token_hash=$1", [sha256(data.token)]).catch(() => {});
      if (ws.username) onlineByUsername.delete(ws.username.toLocaleLowerCase("tr"));
      ws.username = null;
      return;
    }

    // --- Profil: baskasinin hesabini inceleme + kendi fotograf/bio'nu guncelleme ---
    if (data.type === "get_profile") {
      const targetUsername = typeof data.username === "string" ? data.username.trim() : "";
      const targetLower = targetUsername.toLocaleLowerCase("tr");
      try {
        const userRes = await pool.query(
          "SELECT username, avatar_data, bio, pixels_placed FROM users WHERE username_lower=$1",
          [targetLower]
        );
        if (userRes.rows.length === 0) {
          ws.send(JSON.stringify({ type: "profile", username: targetUsername, found: false }));
          return;
        }
        const row = userRes.rows[0];
        let clanNames = [];
        const clanLowers = [...myClanSet(targetLower)];
        if (clanLowers.length) {
          const clanRes = await pool.query("SELECT name FROM clans WHERE name_lower = ANY($1) ORDER BY name", [clanLowers]);
          clanNames = clanRes.rows.map((r) => r.name);
        }
        let friendStatus = "none"; // none | pending_sent | pending_received | friends | self
        if (ws.username) {
          const meLower = ws.username.toLocaleLowerCase("tr");
          if (meLower === targetLower) {
            friendStatus = "self";
          } else {
            const fr = await pool.query(
              `SELECT from_lower, status FROM friend_requests
               WHERE (from_lower=$1 AND to_lower=$2) OR (from_lower=$2 AND to_lower=$1)`,
              [meLower, targetLower]
            );
            if (fr.rows.length) {
              const r = fr.rows[0];
              if (r.status === "accepted") friendStatus = "friends";
              else friendStatus = r.from_lower === meLower ? "pending_sent" : "pending_received";
            }
          }
        }
        ws.send(JSON.stringify({
          type: "profile", found: true, username: row.username,
          avatar_data: row.avatar_data, bio: row.bio,
          clans: clanNames, friendStatus,
          siteRole: isFounderName(targetLower) ? "founder" : isModName(targetLower) ? "mod" : "user",
          pixels: Number(row.pixels_placed || 0) + (pendingUserPixels.get(targetLower) || 0),
          online: onlineByUsername.has(targetLower)
        }));
      } catch (err) {
        console.error("get_profile hatasi:", err);
      }
      return;
    }

    if (data.type === "get_user_clan") {
      const targetLower = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr").slice(0, 40);
      if (!targetLower) return;
      try {
        // Gizli klanlar sohbette gosterilmez
        const r = await pool.query(
          `SELECT c.name, c.photo_data FROM clan_members m JOIN clans c ON c.name_lower=m.clan_name_lower
           WHERE m.username_lower=$1 AND c.hidden=FALSE ORDER BY m.joined_at ASC LIMIT 1`, [targetLower]);
        sendTo(ws, { type: "user_clan", username: targetLower, role: isFounderName(targetLower) ? "founder" : isModName(targetLower) ? "mod" : null, clan: r.rows.length ? r.rows[0].name : null, photo: r.rows.length ? r.rows[0].photo_data : null });
      } catch (err) {
        console.error("get_user_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "get_avatar") {
      const targetLower = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr");
      if (!targetLower) return;
      try {
        const r = await pool.query("SELECT username, avatar_data FROM users WHERE username_lower=$1", [targetLower]);
        if (r.rows.length) {
          ws.send(JSON.stringify({ type: "avatar", username: r.rows[0].username, avatar_data: r.rows[0].avatar_data }));
        }
      } catch (err) {
        console.error("get_avatar hatasi:", err);
      }
      return;
    }

    if (data.type === "update_profile") {
      if (!ws.username) return;
      let { avatar_data, bio } = data;
      if (typeof avatar_data === "string" && avatar_data.length > MAX_AVATAR_BYTES) {
        ws.send(JSON.stringify({ type: "profile_error", reason: "Fotoğraf çok büyük, daha küçük bir resim dene." }));
        return;
      }
      if (typeof avatar_data === "string" && avatar_data && !isImageUri(avatar_data)) {
        ws.send(JSON.stringify({ type: "profile_error", reason: "Fotoğraf biçimi geçersiz." }));
        return;
      }
      bio = typeof bio === "string" ? bio.trim().slice(0, 150) : "";
      if (containsBannedWord(bio)) {
        ws.send(JSON.stringify({ type: "profile_error", reason: "Hakkında yazın uygunsuz içerik barındırıyor." }));
        return;
      }
      try {
        await pool.query(
          "UPDATE users SET avatar_data=COALESCE($1, avatar_data), bio=$2 WHERE username_lower=$3",
          [typeof avatar_data === "string" && avatar_data ? avatar_data : null, bio, ws.username.toLocaleLowerCase("tr")]
        );
        ws.send(JSON.stringify({ type: "profile_updated" }));
      } catch (err) {
        console.error("update_profile hatasi:", err);
        ws.send(JSON.stringify({ type: "profile_error", reason: "Kaydedilemedi, tekrar dene." }));
      }
      return;
    }

    // --- Arkadaslik ---
    if (data.type === "send_friend_request") {
      if (!ws.username) return;
      const meLower = ws.username.toLocaleLowerCase("tr");
      const targetLower = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr");
      if (!targetLower || targetLower === meLower) return;
      try {
        const existing = await pool.query(
          `SELECT status FROM friend_requests WHERE (from_lower=$1 AND to_lower=$2) OR (from_lower=$2 AND to_lower=$1)`,
          [meLower, targetLower]
        );
        if (existing.rows.length) {
          ws.send(JSON.stringify({ type: "friend_error", reason: "Zaten arkadaşsınız ya da istek bekliyor." }));
          return;
        }
        await pool.query(
          "INSERT INTO friend_requests (from_lower, to_lower, status) VALUES ($1,$2,'pending')",
          [meLower, targetLower]
        );
        ws.send(JSON.stringify({ type: "friend_request_sent", username: data.username }));
        const targetWs = onlineByUsername.get(targetLower);
        if (targetWs && targetWs.readyState === WebSocket.OPEN) {
          targetWs.send(JSON.stringify({ type: "friend_request_received", from: ws.username }));
        }
      } catch (err) {
        console.error("send_friend_request hatasi:", err);
      }
      return;
    }

    if (data.type === "respond_friend_request") {
      if (!ws.username) return;
      const meLower = ws.username.toLocaleLowerCase("tr");
      const fromLower = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr");
      const accept = !!data.accept;
      try {
        if (accept) {
          const r = await pool.query(
            "UPDATE friend_requests SET status='accepted' WHERE from_lower=$1 AND to_lower=$2 AND status='pending' RETURNING from_lower",
            [fromLower, meLower]
          );
          if (r.rows.length) {
            ws.send(JSON.stringify({ type: "friend_accepted", username: data.username }));
            const fromWs = onlineByUsername.get(fromLower);
            if (fromWs && fromWs.readyState === WebSocket.OPEN) {
              fromWs.send(JSON.stringify({ type: "friend_accepted", username: ws.username }));
            }
          }
        } else {
          await pool.query(
            "DELETE FROM friend_requests WHERE from_lower=$1 AND to_lower=$2 AND status='pending'",
            [fromLower, meLower]
          );
          ws.send(JSON.stringify({ type: "friend_declined", username: data.username }));
        }
      } catch (err) {
        console.error("respond_friend_request hatasi:", err);
      }
      return;
    }

    if (data.type === "list_friends") {
      if (!ws.username) return;
      const meLower = ws.username.toLocaleLowerCase("tr");
      try {
        const friends = await pool.query(
          `SELECT CASE WHEN from_lower=$1 THEN to_lower ELSE from_lower END AS friend_lower
           FROM friend_requests WHERE (from_lower=$1 OR to_lower=$1) AND status='accepted'`,
          [meLower]
        );
        const pending = await pool.query(
          "SELECT from_lower FROM friend_requests WHERE to_lower=$1 AND status='pending'",
          [meLower]
        );
        const lowers = [...friends.rows.map((r) => r.friend_lower), ...pending.rows.map((r) => r.from_lower)];
        let names = {};
        if (lowers.length) {
          const nameRes = await pool.query(
            "SELECT username_lower, username FROM users WHERE username_lower = ANY($1)",
            [lowers]
          );
          nameRes.rows.forEach((r) => { names[r.username_lower] = r.username; });
        }
        ws.send(JSON.stringify({
          type: "friends_list",
          friends: friends.rows.map((r) => ({
            username: names[r.friend_lower] || r.friend_lower,
            online: onlineByUsername.has(r.friend_lower)
          })),
          pendingIncoming: pending.rows.map((r) => names[r.from_lower] || r.from_lower)
        }));
      } catch (err) {
        console.error("list_friends hatasi:", err);
      }
      return;
    }

    // --- Ozel mesaj (DM) - kalici degil, sadece aninda iletilir ---
    if (data.type === "send_dm") {
      if (!ws.username) {
        ws.send(JSON.stringify({ type: "dm_error", reason: "DM göndermek için giriş yapmalısın." }));
        return;
      }
      if (checkMuted(ws, "dm_error")) return;
      let { to, text } = data;
      if (typeof to !== "string" || typeof text !== "string") return;
      text = text.trim().slice(0, 300);
      if (!text) return;
      if (containsBannedWord(text)) {
        ws.send(JSON.stringify({ type: "dm_error", reason: "Mesaj uygunsuz içerik nedeniyle gönderilemedi." }));
        return;
      }
      const dmNow = Date.now();
      const lastDm = lastDmAt.get(ws.clientIp) || 0;
      if (dmNow - lastDm < DM_COOLDOWN_MS) return;
      lastDmAt.set(ws.clientIp, dmNow);

      const toLower = to.trim().toLocaleLowerCase("tr");
      const targetWs = onlineByUsername.get(toLower);
      const payload = { type: "dm", from: ws.username, to, text, ts: dmNow };
      if (targetWs && targetWs.readyState === WebSocket.OPEN) {
        targetWs.send(JSON.stringify(payload));
        ws.send(JSON.stringify({ ...payload, self: true }));
      } else {
        ws.send(JSON.stringify({ type: "dm_error", reason: `${to} şu anda çevrimdışı.` }));
      }
      return;
    }

    // --- Klan (cok klanli, 4 rutbe, davet, yasak, kalici sohbet) ---
    if (data.type && String(data.type).includes("clan") && !ws.username && data.type !== "list_clans") {
      clanError(ws, "Oturumun düşmüş (bağlantı yenilenmiş olabilir). Hesabım'dan tekrar giriş yap.");
      return;
    }

    // Bir klanda islem yapanin ve hedefin rutbesini getirir
    const clanRanks = async (nameLower, aLower, tLower) => {
      const r = await pool.query(
        "SELECT username_lower, role FROM clan_members WHERE clan_name_lower=$1 AND username_lower = ANY($2)",
        [nameLower, [aLower, tLower]]
      );
      const m = {};
      r.rows.forEach((x) => (m[x.username_lower] = x.role));
      return { a: m[aLower] ?? null, t: m[tLower] ?? null };
    };

    if (data.type === "create_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      if (myClanSet(meLower).size >= MAX_CLANS_PER_USER) {
        clanError(ws, `En fazla ${MAX_CLANS_PER_USER} klana üye olabilirsin.`);
        return;
      }
      const name = typeof data.name === "string" ? data.name.trim() : "";
      const title = (typeof data.title === "string" ? data.title.trim() : "").slice(0, 40) || name;
      const description = typeof data.description === "string" ? data.description.trim().slice(0, 200) : "";
      const photo = typeof data.photo_data === "string" && data.photo_data ? data.photo_data : null;
      if (photo && !isImageUri(photo)) { clanError(ws, "Avatar geçersiz (png, jpeg, gif veya webp olmalı)."); return; }
      const hidden = !!data.hidden;
      const joinMode = data.open ? "open" : "invite";
      if (!CLAN_NEW_NAME_REGEX.test(name)) { clanError(ws, "Klan adı 2-30 karakter olmalı: harf, rakam ve . - _ kullanılabilir."); return; }
      if (containsBannedWord(name) || containsBannedWord(title) || containsBannedWord(description)) {
        clanError(ws, "Klan adı/başlığı/açıklaması uygunsuz içerik barındırıyor.");
        return;
      }
      if (photo && photo.length > MAX_CLAN_PHOTO_BYTES) { clanError(ws, "Avatar çok büyük."); return; }
      const nameLower = name.toLocaleLowerCase("tr");
      try {
        const result = await pool.query(
          `INSERT INTO clans (name_lower, name, title, description, owner_username, photo_data, join_mode, hidden)
           VALUES ($1,$2,$3,$4,$5,$6,$7,$8)
           ON CONFLICT (name_lower) DO NOTHING RETURNING name_lower`,
          [nameLower, name, title, description, ws.username, photo, joinMode, hidden]
        );
        if (!result.rows.length) { clanError(ws, "Bu klan adı zaten alınmış."); return; }
        await pool.query(
          "INSERT INTO clan_members (clan_name_lower, username, username_lower, role) VALUES ($1,$2,$3,'owner')",
          [nameLower, ws.username, meLower]
        );
        cacheAddMember(nameLower, meLower);
        await sendMyClanInfo(ws, [nameLower]);
        await clanSystem(nameLower, `${title} klanı ${ws.username} tarafından kuruldu.`);
      } catch (err) {
        console.error("create_clan hatasi:", err);
        clanError(ws, "Sunucu hatası, tekrar dene.");
      }
      return;
    }

    if (data.type === "list_clans") {
      const q = normClan(data.q);
      try {
        const esc = q.replace(/[\\%_]/g, "\\$&");
        const res = await pool.query(`
          SELECT c.name, c.title, c.description, c.photo_data, c.join_mode,
                 COUNT(m.username_lower) AS member_count
          FROM clans c LEFT JOIN clan_members m ON m.clan_name_lower = c.name_lower
          WHERE (c.hidden = FALSE OR c.name_lower = $1)
            AND ($1 = '' OR c.name_lower LIKE '%' || $2 || '%' OR LOWER(c.title) LIKE '%' || $2 || '%')
          GROUP BY c.name_lower, c.name, c.title, c.description, c.photo_data, c.join_mode
          ORDER BY member_count DESC
          LIMIT 50
        `, [q, esc]);
        sendTo(ws, {
          type: "clans_list",
          clans: res.rows.map((r) => ({
            name: r.name, title: r.title || r.name, description: r.description, photo_data: r.photo_data,
            join_mode: r.join_mode || "open", memberCount: Number(r.member_count)
          }))
        });
      } catch (err) {
        console.error("list_clans hatasi:", err);
      }
      return;
    }

    if (data.type === "refresh_clans") {
      try { await sendMyClanInfo(ws); await sendClanInvites(ws); } catch (err) { console.error("refresh hatasi:", err); }
      return;
    }

    if (data.type === "join_clan") {
      const nameLower = normClan(data.name);
      try {
        const clanRes = await pool.query("SELECT join_mode FROM clans WHERE name_lower=$1", [nameLower]);
        if (!clanRes.rows.length) { clanError(ws, "Klan bulunamadı."); return; }
        if ((clanRes.rows[0].join_mode || "open") !== "open") { clanError(ws, "Bu klan sadece davetle üye alıyor."); return; }
        await addMemberToClan(ws, nameLower);
      } catch (err) {
        console.error("join_clan hatasi:", err);
        clanError(ws, "Katılamadın, tekrar dene.");
      }
      return;
    }

    if (data.type === "leave_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.name || data.clan);
      if (!myClanSet(meLower).has(nameLower)) return;
      try {
        const role = await getMyRole(nameLower, meLower);
        await pool.query("DELETE FROM clan_members WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, meLower]);
        cacheRemoveMember(nameLower, meLower);
        if (role === "owner") {
          const next = await pool.query(
            `SELECT username, username_lower FROM clan_members WHERE clan_name_lower=$1
             ORDER BY (role='mod') DESC, (role='senior') DESC, joined_at ASC LIMIT 1`,
            [nameLower]
          );
          if (next.rows.length) {
            const n = next.rows[0];
            await pool.query("UPDATE clans SET owner_username=$1 WHERE name_lower=$2", [n.username, nameLower]);
            await pool.query("UPDATE clan_members SET role='owner' WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, n.username_lower]);
            await clanSystem(nameLower, `${ws.username} ayrıldı, klan sahipliği ${n.username} kullanıcısına geçti.`);
            await refreshClanMembers(nameLower);
          } else {
            await pool.query("DELETE FROM clans WHERE name_lower=$1", [nameLower]);
            clanMembersCache.delete(nameLower);
          }
        } else {
          await clanSystem(nameLower, `${ws.username} klandan ayrıldı.`);
          await refreshClanMembers(nameLower);
        }
        await sendMyClanInfo(ws);
      } catch (err) {
        console.error("leave_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "kick_clan_member" || data.type === "ban_clan_member") {
      const ban = data.type === "ban_clan_member";
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetLower = normClan(data.username);
      if (!myClanSet(meLower).has(nameLower) || !targetLower || targetLower === meLower) return;
      try {
        const { a, t } = await clanRanks(nameLower, meLower, targetLower);
        if (!t) return;
        if (RANK[a] < RANK.mod || RANK[a] <= RANK[t]) { clanError(ws, "Bu üyeye işlem yapma yetkin yok."); return; }
        await pool.query("DELETE FROM clan_members WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower]);
        cacheRemoveMember(nameLower, targetLower);
        if (ban) {
          await pool.query(
            "INSERT INTO clan_bans (clan_name_lower, username_lower, username, banned_by) VALUES ($1,$2,$3,$4) ON CONFLICT DO NOTHING",
            [nameLower, targetLower, data.username, ws.username]
          );
          await pool.query("DELETE FROM clan_invites WHERE clan_name_lower=$1 AND to_lower=$2", [nameLower, targetLower]);
        }
        await clanSystem(nameLower, ban ? `${data.username} klandan yasaklandı.` : `${data.username} klandan çıkarıldı.`);
        await refreshClanMembers(nameLower);
        const targetWs = onlineByUsername.get(targetLower);
        if (targetWs) {
          await sendMyClanInfo(targetWs);
          clanError(targetWs, ban ? "Bir klandan yasaklandın." : "Bir klandan çıkarıldın.");
        }
      } catch (err) {
        console.error("kick/ban hatasi:", err);
      }
      return;
    }

    if (data.type === "unban_clan_member") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetLower = normClan(data.username);
      if (!myClanSet(meLower).has(nameLower) || !targetLower) return;
      try {
        const role = await getMyRole(nameLower, meLower);
        if (RANK[role] < RANK.mod) { clanError(ws, "Yasağı kaldırma yetkin yok."); return; }
        await pool.query("DELETE FROM clan_bans WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower]);
        await refreshClanMembers(nameLower);
      } catch (err) {
        console.error("unban hatasi:", err);
      }
      return;
    }

    if (data.type === "set_clan_role") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetLower = normClan(data.username);
      const newRole = ["mod", "senior", "member"].includes(data.role) ? data.role : null;
      if (!newRole || !myClanSet(meLower).has(nameLower) || targetLower === meLower) return;
      try {
        const { a, t } = await clanRanks(nameLower, meLower, targetLower);
        if (!t) return;
        if (RANK[a] < RANK.mod || RANK[a] <= RANK[t] || RANK[a] <= RANK[newRole]) {
          clanError(ws, "Bu rütbeyi verme yetkin yok.");
          return;
        }
        await pool.query("UPDATE clan_members SET role=$3 WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower, newRole]);
        const label = { mod: "Moderatör", senior: "Kıdemli Üye", member: "Üye" }[newRole];
        await clanSystem(nameLower, `${data.username} kullanıcısının rütbesi: ${label}.`);
        await refreshClanMembers(nameLower);
      } catch (err) {
        console.error("set_clan_role hatasi:", err);
      }
      return;
    }

    if (data.type === "transfer_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetLower = normClan(data.username);
      if (!myClanSet(meLower).has(nameLower) || !targetLower || targetLower === meLower) return;
      try {
        if ((await getMyRole(nameLower, meLower)) !== "owner") { clanError(ws, "Sadece kurucu klanı devredebilir."); return; }
        const t = await pool.query("SELECT username FROM clan_members WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower]);
        if (!t.rows.length) { clanError(ws, "Bu kullanıcı klanın üyesi değil."); return; }
        const newOwner = t.rows[0].username;
        await pool.query("UPDATE clans SET owner_username=$1 WHERE name_lower=$2", [newOwner, nameLower]);
        await pool.query("UPDATE clan_members SET role='owner' WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower]);
        await pool.query("UPDATE clan_members SET role='mod' WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, meLower]);
        await clanSystem(nameLower, `${ws.username} klan sahipliğini ${newOwner} kullanıcısına devretti.`);
        await refreshClanMembers(nameLower);
      } catch (err) {
        console.error("transfer_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "update_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      if (!myClanSet(meLower).has(nameLower)) return;
      try {
        if ((await getMyRole(nameLower, meLower)) !== "owner") { clanError(ws, "Klanı sadece kurucu düzenleyebilir."); return; }
        const title = typeof data.title === "string" ? data.title.trim().slice(0, 40) : undefined;
        const description = typeof data.description === "string" ? data.description.trim().slice(0, 200) : undefined;
        const photo_data = typeof data.photo_data === "string" && data.photo_data ? data.photo_data : undefined;
        if (photo_data && !isImageUri(photo_data)) { clanError(ws, "Avatar geçersiz (png, jpeg, gif veya webp olmalı)."); return; }
        const join_mode = typeof data.open === "boolean" ? (data.open ? "open" : "invite") : undefined;
        const hidden = typeof data.hidden === "boolean" ? data.hidden : undefined;
        if ((title !== undefined && containsBannedWord(title)) || (description !== undefined && containsBannedWord(description))) {
          clanError(ws, "Başlık/açıklama uygunsuz içerik barındırıyor.");
          return;
        }
        if (title === "") { clanError(ws, "Başlık boş olamaz."); return; }
        if (photo_data && photo_data.length > MAX_CLAN_PHOTO_BYTES) { clanError(ws, "Avatar çok büyük."); return; }
        await pool.query(
          `UPDATE clans SET title=COALESCE($1,title), description=COALESCE($2,description), photo_data=COALESCE($3,photo_data),
           join_mode=COALESCE($4,join_mode), hidden=COALESCE($5,hidden) WHERE name_lower=$6`,
          [title, description, photo_data, join_mode, hidden, nameLower]
        );
        if (data.clear_photo === true) await pool.query("UPDATE clans SET photo_data=NULL WHERE name_lower=$1", [nameLower]);
        sendTo(ws, { type: "clan_notice", text: "Klan güncellendi." });
        await refreshClanMembers(nameLower);
      } catch (err) {
        console.error("update_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "delete_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      if (!myClanSet(meLower).has(nameLower)) return;
      try {
        if ((await getMyRole(nameLower, meLower)) !== "owner") { clanError(ws, "Klanı sadece kurucu silebilir."); return; }
        const members = [...(clanMembersCache.get(nameLower) || [])];
        await pool.query("DELETE FROM clans WHERE name_lower=$1", [nameLower]); // uye/sohbet/davet/yasak CASCADE
        await pool.query("UPDATE users SET rep_clan=NULL WHERE rep_clan=$1", [nameLower]);
        for (const m of members) {
          cacheRemoveMember(nameLower, m);
          if (repClanByUser.get(m) === nameLower) repClanByUser.delete(m);
        }
        clanMembersCache.delete(nameLower);
        for (const m of members) {
          const mWs = onlineByUsername.get(m);
          if (mWs) { await sendMyClanInfo(mWs); if (mWs !== ws) clanError(mWs, "Üyesi olduğun bir klan silindi."); }
        }
      } catch (err) {
        console.error("delete_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "set_rep_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      try {
        if (nameLower && !myClanSet(meLower).has(nameLower)) return;
        await pool.query("UPDATE users SET rep_clan=$1 WHERE username_lower=$2", [nameLower || null, meLower]);
        if (nameLower) repClanByUser.set(meLower, nameLower); else repClanByUser.delete(meLower);
        await sendMyClanInfo(ws);
      } catch (err) {
        console.error("set_rep_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "invite_to_clan") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetName = typeof data.username === "string" ? data.username.trim() : "";
      const targetLower = targetName.toLocaleLowerCase("tr");
      if (!myClanSet(meLower).has(nameLower) || !targetLower) return;
      const nowI = Date.now();
      if (nowI - (lastInviteAt.get(meLower) || 0) < 1500) { clanError(ws, "Çok hızlı davet gönderiyorsun."); return; }
      lastInviteAt.set(meLower, nowI);
      try {
        const role = await getMyRole(nameLower, meLower);
        if (RANK[role] < RANK.senior) { clanError(ws, "Davet göndermek için Kıdemli Üye veya üstü olmalısın."); return; }
        const u = await pool.query("SELECT username FROM users WHERE username_lower=$1", [targetLower]);
        if (!u.rows.length) { clanError(ws, "Böyle bir kullanıcı yok."); return; }
        if (clanMembersCache.get(nameLower)?.has(targetLower)) { clanError(ws, "Bu kullanıcı zaten klanda."); return; }
        const bn = await pool.query("SELECT 1 FROM clan_bans WHERE clan_name_lower=$1 AND username_lower=$2", [nameLower, targetLower]);
        if (bn.rows.length) { clanError(ws, "Bu kullanıcı klandan yasaklı, önce yasağı kaldır."); return; }
        const cnt = await pool.query("SELECT COUNT(*) AS n FROM clan_invites WHERE to_lower=$1", [targetLower]);
        if (Number(cnt.rows[0].n) >= 30) { clanError(ws, "Bu kullanıcının bekleyen davet kutusu dolu."); return; }
        await pool.query(
          "INSERT INTO clan_invites (clan_name_lower, to_lower, from_username) VALUES ($1,$2,$3) ON CONFLICT DO NOTHING",
          [nameLower, targetLower, ws.username]
        );
        sendTo(ws, { type: "clan_notice", text: `${u.rows[0].username} kullanıcısına davet gönderildi.` });
        await refreshClanMembers(nameLower);
        const tWs = onlineByUsername.get(targetLower);
        if (tWs) await sendClanInvites(tWs);
      } catch (err) {
        console.error("invite_to_clan hatasi:", err);
      }
      return;
    }

    if (data.type === "cancel_clan_invite") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      const targetLower = normClan(data.username);
      if (!myClanSet(meLower).has(nameLower)) return;
      try {
        const role = await getMyRole(nameLower, meLower);
        if (RANK[role] < RANK.mod) { clanError(ws, "Daveti iptal etme yetkin yok."); return; }
        await pool.query("DELETE FROM clan_invites WHERE clan_name_lower=$1 AND to_lower=$2", [nameLower, targetLower]);
        await refreshClanMembers(nameLower);
        const tWs = onlineByUsername.get(targetLower);
        if (tWs) await sendClanInvites(tWs);
      } catch (err) {
        console.error("cancel invite hatasi:", err);
      }
      return;
    }

    if (data.type === "list_clan_invites") {
      try { await sendClanInvites(ws); } catch (err) { console.error("invites hatasi:", err); }
      return;
    }

    if (data.type === "respond_clan_invite") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      try {
        const inv = await pool.query("SELECT 1 FROM clan_invites WHERE clan_name_lower=$1 AND to_lower=$2", [nameLower, meLower]);
        if (!inv.rows.length) { await sendClanInvites(ws); return; }
        if (data.accept) {
          await addMemberToClan(ws, nameLower);
        } else {
          await pool.query("DELETE FROM clan_invites WHERE clan_name_lower=$1 AND to_lower=$2", [nameLower, meLower]);
          await refreshClanMembers(nameLower);
        }
        await sendClanInvites(ws);
      } catch (err) {
        console.error("respond_clan_invite hatasi:", err);
        clanError(ws, "İşlem yapılamadı, tekrar dene.");
      }
      return;
    }

    if (data.type === "clan_chat") {
      if (checkMuted(ws)) return;
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      if (!myClanSet(meLower).has(nameLower)) return;
      const text = typeof data.text === "string" ? data.text.trim().slice(0, 200) : "";
      if (!text) return;
      if (containsBannedWord(text)) {
        ws.send(JSON.stringify({ type: "chat_blocked", reason: "Mesaj uygunsuz içerik nedeniyle gönderilemedi." }));
        return;
      }
      const ccNow = Date.now();
      const lastC = lastClanChatAt.get(ws.clientIp) || 0;
      if (ccNow - lastC < CLAN_CHAT_COOLDOWN_MS) return;
      lastClanChatAt.set(ws.clientIp, ccNow);
      try { await postClanMessage(nameLower, ws.username, text, false); }
      catch (err) { console.error("clan_chat hatasi:", err); }
      return;
    }

    if (data.type === "clan_history") {
      const meLower = ws.username.toLocaleLowerCase("tr");
      const nameLower = normClan(data.clan);
      if (!myClanSet(meLower).has(nameLower)) return;
      const before = Number.isInteger(data.before) ? data.before : null;
      try { await sendClanHistory(ws, nameLower, before, true); }
      catch (err) { console.error("clan_history hatasi:", err); }
      return;
    }

    // --- Moderator islemleri ---
    if (data.type === "mod_delete") {
      if (!isModerator(ws)) return;
      const ch = CHANNELS.includes(data.channel) ? data.channel : "tr";
      const id = Number(data.id);
      chatHistoryByChannel.set(ch, chatHistoryByChannel.get(ch).filter((m) => m.id !== id));
      broadcast({ type: "chat_delete", id, channel: ch, by: "mod" });
      return;
    }
    if (data.type === "mod_clear_channel") {
      if (!isModerator(ws)) return;
      const ch = CHANNELS.includes(data.channel) ? data.channel : null;
      if (!ch) return;
      chatHistoryByChannel.set(ch, []);
      broadcast({ type: "chat_clear", channel: ch });
      return;
    }
    if (data.type === "mod_mute" || data.type === "mod_unmute") {
      if (!isModerator(ws)) return;
      const target = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr");
      if (!target || isFounderName(target) || (isModName(target) && !isFounder(ws))) return;
      const targetWs = onlineByUsername.get(target);
      if (data.type === "mod_mute") {
        const minutes = Math.min(Math.max(Number(data.minutes) || 10, 1), 1440);
        mutedUntil.set(target, Date.now() + minutes * 60000);
        ws.send(JSON.stringify({ type: "mod_info", text: `${data.username} ${minutes} dk susturuldu.` }));
        if (targetWs && targetWs.readyState === WebSocket.OPEN) {
          targetWs.send(JSON.stringify({ type: "chat_blocked", reason: `Moderatör tarafından ${minutes} dk susturuldun.` }));
        }
      } else {
        mutedUntil.delete(target);
        ws.send(JSON.stringify({ type: "mod_info", text: `${data.username} susturması kaldırıldı.` }));
      }
      return;
    }

    // --- Kurucu islemleri: moderator atama/alma, ban ---
    if (data.type === "founder_set_mod") {
      if (!isFounder(ws)) return;
      const t = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr").slice(0, 40);
      if (!t || isFounderName(t)) return;
      try {
        const u = await pool.query("SELECT username FROM users WHERE username_lower=$1", [t]);
        if (!u.rows.length) { sendTo(ws, { type: "mod_info", text: "Böyle bir kullanıcı yok." }); return; }
        if (data.on) { await pool.query("INSERT INTO site_mods (username_lower, added_by) VALUES ($1,$2) ON CONFLICT DO NOTHING", [t, ws.username]); dynMods.add(t); }
        else { await pool.query("DELETE FROM site_mods WHERE username_lower=$1", [t]); dynMods.delete(t); }
        const tw = onlineByUsername.get(t);
        if (tw) sendTo(tw, { type: "role", ...roleFields(tw) });
        sendTo(ws, { type: "mod_info", text: `${u.rows[0].username} ${data.on ? "moderatör yapıldı." : "moderatörlükten alındı."}` });
        sendTo(ws, { type: "mod_list", mods: [...dynMods], bans: [...userBans.entries()].map(([k, v]) => ({ u: k, until: v === Infinity ? 0 : v })) });
      } catch (err) { console.error("founder_set_mod hatasi:", err); }
      return;
    }
    if (data.type === "founder_ban" || data.type === "founder_unban") {
      if (!isFounder(ws)) return;
      const t = (typeof data.username === "string" ? data.username : "").trim().toLocaleLowerCase("tr").slice(0, 40);
      if (!t || isFounderName(t)) return;
      try {
        if (data.type === "founder_ban") {
          const u = await pool.query("SELECT username FROM users WHERE username_lower=$1", [t]);
          if (!u.rows.length) { sendTo(ws, { type: "mod_info", text: "Böyle bir kullanıcı yok." }); return; }
          const mins = Number(data.minutes) > 0 ? Math.min(Number(data.minutes), 60 * 24 * 365) : 0;
          const until = mins ? Date.now() + mins * 60000 : Infinity;
          userBans.set(t, until);
          await pool.query(
            `INSERT INTO user_bans (username_lower, username, until_ts, banned_by) VALUES ($1,$2,$3,$4)
             ON CONFLICT (username_lower) DO UPDATE SET until_ts=EXCLUDED.until_ts, banned_by=EXCLUDED.banned_by, created_at=NOW()`,
            [t, u.rows[0].username, mins ? until : null, ws.username]);
          const tw = onlineByUsername.get(t);
          if (tw) { sendTo(tw, { type: "banned", reason: banMessage(until) }); try { tw.close(1008, "banned"); } catch {} }
          sendTo(ws, { type: "mod_info", text: `${u.rows[0].username} ${mins ? mins + " dk" : "kalıcı olarak"} banlandı.` });
        } else {
          userBans.delete(t);
          await pool.query("DELETE FROM user_bans WHERE username_lower=$1", [t]);
          sendTo(ws, { type: "mod_info", text: `${data.username} banı kaldırıldı.` });
        }
        sendTo(ws, { type: "mod_list", mods: [...dynMods], bans: [...userBans.entries()].map(([k, v]) => ({ u: k, until: v === Infinity ? 0 : v })) });
      } catch (err) { console.error("founder_ban hatasi:", err); }
      return;
    }
    if (data.type === "founder_list") {
      if (!isFounder(ws)) return;
      sendTo(ws, { type: "mod_list", mods: [...dynMods], bans: [...userBans.entries()].map(([k, v]) => ({ u: k, until: v === Infinity ? 0 : v })) });
      return;
    }

    if (data.type === "chat") {
      // Sohbete artik sadece giris yapmis kullanicilar yazabiliyor -
      // isim her zaman hesabin gercek adi, baskasinin adini yazip o
      // kisi gibi gorunmek hic mumkun degil.
      if (!ws.username) {
        if (ws.readyState === WebSocket.OPEN) {
          ws.send(JSON.stringify({
            type: "chat_blocked",
            reason: "Sohbete yazabilmek için giriş yapmalısın."
          }));
        }
        return;
      }
      if (checkMuted(ws)) return;
      const name = ws.username;
      let { text, channel } = data;
      if (typeof text !== "string") return;
      text = text.trim().slice(0, 200);
      if (!text) return;
      if (!CHANNELS.includes(channel)) channel = "tr";

      // --- Kufur/argo/+18 filtresi: bu kelimeler geciyorsa mesaj hic
      // yayinlanmiyor, gonderene de bir seffaflik icin bilgi gonderiliyor ---
      if (containsBannedWord(text) || containsBannedWord(name)) {
        if (ws.readyState === WebSocket.OPEN) {
          ws.send(JSON.stringify({
            type: "chat_blocked",
            reason: "Mesajın uygunsuz içerik nedeniyle gönderilemedi."
          }));
        }
        return;
      }

      // --- Sunucu tarafi sohbet cooldown'i (spam onleme) ---
      const now = Date.now();
      const lastChat = lastChatAt.get(ws.clientIp) || 0;
      if (now - lastChat < CHAT_COOLDOWN_MS) {
        return;
      }
      lastChatAt.set(ws.clientIp, now);

      // --- Ayni mesaji ust uste yazan kullanicilarin spam'ini temizle ---
      let tracker = repeatTracker.get(ws.clientIp);
      if (!tracker || tracker.text !== text) {
        tracker = { text, count: 0, ids: [] };
        repeatTracker.set(ws.clientIp, tracker);
      }
      tracker.count++;

      const channelHistory = chatHistoryByChannel.get(channel);

      if (tracker.count >= 3) {
        // 3. tekrarda: onceki ayni mesajlari herkesin ekranindan da sil,
        // bu mesaji da hic eklemeden yoksay.
        tracker.ids.forEach(({ id, ch }) => {
          const h = chatHistoryByChannel.get(ch);
          if (h) chatHistoryByChannel.set(ch, h.filter((m) => m.id !== id));
          broadcast({ type: "chat_delete", id, channel: ch });
        });
        tracker.ids = [];
        return;
      }

      const id = nextChatId++;
      const entry = { id, name, text, ts: now, channel };
      channelHistory.push(entry);
      if (channelHistory.length > CHAT_HISTORY_LIMIT) channelHistory.shift();
      tracker.ids.push({ id, ch: channel });

      broadcast({ type: "chat", id, name, text, ts: now, channel });
      return;
    }

    if (data.type !== "place") return;

    let { x, y, color } = data;

    // --- Sunucu tarafi dogrulama ---
    if (
      !Number.isInteger(x) || !Number.isInteger(y) ||
      x < 0 || x >= GRID_SIZE || y < 0 || y >= GRID_SIZE
    ) {
      return; // sinir disi koordinat
    }
    if (typeof color !== "string" || !HEX_COLOR_REGEX.test(color)) {
      return; // gecersiz renk
    }
    color = color.toUpperCase();
    if (!PALETTE.has(color)) return; // paletde olmayan renk

    // Insan dogrulamasi: misafir icin zorunlu; herkes icin her RECHECK_PIXELS pikselde / 30 dk'da bir tekrar
    const nowV = Date.now();
    if (ws.username && !ws.verifiedUntil) { ws.verifiedUntil = nowV + RECHECK_MS; ws.sinceVerify = 0; }
    if ((!ws.username && !isHuman(ws)) || (ws.sinceVerify || 0) >= RECHECK_PIXELS || (ws.verifiedUntil && nowV > ws.verifiedUntil)) {
      ws.send(JSON.stringify({ type: "need_human", reason: "place", x, y, color }));
      return;
    }
    if (ws.username) ws.human = true;

    // --- Sunucu tarafi cooldown ---
    const now = Date.now();
    // Bekleme suresi HESAP basina (misafirde baglanti basina) tutulur. Eskiden IP basinaydi:
    // ayni internetten baglanan iki kisiden biri sessizce reddediliyordu.
    const uKey = ws.username ? ws.username.toLocaleLowerCase("tr") : null;
    const last = Math.max(ws.lastPlace || 0, uKey ? (lastPlacedByUser.get(uKey) || 0) : 0);
    if (!DEV_NO_COOLDOWN) {
      if (now - last < COOLDOWN_MS) {
        // Gercek istemci cooldown bitmeden gondermez; tekrarlayan ihlal = bot
        if (now - last < COOLDOWN_MS - 1500) addStrike(ws, "cooldown ihlali");
        sendTo(ws, { type: "place_rejected", reason: "cooldown", wait: COOLDOWN_MS - (now - last) });
        return;
      }
      // Ortak IP'de herkes sigsin diye genis, ama bot surusune karsi sinirli bir tavan
      const log = (ipPlaceLog.get(ws.clientIp) || []).filter((t) => now - t < COOLDOWN_MS);
      if (log.length >= IP_PIXEL_BURST) {
        ipPlaceLog.set(ws.clientIp, log);
        sendTo(ws, { type: "place_rejected", reason: "busy", wait: 3000 });
        return;
      }
      log.push(now); ipPlaceLog.set(ws.clientIp, log);
    }
    ws.lastPlace = now;
    if (uKey) lastPlacedByUser.set(uKey, now);

    try {
      await pool.query(
        "INSERT INTO pixels (x,y,color) VALUES ($1,$2,$3) ON CONFLICT (x,y) DO UPDATE SET color=$3",
        [x, y, color]
      );
      if (boardMap) { boardMap.set(x * 100000 + y, { x, y, color }); boardJson = null; }
    } catch (err) {
      console.error("Piksel yazilirken hata:", err);
      sendTo(ws, { type: "place_rejected", reason: "error", wait: 0 });
      return;
    }

    if (ws.username) creditClanPixel(ws.username.toLocaleLowerCase("tr"));
    countPlacement(ws);
    broadcast({ type: "update", x, y, color });
  });
});

const PORT = process.env.PORT || 3000;

// Neon ucretsiz planda veritabani bosta uyuyabilir; ilk baglanti birkac saniye surebilir.
// Hata olursa kapanmak yerine tekrar dener (Render'da cokme dongusunu onler).
let dbReady = false;
async function startUp() {
  // Port hemen acilsin: Render uyaninca /health aninda cevap versin, DB hazirlanirken istemciler tekrar denesin
  server.listen(PORT, () => { console.log(`PixelTur V2 backend ${PORT} portunda calisiyor (veritabani hazirlaniyor)`); });
  for (let attempt = 1; ; attempt++) {
    try {
      await ensureSchema();
      await loadClanCaches();
      await loadTotalPlaced();
      break;
    } catch (err) {
      console.error(`Veritabani hazirlanirken hata (deneme ${attempt}):`, err && err.message ? err.message : err);
      if (attempt >= 20) { console.error("Veritabanina ulasilamadi, kapaniyor."); process.exit(1); }
      await new Promise((r) => setTimeout(r, Math.min(3000 * attempt, 15000)));
    }
  }
  dbReady = true;
  console.log("Veritabani hazir, oyuncular kabul ediliyor");
}
startUp();
