const VER = 'turborush-v1.0.1';
const CORE = ['./', 'index.html', 'style.css?v=1.0.1', 'app.js?v=1.0.1', 'manifest.webmanifest', 'icons/icon-192.png', 'icons/icon-512.png'];
self.addEventListener('install', (e) => { e.waitUntil(caches.open(VER).then((c) => c.addAll(CORE).catch(() => {})).then(() => self.skipWaiting())); });
self.addEventListener('activate', (e) => { e.waitUntil(caches.keys().then((ks) => Promise.all(ks.filter((k) => k !== VER).map((k) => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', (e) => {
  const r = e.request; if (r.method !== 'GET') return; const u = new URL(r.url);
  const net1st = /\.(js|css|html|webmanifest)$/.test(u.pathname) || u.pathname.endsWith('/');
  if (u.origin === location.origin && net1st) { e.respondWith(fetch(r).then((res) => { const cp = res.clone(); caches.open(VER).then((c) => c.put(r, cp)); return res; }).catch(() => caches.match(r, { ignoreSearch: false }).then((m) => m || caches.match('index.html')))); return; }
  e.respondWith(caches.match(r).then((m) => m || fetch(r).then((res) => { if (res.ok && (u.origin === location.origin || /jsdelivr|gstatic|googleapis/.test(u.host))) { const cp = res.clone(); caches.open(VER).then((c) => c.put(r, cp)); } return res; })));
});
