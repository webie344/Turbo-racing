TURBO RUSH  v1.0.0  — realistic arcade street racing (installable web game)
==========================================================================
HOW TO RUN
  Host the whole folder on any static host (GitHub Pages, Vercel, Netlify...) over HTTPS,
  open index.html in Chrome and use "INSTALL APP" on the start screen (or Chrome menu > Install).
  Locally:  python3 -m http.server 8000   then open http://localhost:8000
  (three.js is loaded from the jsDelivr CDN, so the first launch needs internet; afterwards it is cached.)

FLOW   Start > Race > Driver > Car > Track > Race > Results (coins) > Garage (upgrades)

CONTROLS
  Keyboard  ←/→ or A/D steer · ↑/W gas · ↓/S brake · SPACE hold = drift (release for mini-turbo) · SHIFT nitro
            E item · C camera (chase/close/hood) · R reset · P/Esc pause
  Touch     On-screen steer arrows, NITRO, DRIFT, BRAKE, ITEM. Auto-accelerate is ON by default on phones.
            Settings > Tilt steering turns the phone into a steering wheel.
  Gamepad   Stick steer · A/RT gas · LT brake · X nitro · B/RB drift · Y item

GAMEPLAY
  * 8 racers, 2-3 laps, long highway loops 5-6 km, up to ~300 km/h with nitro.
  * Left two lanes are the fast, DANGEROUS lanes: oncoming traffic zones (head-on = crash), plus
    construction blocks, rolling barrels, oil slicks. Right lanes have slower traffic.
  * Drift to charge a mini-turbo, near-miss traffic for nitro, hit jump ramps, grab coins.
  * Item boxes (BB-Racing style): Homing Rocket, Shield, Oil Slick, Shockwave, Coin Magnet, Mega Nitro.
  * 5 drivers with perks, 2 cars (your two GLBs) + paint + 3 upgrade lines (Garage).

FILES
  index.html, style.css, app.js (single module), manifest.webmanifest, sw.js, icons/, assets/
  assets/cars/bluecar.glb & car2.glb are your models, re-baked (axes fixed, separate spinning wheels,
  car2 textures shrunk 9 MB -> 1.8 MB). assets/avatars/hero.glb, cop.glb + assets/mannequin.glb = drivers.

GRAPHICS  Settings > Graphics: AUTO / LOW / MEDIUM / HIGH. HIGH = bloom, shadows, MSAA. The game also
  lowers its resolution automatically when the frame rate drops (turn on SHOW FPS to watch it).

ADDING MORE CARS  Export a GLB (Y-up, front facing -Z, wheels as separate nodes named wheel_FL, wheel_FR,
  wheel_RL, wheel_RR with their pivot at the wheel centre) and add an entry to CARS in app.js.
