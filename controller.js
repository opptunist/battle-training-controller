// Aii Armor Lab — battle.training Armor controller (Season 3, rules s3.0.1)
//
// Squad: 3 MBT (12 points).
//   * Three MBTs cover all three objectives: one stays on the centre hill
//     (weight 3-4, opens at tick 500) and one each takes the two flank points.
//     When a hull is lost the remaining two keep the centre and the heavier
//     flank; a lone survivor contests the enemy-held centre instead of
//     defending a point we no longer own.
//   * Assignment is a tiny exhaustive search (3 units x 3 objectives = 27
//     combinations) maximising covered objective weight minus travel distance,
//     with a sticky bonus for the previous order so units do not ping-pong.
//   * Navigation: a Dijkstra distance field is built from each objective in
//     hello(). Units follow it ~8 tiles ahead (an MBT's turning radius at full
//     speed is over 3 tiles), which is cheap per tick and never drives into
//     water, rock, ruins or buildings: passability always comes from
//     rules.terrainSpeed[class] > 0.
//   * Gunnery: lead the target by range / shellSpeed, let the turret finish
//     slewing, stop the hull (moveDispersion is zero when halted and steady),
//     then fire. No shots through a friendly hull, terrain, smoke or forest.
//   * Enemy smoke: MBTs wait at the cloud's edge facing it (a scout, if one
//     is drafted, walks in to contest), and an idle hull turns to face the
//     likely threat so return fire hits
//     the front plate. Incoming artillery is sidestepped when it is close.
//   * Ammunition: MBTs carry 18 rounds and drive back to spawn when dry.

const FP = 65536;
const FULL = 4096;
const MASK = 4095;
const TWO_PI = Math.PI * 2;
const INF = 1e9;

const DX = [1, -1, 1, -1, 1, -1, 0, 0];
const DY = [1, 1, -1, -1, 0, 0, 1, -1];
const LEN = [1.4142, 1.4142, 1.4142, 1.4142, 1, 1, 1, 1];

let R, M, SIDE, W, H, SPAWN, ESPAWN;
let OBJ = [];        // {x, y, radius, weight}
let PERP = [];       // unit perpendicular per objective (for holding slots)
let PASS = null;     // Uint8Array: 1 when rules.terrainSpeed[terrain] > 0
let WT = null;       // Float32Array: cost multiplier of a tile (1 / speedFrac)
let FIELDS = [];     // Float32Array per objective: cost-to-goal
let CENTRE = -1;
let FLANKS = [];
let UST = {};        // per-unit memory: stuck counter, backoff, last target
let CMEM = new Map(); // contact memory: id -> last seen

// ---------------------------------------------------------------- maths
function angDiff(a, b) {
  let d = (b - a) & MASK;
  if (d > FULL / 2) d -= FULL;
  return d;
}
function angleTo(ax, ay, bx, by) {
  return Math.round(Math.atan2(by - ay, bx - ax) / TWO_PI * FULL) & MASK;
}
function dist(ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay;
  return Math.sqrt(dx * dx + dy * dy);
}
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function heightAt(x, y) {
  const tx = clamp(x >> 16, 0, W - 1), ty = clamp(y >> 16, 0, H - 1);
  return M.heights[ty * W + tx];
}
function passAt(x, y) {
  const tx = x >> 16, ty = y >> 16;
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
  return PASS[ty * W + tx] === 1;
}
function fieldAt(u, fi) {
  const tx = u.x >> 16, ty = u.y >> 16;
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return 999;
  const v = FIELDS[fi][ty * W + tx];
  return v > 1e8 ? 999 : v;
}
function inRadius(u, ob) {
  return dist(u.x, u.y, ob.x, ob.y) <= ob.radius;
}

// ---------------------------------------------------------------- map fields
// Dijkstra from an objective tile over every passable tile, 8-connected with
// the corner rule (a diagonal move needs both orthogonal neighbours open).
function buildField(ox, oy) {
  const dista = new Float32Array(W * H).fill(INF);
  let gx = Math.floor(ox / FP), gy = Math.floor(oy / FP);
  if (gx < 0 || gy < 0 || gx >= W || gy >= H) return dista;
  let gi = gy * W + gx;
  if (!PASS[gi]) {
    let best = -1, bd = 99;
    for (let r = 1; r <= 8 && best < 0; r++) {
      for (let dy = -r; dy <= r; dy++)
        for (let dx = -r; dx <= r; dx++) {
          if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
          const x = gx + dx, y = gy + dy;
          if (x < 0 || y < 0 || x >= W || y >= H) continue;
          const j = y * W + x;
          if (PASS[j] && r < bd) { bd = r; best = j; }
        }
    }
    if (best < 0) return dista;
    gi = best;
  }
  const hv = [0], hi = [gi];
  dista[gi] = 0;
  const push = (idx, val) => {
    let k = hv.length;
    hv.push(val); hi.push(idx);
    while (k > 0) {
      const p = (k - 1) >> 1;
      if (hv[p] <= hv[k]) break;
      const tv = hv[p], ti = hi[p];
      hv[p] = hv[k]; hi[p] = hi[k];
      hv[k] = tv; hi[k] = ti;
      k = p;
    }
  };
  const pop = () => {
    const topI = hi[0], topV = hv[0];
    const lastI = hi.pop(), lastV = hv.pop();
    if (hv.length) {
      hi[0] = lastI; hv[0] = lastV;
      let k = 0;
      for (;;) {
        const l = k * 2 + 1, r = l + 1;
        let s = k;
        if (l < hv.length && hv[l] < hv[s]) s = l;
        if (r < hv.length && hv[r] < hv[s]) s = r;
        if (s === k) break;
        const tv = hv[s], ti = hi[s];
        hv[s] = hv[k]; hi[s] = hi[k];
        hv[k] = tv; hi[k] = ti;
        k = s;
      }
    }
    return [topI, topV];
  };
  while (hi.length) {
    const top = pop();
    const i = top[0];
    if (top[1] > dista[i]) continue;
    const x = i % W, y = (i - x) / W;
    const dcur = dista[i];
    for (let k = 0; k < 8; k++) {
      const dx = DX[k], dy = DY[k];
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const j = ny * W + nx;
      if (!PASS[j]) continue;
      if (dx && dy && (!PASS[y * W + nx] || !PASS[ny * W + x])) continue;
      const cand = Math.fround(dcur + WT[i] * LEN[k]); // float32 on both sides: keeps the heap consistent
      if (cand < dista[j]) { dista[j] = cand; push(j, cand); }
    }
  }
  return dista;
}

// Next waypoint: the centre of a tile a few steps down the field, as far as
// a straight line from the hull stays passable. Looking ~8 tiles ahead matters
// for the MBT: at full speed its turning radius is over 3 tiles, so aiming at
// the very next tile centre makes it orbit that tile forever.
function linePass(ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay;
  const d = Math.sqrt(dx * dx + dy * dy);
  if (d < 1) return true;
  const steps = Math.max(1, Math.ceil(d / (FP * 0.5)));
  const nx = -dy / d * 0.5 * FP, ny = dx / d * 0.5 * FP; // half-tile clearance each side
  for (let i = 1; i <= steps; i++) {
    const f = i / steps;
    const px = Math.round(ax + dx * f), py = Math.round(ay + dy * f);
    if (!passAt(px, py)) return false;
    if (!passAt(Math.round(px + nx), Math.round(py + ny))) return false;
    if (!passAt(Math.round(px - nx), Math.round(py - ny))) return false;
  }
  return true;
}

function fieldNext(u, fi) {
  const cx0 = u.x >> 16, cy0 = u.y >> 16;
  if (cx0 < 0 || cy0 < 0 || cx0 >= W || cy0 >= H) return null;
  const i0 = cy0 * W + cx0;
  const f = FIELDS[fi];
  if (f[i0] >= 1e8 || f[i0] <= 3.5) return null; // at/near the goal: drive straight
  let cx = cx0, cy = cy0, wx = cx0, wy = cy0;
  for (let step = 0; step < 9; step++) {
    let bx = -1, by = -1, bv = INF;
    for (let k = 0; k < 8; k++) {
      const dx = DX[k], dy = DY[k];
      const nx = cx + dx, ny = cy + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const j = ny * W + nx;
      if (!PASS[j]) continue;
      if (dx && dy && (!PASS[cy * W + nx] || !PASS[ny * W + cx])) continue;
      const v = f[j] + WT[j] * LEN[k];
      if (v < bv) { bv = v; bx = nx; by = ny; }
    }
    if (bx < 0) break;
    const tx = (bx << 16) + 32768, ty = (by << 16) + 32768;
    if (!linePass(u.x, u.y, tx, ty)) break;
    cx = bx; cy = by; wx = bx; wy = by;
    if (f[cy * W + cx] <= 2) break;
  }
  if (wx === cx0 && wy === cy0) return null;
  return [(wx << 16) + 32768, (wy << 16) + 32768];
}

// ---------------------------------------------------------------- driving
function clearAhead(u, ang) {
  const rad = ang / FULL * TWO_PI;
  const cs = Math.cos(rad), sn = Math.sin(rad);
  for (let k = 0; k < 2; k++) {
    const r = k === 0 ? 1.0 : 1.9;
    if (!passAt(u.x + Math.round(cs * r * FP), u.y + Math.round(sn * r * FP))) return false;
  }
  return true;
}

function driveTo(u, spec, gx, gy, stopDist, noFan) {
  const dx = gx - u.x, dy = gy - u.y;
  const d = Math.sqrt(dx * dx + dy * dy);
  if (d <= stopDist) return { steer: 0, throttle: 0, arrived: true };
  let want = angleTo(u.x, u.y, gx, gy);
  if (!noFan && !spec.air && !clearAhead(u, want)) {
    for (let k = 1; k <= 4; k++) {
      const off = k * 256;
      if (clearAhead(u, (want + off) & MASK)) { want = (want + off) & MASK; break; }
      if (clearAhead(u, (want - off) & MASK)) { want = (want - off) & MASK; break; }
    }
  }
  const diff = angDiff(u.heading, want);
  const ad = Math.abs(diff);
  const steer = clamp(Math.round(diff * FP / Math.max(1, spec.turnRate)), -FP, FP);
  let throttle = ad > 1024 ? Math.round(FP * 0.25) : ad > 512 ? Math.round(FP * 0.6) : FP;
  // ease off on the final approach so a fast hull (MBT turning radius ~3
  // tiles) converges on the point instead of orbiting it
  if (d < 6 * FP) throttle = Math.min(throttle, Math.round(FP * Math.max(0.14, d / (6 * FP))));
  if (ad > 512 && d < 3 * FP) throttle = Math.min(throttle, Math.round(FP * 0.2));
  return { steer, throttle, arrived: false };
}

// ---------------------------------------------------------------- shot checks
// Rough tile-exact LOS: ruins block, terrain/building height above the line
// blocks, smoke blocks, and dense forest (>= 6 tiles) stops a shell.
function shotClear(u, spec, tx, ty, o) {
  const sx = u.x, sy = u.y;
  const d = dist(sx, sy, tx, ty);
  if (d < FP) return true;
  const h0 = heightAt(sx, sy) + spec.eyeHeight;
  const h1 = heightAt(tx, ty) + 3;
  const steps = Math.ceil(d / (FP * 0.5));
  let lastTile = -1, forest = 0;
  for (let i = 1; i < steps; i++) {
    const f = i / steps;
    const px = sx + (tx - sx) * f, py = sy + (ty - sy) * f;
    const ix = px >> 16, iy = py >> 16;
    if (ix < 0 || iy < 0 || ix >= W || iy >= H) return false;
    const idx = iy * W + ix;
    const terr = M.terrain[idx];
    if (terr === 6) return false;
    const z = h0 + (h1 - h0) * f;
    if (M.heights[idx] > z) return false;
    if (terr === 1 && idx !== lastTile) { forest++; lastTile = idx; }
  }
  if (forest >= 6) return false;
  for (const sm of o.smokes || []) {
    if (segDist(sm.x, sm.y, sx, sy, tx, ty) < sm.radius) return false;
  }
  return true;
}

function segDist(px, py, ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay;
  const l2 = dx * dx + dy * dy;
  if (l2 === 0) return dist(px, py, ax, ay);
  let t = ((px - ax) * dx + (py - ay) * dy) / l2;
  t = clamp(t, 0, 1);
  return dist(px, py, ax + dx * t, ay + dy * t);
}

// Direct shells hit friendly ground hulls in the line of fire (friendlyFire).
// Only a friend whose hull actually lies on the shell's path blocks the shot;
// a squadmate a tile off the line (or behind us) does not.
function friendlyBlocked(u, ax, ay, o) {
  const dx = ax - u.x, dy = ay - u.y;
  const len = Math.sqrt(dx * dx + dy * dy);
  if (len < FP) return false;
  const ux = dx / len, uy = dy / len;
  for (const f of o.units) {
    if (!f.alive || f.id === u.id) continue;
    const fs = R.units[f.kind];
    if (fs.air) continue;
    const rx = f.x - u.x, ry = f.y - u.y;
    const along = rx * ux + ry * uy;
    if (along <= 0.5 * FP || along >= len - 0.4 * FP) continue;
    const perp = Math.abs(rx * uy - ry * ux);
    if (perp < fs.radius + 0.35 * FP) return true;
    if (dist(f.x, f.y, ax, ay) < 1.4 * FP) return true; // splash on a friend at the target
  }
  return false;
}

// ---------------------------------------------------------------- target choice
function armorFace(shooter, c, cs) {
  if (!cs.armor) return 0;
  const brg = angleTo(c.x, c.y, shooter.x, shooter.y);
  const off = Math.abs(angDiff(c.heading, brg));
  if (off <= 683) return cs.armor[0] || 0;
  if (off <= 1366) return cs.armor[1] || 0;
  return cs.armor[2] || 0;
}

function pickTarget(u, spec, o) {
  let best = null, bs = INF;
  const gun = spec.gun;
  for (const c of o.contacts || []) {
    const d = dist(u.x, u.y, c.x, c.y);
    if (gun.mode === "direct" || gun.mode === "none") {
      if (d > gun.maxRange * 1.0) continue;
    } else if (gun.mode === "indirect") {
      if (d > gun.maxRange || d < gun.minRange) continue;
    }
    const cs = R.units[c.kind];
    const hp = Math.max(1, (c.hpFrac / FP) * cs.hp);
    const est = Math.max(1, gun.damage - armorFace(u, c, cs));
    const shots = Math.ceil(hp / est);
    let s = shots * 9 + (d / FP) * 1.15;
    s -= (1 - c.hpFrac / FP) * 16;               // finish wounded units
    if (c.kind === "artillery" || c.kind === "missile") s -= 12;
    if (c.kind === "mbt" || c.kind === "apc") s -= 5;
    if (c.kind === "scout" || c.kind === "drone") s -= 2;
    // a target we have no line to is worth much less than one we can hit
    if (gun.mode === "direct" && !shotClear(u, spec, c.x, c.y, o)) s += 30;
    if (s < bs) { bs = s; best = c; }
  }
  return best;
}

function leadPoint(u, spec, c) {
  const ss = Math.max(1, spec.gun.shellSpeed);
  const th = c.heading / FULL * TWO_PI;
  const vx = c.speed * Math.cos(th), vy = c.speed * Math.sin(th);
  let lx = c.x, ly = c.y;
  for (let i = 0; i < 2; i++) {
    const t = dist(u.x, u.y, lx, ly) / ss;
    lx = c.x + vx * t; ly = c.y + vy * t;
  }
  return [Math.round(lx), Math.round(ly)];
}

// ---------------------------------------------------------------- assignment
// Small exhaustive search over every assignment of living units to
// objectives (at most 5 units and 3 objectives = 243 combinations). An
// objective covered by at least one unit is worth its weight (denying an
// enemy-held point counts the same as taking an empty one); an uncovered
// objective is worth nothing, so a lone hull contests an enemy-held centre
// rather than holding a flank we do not own. Travel distance, a stickiness
// bonus for the previous assignment and a small role preference (scouts on
// flanks, MBTs/APCs on the centre) keep orders stable.
function assign(o) {
  const goals = new Map();
  const alive = o.units.filter(u => u.alive);
  const objs = o.objectives || [];
  const m = objs.length;
  if (!alive.length || !m) return goals;
  const opens = (R.objectives && R.objectives.centreOpensAt) ?? 0;
  const worth = [];
  for (let j = 0; j < m; j++) {
    let w = objs[j].weight;
    if (j === CENTRE && o.tick < opens - 350) w *= 0.2; // centre not scoring yet
    worth[j] = w * 20;
  }
  const n = alive.length;
  const dT = [], prev = [];
  for (let k = 0; k < n; k++) {
    const u = alive[k];
    const row = [];
    for (let j = 0; j < m; j++) row.push(fieldAt(u, j));
    dT.push(row);
    prev.push(UST[u.id] ? UST[u.id].goal : -1);
  }
  // remembered enemies near each objective (fresh contacts, 250 ticks)
  const enemyNear = new Array(m).fill(0);
  for (const c of CMEM.values()) {
    if (o.tick - c.tick > 250) continue;
    for (let j = 0; j < m; j++) {
      if (dist(c.x, c.y, objs[j].x, objs[j].y) < objs[j].radius + 2 * FP) enemyNear[j]++;
    }
  }
  let bestScore = -INF, best = null;
  const pick = new Array(n);
  const covered = new Array(m).fill(false);
  const rec = (k, score) => {
    if (k === n) {
      if (score > bestScore) { bestScore = score; best = pick.slice(); }
      return;
    }
    const u = alive[k];
    for (let j = 0; j < m; j++) {
      let add = -dT[k][j] * 0.2;
      if (prev[k] === j) add += enemyNear[j] > 0 ? 20 : 5;
      if (u.kind === "scout" && j !== CENTRE) add += 1.5;
      if (u.kind !== "scout" && j === CENTRE) add += 1.5;
      const first = !covered[j];
      if (first) { covered[j] = true; add += worth[j]; }
      pick[k] = j;
      rec(k + 1, score + add);
      if (first) covered[j] = false;
    }
  };
  rec(0, 0);
  for (let k = 0; k < n; k++) {
    goals.set(alive[k].id, best[k]);
    let st = UST[alive[k].id];
    if (!st) st = UST[alive[k].id] = { stuck: 0, backUntil: 0, backSteer: FP };
    st.goal = best[k];
  }

  // combat reinforcement: when enemies outnumber our hulls at an objective
  // (recent contact memory, so a flicker of line of sight does not flap the
  // order), pull the cheapest donor (a hull whose point we would not miss)
  for (let j = 0; j < m; j++) {
    const ob = objs[j];
    let eN = enemyNear[j], oN = 0;
    if (!eN) continue;
    for (const u of alive) if (goals.get(u.id) === j && dist(u.x, u.y, ob.x, ob.y) < ob.radius + 3 * FP) oN++;
    if (eN <= oN) continue;
    const counts = {};
    for (const v of goals.values()) counts[v] = (counts[v] || 0) + 1;
    let bestId = -1, bestS = -INF;
    for (const u of alive) {
      const cj = goals.get(u.id);
      if (cj === j) continue;
      const cob = objs[cj];
      const leavingHeld = cob.owner === SIDE && cob.state === "held" && counts[cj] <= 1;
      const cost = leavingHeld ? worth[cj] : 0;
      const gain = worth[j] - cost;
      if (gain <= 0) continue;
      const s = gain - fieldAt(u, j) * 0.5;
      if (s > bestS) { bestS = s; bestId = u.id; }
    }
    if (bestId >= 0) {
      goals.set(bestId, j);
      const st = UST[bestId];
      if (st) st.goal = j;
    }
  }
  return goals;
}

// ---------------------------------------------------------------- hello/tick
function setup(h) {
  R = h.rules; M = h.map; SIDE = h.side; W = M.width; H = M.height;
  SPAWN = [(M.spawns[SIDE][0] << 16) + 32768, (M.spawns[SIDE][1] << 16) + 32768];
  const es = M.spawns[1 - SIDE];
  ESPAWN = [(es[0] << 16) + 32768, (es[1] << 16) + 32768];

  PASS = new Uint8Array(W * H);
  WT = new Float32Array(W * H);
  for (let i = 0; i < W * H; i++) {
    const sp = R.terrainSpeed[M.terrain[i]] ?? 0;
    if (sp > 0) { PASS[i] = 1; WT[i] = FP / sp; } else { PASS[i] = 0; WT[i] = 1e6; }
  }

  OBJ = (h.objectives || []).map(ob => ({ x: ob.x, y: ob.y, radius: ob.radius, weight: ob.weight }));
  // the centre is the objective with the biggest weight near the middle of the map
  const mx = (W << 15), my = (H << 15);
  CENTRE = -1;
  let bc = INF;
  for (let j = 0; j < OBJ.length; j++) {
    if (OBJ[j].weight >= 3) {
      const d = dist(OBJ[j].x, OBJ[j].y, mx, my);
      if (d < bc) { bc = d; CENTRE = j; }
    }
  }
  if (CENTRE < 0 && OBJ.length) {
    bc = INF;
    for (let j = 0; j < OBJ.length; j++) {
      const d = dist(OBJ[j].x, OBJ[j].y, mx, my);
      if (d < bc) { bc = d; CENTRE = j; }
    }
  }
  FLANKS = [];
  for (let j = 0; j < OBJ.length; j++) if (j !== CENTRE) FLANKS.push(j);

  PERP = OBJ.map(ob => {
    const dx = ob.x - SPAWN[0], dy = ob.y - SPAWN[1];
    const l = Math.sqrt(dx * dx + dy * dy) || 1;
    return [-dy / l, dx / l];
  });

  FIELDS = OBJ.map(ob => buildField(ob.x, ob.y));
  UST = {};
  CMEM = new Map();
}

function slotPoint(j, ix, n) {
  const ob = OBJ[j];
  const offs = n <= 1 ? [0] : n === 2 ? [1.9, -1.9] : n === 3 ? [0, 2.6, -2.6] : [0, 2.2, -2.2, 4.2, -4.2];
  const off = offs[Math.min(ix, offs.length - 1)] || 0;
  const p = PERP[j] || [0, 0];
  const gx = Math.round(ob.x + p[0] * off * FP);
  const gy = Math.round(ob.y + p[1] * off * FP);
  if (off !== 0 && !passAt(gx, gy)) return [ob.x, ob.y];
  return [gx, gy];
}

function unitTick(u, o, goals, slotInfo) {
  const spec = R.units[u.kind];
  const gun = spec.gun;
  const order = { id: u.id };
  let st = UST[u.id];
  if (!st) st = UST[u.id] = { stuck: 0, backUntil: 0, backSteer: FP };

  const dry = u.ammo !== -1 && u.ammo <= 0;            // main gun out of rounds
  const target = dry ? null : pickTarget(u, spec, o);
  const dT = target ? dist(u.x, u.y, target.x, target.y) : INF;
  const targetClear = target && gun.mode === "direct" ? shotClear(u, spec, target.x, target.y, o) : false;
  const aim = (target && gun.mode === "direct") ? leadPoint(u, spec, target) : null;
  const gi = goals.has(u.id) ? goals.get(u.id) : (CENTRE >= 0 ? CENTRE : 0);
  const [gx, gy] = slotInfo[u.id] || slotPoint(gi, 0, 1);

  let move = null;
  let hold = false;

  // --- enemy smoke: MBTs/APCs do not drive into a blind cloud that covers
  //     their objective. A scout still walks in to contest; a heavy waits at
  //     the smoke's edge, facing it, so it can shoot whoever comes out.
  let smokeEdge = null;
  if (u.kind !== "scout") {
    const ob = (o.objectives || [])[gi];
    for (const sm of o.smokes || []) {
      if (sm.side === SIDE) continue;
      const inCloud = dist(u.x, u.y, sm.x, sm.y) < sm.radius + spec.radius;
      const coversGoal = ob && dist(ob.x, ob.y, sm.x, sm.y) < sm.radius + ob.radius * 0.7;
      if (inCloud || (coversGoal && dist(u.x, u.y, sm.x, sm.y) < sm.radius + 9 * FP)) {
        const rad = angleTo(sm.x, sm.y, SPAWN[0], SPAWN[1]) / FULL * TWO_PI;
        const ex = clamp(Math.round(sm.x + Math.cos(rad) * (sm.radius + 2.5 * FP)), FP, (W << 16) - FP);
        const ey = clamp(Math.round(sm.y + Math.sin(rad) * (sm.radius + 2.5 * FP)), FP, (H << 16) - FP);
        smokeEdge = [ex, ey];
        break;
      }
    }
  }

  // --- dodge incoming artillery
  let dodge = null;
  for (const inc of o.incoming || []) {
    if (inc.ticks <= 28 && dist(u.x, u.y, inc.x, inc.y) < (3.7 + spec.radius / FP) * FP) { dodge = inc; break; }
  }
  if (dodge && o.canMove) {
    const ang = angleTo(dodge.x, dodge.y, u.x, u.y);
    const rad = ang / FULL * TWO_PI;
    const ax = clamp(Math.round(u.x + Math.cos(rad) * 7 * FP), FP, (W << 16) - FP);
    const ay = clamp(Math.round(u.y + Math.sin(rad) * 7 * FP), FP, (H << 16) - FP);
    move = driveTo(u, spec, ax, ay, 0.1 * FP);
  } else if (gun.mode === "direct" && target && dT <= gun.maxRange * 0.94 && targetClear) {
    // stop the hull and shoot (move dispersion is zero when halted and steady).
    // While the gun reloads, turn the hull to face the target so return fire
    // hits the 20 front plate rather than the 10 side / 4 rear.
    hold = true;
    let hSteer = 0;
    if (u.reload > 12) {
      const hullErr = angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y));
      if (Math.abs(hullErr) > 300) hSteer = clamp(Math.round(hullErr * FP / Math.max(1, spec.turnRate)), -FP, FP);
    }
    move = { steer: hSteer, throttle: 0 };
    // a squadmate in the line of fire: sidestep ~3 tiles rather than sit blind
    if (aim && friendlyBlocked(u, aim[0], aim[1], o)) {
      const rad = angleTo(u.x, u.y, aim[0], aim[1]) / FULL * TWO_PI;
      const px = -Math.sin(rad), py = Math.cos(rad);
      let sx = 0, sy = 0;
      for (const sgn of [1, -1]) {
        const tx = clamp(Math.round(u.x + sgn * px * 3.2 * FP), FP, (W << 16) - FP);
        const ty = clamp(Math.round(u.y + sgn * py * 3.2 * FP), FP, (H << 16) - FP);
        if (passAt(tx, ty) &&
            passAt(Math.round(u.x + sgn * px * 1.6 * FP), Math.round(u.y + sgn * py * 1.6 * FP))) { sx = tx; sy = ty; break; }
      }
      if (sx || sy) { hold = false; move = driveTo(u, spec, sx, sy, 0.5 * FP); }
    }
  } else if (smokeEdge && o.canMove) {
    move = driveTo(u, spec, smokeEdge[0], smokeEdge[1], 0.8 * FP);
    if (dist(u.x, u.y, smokeEdge[0], smokeEdge[1]) < 1.0 * FP) { hold = true; move = { steer: 0, throttle: 0 }; }
  } else if (o.canMove) {
    // resupply run when out of main-gun ammo (dry: always; one round: only idle)
    if (u.ammo !== -1 && (u.ammo <= 0 || (u.ammo <= 1 && !target)) && u.kind !== "scout") {
      if (dist(u.x, u.y, SPAWN[0], SPAWN[1]) > 2.2 * FP) {
        move = driveTo(u, spec, SPAWN[0], SPAWN[1], 1.5 * FP);
      } else {
        hold = true;
        move = { steer: 0, throttle: 0 };
      }
    } else {
      const wp = fieldNext(u, gi);
      if (wp) move = driveTo(u, spec, wp[0], wp[1], 0.05 * FP, true);
      else move = driveTo(u, spec, gx, gy, 0.8 * FP);
    }
  }
  if (!move) { move = { steer: 0, throttle: 0 }; hold = true; }

  // --- stuck / blocked: back out, turn, retry
  if (o.canMove) {
    if (u.blocked && !hold && dist(u.x, u.y, gx, gy) > 1.2 * FP) st.stuck++;
    else if (!u.blocked) st.stuck = Math.max(0, st.stuck - 1);
    if (st.stuck >= 3 && o.tick >= st.backUntil) {
      st.backUntil = o.tick + 12;
      st.backSteer = ((u.id + (o.tick >> 4)) & 1) ? FP : -FP;
      st.stuck = 0;
    }
    if (o.tick < st.backUntil) {
      hold = false;
      move = { steer: st.backSteer, throttle: -Math.round(FP * 0.6) };
    }
  }

  // no target and standing still: turn the hull to face the likely threat,
  // so return fire hits the front plate (20) instead of the rear (4)
  if (o.canMove && !target && Math.abs(move.throttle) < 1 && Math.abs(u.speed) < 60) {
    let fx = ESPAWN[0], fy = ESPAWN[1], newest = -1;
    for (const m of CMEM) if (m.tick > newest) { newest = m.tick; fx = m.x; fy = m.y; }
    if (o.tick - newest > 400) { fx = ESPAWN[0]; fy = ESPAWN[1]; }
    const want = angleTo(u.x, u.y, fx, fy);
    const diff = angDiff(u.heading, want);
    if (Math.abs(diff) > 128) {
      hold = true;
      move = { steer: clamp(Math.round(diff * FP / Math.max(1, spec.turnRate)), -FP, FP), throttle: 0 };
    }
  }

  if (o.canMove) { order.steer = move.steer | 0; order.throttle = move.throttle | 0; }

  // --- guns
  let fired = false;
  if (target) {
    if (gun.mode === "lock") { /* not drafted */ }
    if (gun.lockTicks) {
      if (dT >= gun.minRange && dT <= gun.maxRange) {
        order.target = target.id;
        order.aimAt = [target.x, target.y];
        if (u.lockTicks >= gun.lockTicks && u.reload === 0 && (u.ammo === -1 || u.ammo > 0)) order.fire = true;
      }
    } else if (gun.mode === "direct" && aim) {
      const dLead = dist(u.x, u.y, aim[0], aim[1]);
      if (dLead >= gun.minRange && dLead <= gun.maxRange * 0.995) {
        const aimAng = angleTo(u.x, u.y, aim[0], aim[1]);
        const err = Math.abs(angDiff(u.turret, aimAng));
        const aligned = err <= spec.turretRate + gun.aimTolerance * 0.30;
        const speedOk = u.kind === "scout" ? Math.abs(u.speed) < spec.maxSpeed * 0.45 : Math.abs(u.speed) < 1400;
        const steady = speedOk && (move.steer | 0) === 0 && !(dodge);
        let mayFire = true;
        if (u.kind === "scout") {
          const cs = R.units[target.kind];
          if (gun.damage - armorFace(u, target, cs) < 4 && target.hpFrac > 0.25 * FP) mayFire = false;
        }
        order.aimAt = [aim[0] | 0, aim[1] | 0];
        if (mayFire && u.reload === 0 && (u.ammo === -1 || u.ammo > 0) && aligned && steady &&
            targetClear && !friendlyBlocked(u, aim[0], aim[1], o)) {
          order.fire = [aim[0] | 0, aim[1] | 0];
          fired = true;
        }
      }
    } else if (gun.mode === "indirect") {
      if (u.reload === 0 && (u.ammo === -1 || u.ammo > 0)) {
        const dTiles = dT / FP;
        const flight = 40 + dTiles; // 2 s + 0.05 s/tile at 20 Hz
        const th = target.heading / FULL * TWO_PI;
        let lx = target.x + Math.round(target.speed * Math.cos(th) * flight);
        let ly = target.y + Math.round(target.speed * Math.sin(th) * flight);
        const dLead = dist(u.x, u.y, lx, ly);
        if (dLead >= gun.minRange * 1.05 && dLead <= gun.maxRange * 0.95 && dT > gun.minRange) {
          let friendNear = false;
          for (const f of o.units) if (f.alive && f.id !== u.id && dist(f.x, f.y, lx, ly) < (gun.splash / FP + 1.2) * FP) { friendNear = true; break; }
          if (!friendNear) order.fire = [Math.round(lx), Math.round(ly)];
        }
      }
    }
  } else if (gun.mode === "direct" || gun.mode === "indirect") {
    // idle turret: point towards the enemy side / last seen contact
    let mx = ESPAWN[0], my = ESPAWN[1], age = 9999;
    for (const m of CMEM) {
      if (o.tick - m.tick < age) { age = o.tick - m.tick; mx = m.x; my = m.y; }
    }
    if (u.kind === "mbt" || u.kind === "apc") order.aimAt = [Math.round(mx), Math.round(my)];
  }
  return order;
}

function tick(o) {
  if (!R) return { units: [] };
  for (const c of o.contacts || []) {
    CMEM.set(c.id, { x: c.x, y: c.y, kind: c.kind, tick: o.tick });
  }
  for (const [id, m] of CMEM) if (o.tick - m.tick > 300) CMEM.delete(id);

  const goals = assign(o);
  // holding slots: group units per objective so two MBTs do not fight for the centre tile
  const groups = {};
  for (const u of o.units) {
    if (!u.alive) continue;
    const j = goals.has(u.id) ? goals.get(u.id) : (CENTRE >= 0 ? CENTRE : 0);
    (groups[j] = groups[j] || []).push(u.id);
  }
  const slotInfo = {};
  for (const j in groups) {
    const ids = groups[j].sort((a, b) => a - b);
    for (let k = 0; k < ids.length; k++) {
      const p = slotPoint(+j, k, ids.length);
      slotInfo[ids[k]] = p;
    }
  }

  const units = [];
  for (const u of o.units) {
    if (!u.alive) continue;
    units.push(unitTick(u, o, goals, slotInfo));
  }
  return { units };
}

globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const pick = ["mbt", "mbt", "mbt"];
    const cost = pick.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
    return cost <= d.budget && pick.length >= d.min && pick.length <= d.max && pick.every(k => d.roster.includes(k)) ? pick : undefined;
  },
  hello(h) {
    setup(h);
  },
  tick,
};