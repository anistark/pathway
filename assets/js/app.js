/* Pathway: a walk through a lattice of tetrahedra, with every step saved as a tree. */
(() => {
const $ = (id) => document.getElementById(id);
const cv = $('space'), hintEl = $('hint');
const fail = () => { hintEl.hidden = false; hintEl.textContent = 'This page needs WebGL, and this browser has it turned off.'; };
if (typeof THREE === 'undefined') { fail(); return; }

let renderer;
try { renderer = new THREE.WebGLRenderer({ canvas: cv, antialias: true }); }
catch (err) { fail(); return; }

const css = getComputedStyle(document.documentElement);
const tok = (n) => new THREE.Color(css.getPropertyValue(n).trim());
const GROUND = tok('--ground'), LINE = tok('--line'), DOT = tok('--dot');
const reduce = matchMedia('(prefers-reduced-motion: reduce)');
const MAX_SEG = 4000;    // path segments drawn at once
const STARS = 10;        // stars per segment of the stream
const MAX_SAVE = 20000;  // steps that fit in one saved document
const LS = 'pathway-tree';

/* ---------- the lattice ----------
   Regular tetrahedra cannot fill space, so the cells are the nearest thing that can:
   identical, slightly squashed tetrahedra (two edges of length 2, four of length sqrt 3)
   whose corners sit on a body-centred cubic grid. Each cell is the mirror image of its
   neighbour in the face they share, so a cell is just four integer points and the
   neighbour through a face is found by reflecting the opposite corner. */
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const mix3 = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const mirror = (p, a, b, c) => {
  const n = cross(sub(b, a), sub(c, a));
  const t = 2 * dot3(sub(p, a), n) / dot3(n, n);
  return [Math.round(p[0] - t * n[0]), Math.round(p[1] - t * n[1]), Math.round(p[2] - t * n[2])];
};
// the cell on the other side of the face opposite corner k
const across = (cell, k) => {
  const f = cell.filter((_, i) => i !== k);
  const next = cell.map((v) => v.slice());
  next[k] = mirror(cell[k], f[0], f[1], f[2]);
  return next;
};
const centroid = (cell) => [0, 1, 2].map((a) => (cell[0][a] + cell[1][a] + cell[2][a] + cell[3][a]) / 4);
const V = (a) => new THREE.Vector3(a[0], a[1], a[2]);

/* ---------- the path tree ----------
   Every step ever taken is a node: { p: the node it came from, k: the corner whose opposite
   face it came in through }. Walking back and leaving through a different face adds a second
   child, which is a fork. Nothing is ever overwritten, so every walk can be replayed.
     cur  = the node the sphere is in
     tip  = the end of the path being followed; `line` is the nodes from the start to it */
const ROOT_CELL = [[0, 0, 0], [2, 0, 0], [1, 1, 1], [1, 1, -1]], ROOT_CLOSED = 3;
let nodes = [], heads = [0], cur = 0, tip = 0, line = [0];
let touched = false;   // the viewer has acted this visit
let localT = 0;        // when the copy loaded from this browser was saved

function freshTree() {
  nodes = [{ p: -1, k: ROOT_CLOSED, cell: ROOT_CELL, c: centroid(ROOT_CELL), depth: 0, kids: [], last: -1, b: 0 }];
  heads = [0]; cur = 0; tip = 0; line = [0];
}
function addNode(p, k) {
  const P = nodes[p], cell = across(P.cell, k), i = nodes.length;
  let b = P.b;                                         // the first way out of a cell continues its path
  if (P.kids.length) { b = heads.length; heads.push(i); } // any later way out starts a new one
  nodes.push({ p, k, cell, c: centroid(cell), depth: P.depth + 1, kids: [], last: -1, b });
  P.kids.push(i);
  return i;
}
const childVia = (n, k) => { for (const i of nodes[n].kids) if (nodes[i].k === k) return i; return -1; };
const followLast = (n) => {
  while (nodes[n].kids.length) { const N = nodes[n]; n = N.last >= 0 ? N.last : N.kids[N.kids.length - 1]; }
  return n;
};
function setTip(t) {
  tip = t; line = [];
  for (let n = t; n >= 0; n = nodes[n].p) line.push(n);
  line.reverse();
  for (let d = 0; d + 1 < line.length; d++) nodes[line[d]].last = line[d + 1];
}
const onLine = (i) => line[nodes[i].depth] === i;
const exitsOf = (n) => [0, 1, 2, 3].filter((k) => k !== nodes[n].k);
const headingOf = (n) => V(nodes[n].c).sub(V(centroid(across(nodes[n].cell, nodes[n].k)))).normalize();

let view = 'first';                    // 'first' looks out from inside the sphere; 'third' follows it
let blend = 1;                         // eased 0..1 between the two cameras
let move = null;                       // { from, t0, dur } while the sphere is gliding
let playing = false, playAt = 0;

function serialize() {
  const n = nodes.length - 1, p = new Array(n), k = new Array(n);
  for (let i = 1; i <= n; i++) { p[i - 1] = nodes[i].p; k[i - 1] = nodes[i].k; }
  return { v: 2, t: Date.now(), p, k, cur, tip, view };
}
// fold a saved tree into the one in memory (a union: nothing here is lost);
// returns saved index -> index here, or null if the saved copy is malformed
function merge(d) {
  if (!d || !Array.isArray(d.p) || !Array.isArray(d.k) || d.p.length !== d.k.length || d.p.length > 60000) return null;
  for (let i = 0; i < d.p.length; i++) {
    const sp = d.p[i], k = d.k[i];
    if (!Number.isInteger(sp) || sp < 0 || sp > i || !Number.isInteger(k) || k < 0 || k > 3) return null;
    if (k === (sp === 0 ? ROOT_CLOSED : d.k[sp - 1])) return null; // cannot leave through the closed face
  }
  const map = [0];
  for (let i = 0; i < d.p.length; i++) {
    const lp = map[d.p[i]], have = childVia(lp, d.k[i]);
    map.push(have >= 0 ? have : addNode(lp, d.k[i]));
  }
  return map;
}
function adoptPosition(d, map) {
  const t = Number.isInteger(d.tip) && map[d.tip] !== undefined ? map[d.tip] : 0;
  setTip(followLast(t));
  const c = Number.isInteger(d.cur) && map[d.cur] !== undefined ? map[d.cur] : tip;
  cur = onLine(c) ? c : tip;
}

/* ---------- scene ---------- */
renderer.setClearColor(GROUND, 1);
const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(50, 1, 0.03, 80);
scene.add(camera);
const key = new THREE.DirectionalLight(0xffffff, 0.9);
key.position.set(-0.6, 1, 1);
camera.add(key);

// faint wireframe of every cell near the sphere, lit by distance from it
const lattice = (() => {
  const R = 6, pos = [];
  const seg = (a, b) => pos.push(a[0], a[1], a[2], b[0], b[1], b[2]);
  for (let par = 0; par < 2; par++) {
    const lim = R - par;
    for (let x = -lim; x <= lim; x += 2) for (let y = -lim; y <= lim; y += 2) for (let z = -lim; z <= lim; z += 2) {
      if (x + 2 <= lim) seg([x, y, z], [x + 2, y, z]);
      if (y + 2 <= lim) seg([x, y, z], [x, y + 2, z]);
      if (z + 2 <= lim) seg([x, y, z], [x, y, z + 2]);
      if (par === 0) {
        for (const sx of [-1, 1]) for (const sy of [-1, 1]) for (const sz of [-1, 1]) {
          const q = [x + sx, y + sy, z + sz];
          if (Math.max(Math.abs(q[0]), Math.abs(q[1]), Math.abs(q[2])) <= R - 1) seg([x, y, z], q);
        }
      }
    }
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(pos), 3));
  const m = new THREE.ShaderMaterial({
    uniforms: {
      uSphere: { value: new THREE.Vector3() },
      uRadius: { value: 4.6 },
      uGain: { value: 0.46 },
      uLine: { value: LINE },
      uDot: { value: DOT },
    },
    vertexShader: `
      uniform vec3 uSphere; uniform float uRadius; varying float vA;
      void main() {
        vec4 wp = modelMatrix * vec4(position, 1.0);
        float f = clamp(1.0 - distance(wp.xyz, uSphere) / uRadius, 0.0, 1.0);
        vA = f * f;
        gl_Position = projectionMatrix * viewMatrix * wp;
      }`,
    fragmentShader: `
      uniform vec3 uLine; uniform vec3 uDot; uniform float uGain; varying float vA;
      void main() { gl_FragColor = vec4(mix(uLine, uDot, vA * vA * 0.6), vA * uGain); }`,
    transparent: true, depthWrite: false, blending: THREE.AdditiveBlending,
  });
  const mesh = new THREE.LineSegments(g, m);
  mesh.frustumCulled = false;
  scene.add(mesh);
  return mesh;
})();

const dyn = (n) => {
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(n * 3), 3));
  return g;
};
const put = (obj, nums) => {
  const a = obj.geometry.attributes.position;
  a.array.set(nums);
  a.needsUpdate = true;
  obj.geometry.setDrawRange(0, nums.length / 3);
};
const glow = (extra) => Object.assign({ transparent: true, depthWrite: false, blending: THREE.AdditiveBlending }, extra);
const add = (obj) => { obj.frustumCulled = false; scene.add(obj); return obj; };

const curEdges = add(new THREE.LineSegments(dyn(12), new THREE.LineBasicMaterial(glow({ color: LINE, opacity: 0.6 }))));
const doorFill = add(new THREE.Mesh(dyn(9), new THREE.MeshBasicMaterial(glow({ color: DOT, side: THREE.DoubleSide }))));
const doorNew = add(new THREE.Mesh(dyn(54), new THREE.MeshBasicMaterial(glow({ color: DOT, side: THREE.DoubleSide }))));
const doorSeen = add(new THREE.Mesh(dyn(54), new THREE.MeshBasicMaterial(glow({ color: LINE, side: THREE.DoubleSide }))));
const exitEdges = add(new THREE.LineSegments(dyn(18), new THREE.LineBasicMaterial(glow({ color: DOT }))));
const exitFaces = add(new THREE.Mesh(dyn(27), new THREE.MeshBasicMaterial(glow({ color: DOT, side: THREE.DoubleSide }))));

// every saved step as a line: green behind the sphere, pale ahead of it, dim on other paths
const treeLines = (() => {
  const g = dyn(MAX_SEG * 2);
  g.setAttribute('tint', new THREE.BufferAttribute(new Float32Array(MAX_SEG * 6), 3));
  const m = new THREE.ShaderMaterial({
    uniforms: { uSphere: { value: new THREE.Vector3() } },
    vertexShader: `
      attribute vec3 tint; uniform vec3 uSphere; varying vec3 vC;
      void main() {
        vec4 wp = modelMatrix * vec4(position, 1.0);
        float f = clamp(1.0 - distance(wp.xyz, uSphere) / 22.0, 0.0, 1.0);
        vC = tint * (0.18 + 0.82 * f * f);
        gl_Position = projectionMatrix * viewMatrix * wp;
      }`,
    fragmentShader: `varying vec3 vC; void main() { gl_FragColor = vec4(vC, 1.0); }`,
    transparent: true, depthWrite: false, blending: THREE.AdditiveBlending,
  });
  return add(new THREE.LineSegments(g, m));
})();

// the star stream: points that drift along every saved step and twinkle as they go
const stars = (() => {
  const n = MAX_SEG * STARS, g = dyn(n), seed = new Float32Array(n);
  for (let i = 0; i < n; i++) { const x = Math.sin(i * 12.9898 + 4.1) * 43758.5453; seed[i] = x - Math.floor(x); }
  g.setAttribute('aEnd', new THREE.BufferAttribute(new Float32Array(n * 3), 3));
  g.setAttribute('tint', new THREE.BufferAttribute(new Float32Array(n * 3), 3));
  g.setAttribute('aSeed', new THREE.BufferAttribute(seed, 1));
  const m = new THREE.ShaderMaterial({
    uniforms: { uSphere: { value: new THREE.Vector3() }, uTime: { value: 0 }, uScale: { value: 500 }, uPx: { value: 1 } },
    vertexShader: `
      attribute vec3 aEnd; attribute vec3 tint; attribute float aSeed;
      uniform vec3 uSphere; uniform float uTime; uniform float uScale; uniform float uPx;
      varying vec3 vC;
      float h(float n) { return fract(sin(n * 127.1) * 43758.5453); }
      void main() {
        vec3 dir = aEnd - position;
        float t = fract(aSeed + uTime * (0.07 + 0.13 * h(aSeed + 1.0)));   // drift from one cell to the next
        vec3 n1 = normalize(cross(dir, vec3(0.31, 0.87, 0.38)));
        vec3 n2 = normalize(cross(dir, n1));
        float ang = 6.2832 * h(aSeed + 2.0), rad = 0.085 * sqrt(h(aSeed + 3.0));
        vec3 p = position + dir * t + (n1 * cos(ang) + n2 * sin(ang)) * rad;
        vec4 wp = modelMatrix * vec4(p, 1.0);
        vec4 mv = viewMatrix * wp;
        float f = clamp(1.0 - distance(wp.xyz, uSphere) / 22.0, 0.0, 1.0);
        float tw = 0.5 + 0.5 * sin(uTime * (1.2 + 3.2 * h(aSeed + 4.0)) + aSeed * 40.0);
        float near = smoothstep(0.12, 0.55, -mv.z);                           // no blobs against the lens
        vC = tint * (0.35 + 0.65 * tw) * (0.2 + 0.8 * f * f) * near;
        float size = 0.022 + 0.07 * pow(h(aSeed + 5.0), 3.0);                 // mostly faint, a few bright
        gl_PointSize = clamp(size * uScale / max(0.05, -mv.z), 1.6 * uPx, 15.0 * uPx);
        gl_Position = projectionMatrix * mv;
      }`,
    fragmentShader: `
      varying vec3 vC;
      void main() {
        vec2 q = gl_PointCoord - 0.5;
        float core = smoothstep(0.5, 0.0, length(q));
        float glint = max(0.0, 1.0 - abs(q.x) * 16.0) * max(0.0, 1.0 - abs(q.y) * 2.2)
                    + max(0.0, 1.0 - abs(q.y) * 16.0) * max(0.0, 1.0 - abs(q.x) * 2.2);
        gl_FragColor = vec4(vC * (core * core * 1.5 + glint * 0.45), 1.0);
      }`,
    transparent: true, depthWrite: false, blending: THREE.AdditiveBlending,
  });
  return add(new THREE.Points(g, m));
})();
const STAR = DOT.clone().lerp(new THREE.Color(0xffffff), 0.45);

const sphere = add(new THREE.Mesh(
  new THREE.SphereGeometry(0.13, 32, 20),
  new THREE.MeshPhongMaterial({ color: 0xd6ffe6, emissive: DOT, emissiveIntensity: 0.6, shininess: 70 })
));
const halo = (() => {
  const c = document.createElement('canvas');
  c.width = c.height = 128;
  const x = c.getContext('2d');
  const rgb = `${Math.round(DOT.r * 255)},${Math.round(DOT.g * 255)},${Math.round(DOT.b * 255)}`;
  const g = x.createRadialGradient(64, 64, 0, 64, 64, 64);
  g.addColorStop(0, `rgba(${rgb},0.85)`);
  g.addColorStop(0.22, `rgba(${rgb},0.3)`);
  g.addColorStop(1, `rgba(${rgb},0)`);
  x.fillStyle = g;
  x.fillRect(0, 0, 128, 128);
  return add(new THREE.Sprite(new THREE.SpriteMaterial(glow({ map: new THREE.CanvasTexture(c) }))));
})();

// rebuild everything that depends on where the sphere is and what has been saved
const EDGES = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
function rebuild() {
  const cell = nodes[cur].cell;
  put(curEdges, EDGES.flatMap(([a, b]) => [...cell[a], ...cell[b]]));
  const fill = [], fresh = [], seen = [], edges = [], faces = [];
  for (const k of exitsOf(cur)) {
    const f = cell.filter((_, i) => i !== k);
    const far = across(cell, k)[k];
    const g = [0, 1, 2].map((a) => (f[0][a] + f[1][a] + f[2][a]) / 3);
    fill.push(...f[0], ...f[1], ...f[2]);
    // seen from inside the cell the frames are very close, so they are drawn thinner
    const o = f.map((v) => mix3(g, v, 0.72)), n = f.map((v) => mix3(g, v, view === 'first' ? 0.7 : 0.655));
    const frame = childVia(cur, k) >= 0 ? seen : fresh; // a doorway already walked through is drawn pale
    for (let i = 0; i < 3; i++) {
      const j = (i + 1) % 3;
      frame.push(...o[i], ...o[j], ...n[j], ...o[i], ...n[j], ...n[i]);
      faces.push(...far, ...f[i], ...f[j]);
      edges.push(...far, ...f[i]);
    }
  }
  put(doorFill, fill); put(doorNew, fresh); put(doorSeen, seen); put(exitEdges, edges); put(exitFaces, faces);

  const pa = treeLines.geometry.attributes.position, ta = treeLines.geometry.attributes.tint;
  const sg = stars.geometry, sp = sg.attributes.position, se = sg.attributes.aEnd, sc = sg.attributes.tint;
  const N = nodes.length, cd = nodes[cur].depth;
  for (let i = Math.max(1, N - MAX_SEG); i < N; i++) {
    const n = nodes[i], A = nodes[n.p].c, B = n.c;
    const s = (i - 1) % MAX_SEG; // a step keeps its slot, so its stars do not jump when the tree grows
    let col = LINE, a = 0.06, star = LINE, sa = 0.3;
    if (onLine(i)) {
      if (n.depth <= cd) {
        col = DOT; a = Math.max(0.08, 0.28 - 0.015 * (cd - n.depth));
        star = STAR; sa = Math.max(0.42, 1 - 0.03 * (cd - n.depth));
      } else { a = 0.16; sa = 0.8; }
    }
    pa.array.set(A, s * 6);
    pa.array.set(B, s * 6 + 3);
    for (let v = 0; v < 2; v++) ta.setXYZ(s * 2 + v, col.r * a, col.g * a, col.b * a);
    for (let j = 0; j < STARS; j++) {
      const o = s * STARS + j;
      sp.array.set(A, o * 3);
      se.array.set(B, o * 3);
      sc.setXYZ(o, star.r * sa, star.g * sa, star.b * sa);
    }
  }
  const count = Math.min(N - 1, MAX_SEG);
  pa.needsUpdate = true; ta.needsUpdate = true;
  sp.needsUpdate = true; se.needsUpdate = true; sc.needsUpdate = true;
  treeLines.geometry.setDrawRange(0, count * 2);
  sg.setDrawRange(0, count * STARS);
}

/* ---------- HUD ---------- */
const elStep = $('s-step'), elLen = $('s-len'), elPath = $('s-path'), elCoord = $('s-coord');
const scrub = $('scrub'), btnBack = $('back'), btnFwd = $('fwd'), btnPlay = $('play'), playIcon = $('play-icon');
const btnPaths = $('paths'), panel = $('panel'), list = $('path-list'), elStore = $('store'), btnClear = $('clear');
const btnView = $('view');
const SVG = 'http://www.w3.org/2000/svg';
const icon = (name) => {
  const s = document.createElementNS(SVG, 'svg'), u = document.createElementNS(SVG, 'use');
  s.setAttribute('class', 'ic'); s.setAttribute('aria-hidden', 'true');
  u.setAttribute('href', '#i-' + name);
  s.append(u);
  return s;
};
// an icon with a number beside it
const pair = (name, n) => {
  const el = document.createElement('span'), t = document.createElement('span');
  el.className = 'stat';
  t.textContent = String(n);
  el.append(icon(name), t);
  return el;
};
const pad = (n) => String(n).padStart(4, '0');
const sign = (n) => (n < 0 ? '−' : '+') + Math.abs(n);

function hud() {
  const N = nodes[cur], c = N.c.map((n) => n * 2);
  elStep.textContent = pad(N.depth);
  elLen.textContent = pad(line.length - 1);
  elPath.textContent = `${nodes[tip].b + 1}/${heads.length}`;
  elCoord.textContent = `[${sign(c[0])},${sign(c[1])},${sign(c[2])}]`;
  scrub.max = String(line.length - 1);
  scrub.value = String(N.depth);
  scrub.disabled = line.length < 2;
  btnBack.disabled = N.p < 0;
  btnFwd.disabled = cur === tip;
  btnPlay.disabled = line.length < 2;
  if (hintEl.childElementCount) hintEl.hidden = nodes.length > 4;
  if (!panel.hidden) renderPaths();
}

function renderPaths() {
  list.textContent = '';
  heads.forEach((head, b) => {
    let leaf = head;
    while (nodes[leaf].kids.length) leaf = nodes[leaf].kids[0];
    const li = document.createElement('li'), btn = document.createElement('button'), main = document.createElement('span');
    btn.type = 'button';
    if (leaf === tip) btn.setAttribute('aria-current', 'true');
    main.className = 'row-main';
    main.append(pair('branch', b + 1), pair('steps', nodes[leaf].depth));
    btn.append(main);
    let label = `Path ${b + 1}, ${nodes[leaf].depth} steps`;
    if (b > 0) { // where it left an earlier path
      const fork = nodes[head].p, subl = document.createElement('span');
      subl.className = 'row-sub';
      subl.append('from', pair('branch', nodes[fork].b + 1), 'at', pair('steps', nodes[fork].depth));
      btn.append(subl);
      label += `, forks from path ${nodes[fork].b + 1} at step ${nodes[fork].depth}`;
    }
    btn.setAttribute('aria-label', label);
    btn.addEventListener('click', () => {
      setPlaying(false);
      touched = true;
      setTip(leaf);
      goTo(leaf, false);
      togglePanel(false);
    });
    li.append(btn);
    list.append(li);
  });
}
function togglePanel(open) {
  panel.hidden = !open;
  btnPaths.setAttribute('aria-expanded', String(open));
  if (open) { renderPaths(); showStore(); }
}
btnPaths.addEventListener('click', () => togglePanel(panel.hidden));

/* ---------- camera: sits behind the sphere and turns with it ---------- */
const q = new THREE.Quaternion(), qT = new THREE.Quaternion();
const focus = new THREE.Vector3(), pos = new THREE.Vector3();
let settled = false;
function aimCamera() {
  const m = new THREE.Matrix4().lookAt(new THREE.Vector3(), headingOf(cur), new THREE.Vector3(0, 1, 0));
  qT.setFromRotationMatrix(m);
  settled = false;
}

/* ---------- moving through the tree ---------- */
// put the sphere in node n; glide there, or jump when it is a leap through time
function goTo(n, glide) {
  const hOld = headingOf(cur);
  cur = n;
  qT.premultiply(new THREE.Quaternion().setFromUnitVectors(hOld, headingOf(cur)));
  move = glide && !reduce.matches
    ? { from: pos.clone(), t0: performance.now(), dur: view === 'first' ? 520 : 340 }
    : null;
  rebuild();
  hud();
  scheduleSave();
}
// leave the current cell through the face opposite corner k
function stepThrough(k) {
  setPlaying(false);
  touched = true;
  let c = childVia(cur, k);
  if (c < 0) { c = addNode(cur, k); setTip(c); }          // new ground: extends this path, or forks it
  else if (!onLine(c)) setTip(followLast(c));              // a doorway onto another saved path
  nodes[cur].last = c;
  goTo(c, true);
}
function stepBack() { if (nodes[cur].p >= 0) { setPlaying(false); touched = true; goTo(nodes[cur].p, true); } }
function stepForward() { if (cur !== tip) { setPlaying(false); touched = true; goTo(line[nodes[cur].depth + 1], true); } }
function scrubTo(d) {
  d = Math.max(0, Math.min(line.length - 1, d | 0));
  if (line[d] === cur) return;
  setPlaying(false);
  touched = true;
  goTo(line[d], false);
}
function setPlaying(on) {
  if (playing === on) return;
  playing = on;
  playIcon.setAttribute('href', on ? '#i-pause' : '#i-play');
  btnPlay.setAttribute('aria-label', on ? 'Pause replay' : 'Replay this path');
  btnPlay.title = on ? 'Pause replay' : 'Replay this path';
}
function togglePlay() {
  if (playing) { setPlaying(false); return; }
  if (line.length < 2) return;
  touched = true;
  playAt = performance.now();
  if (cur === tip) { goTo(line[0], false); playAt += 600; } // at the end: start over from the beginning
  setPlaying(true);
}

const syncView = () => btnView.setAttribute('aria-checked', String(view === 'first'));
function setView(v) {
  view = v === 'first' ? 'first' : 'third';
  syncView();
  rebuild();
  scheduleSave();
}
btnView.addEventListener('click', () => setView(view === 'first' ? 'third' : 'first'));
btnBack.addEventListener('click', stepBack);
btnFwd.addEventListener('click', stepForward);
btnPlay.addEventListener('click', togglePlay);
scrub.addEventListener('input', () => scrubTo(Number(scrub.value)));

// deleting takes two taps: the first arms the button (it glows red), the second deletes
let armed = 0;
function disarm() {
  armed = 0;
  btnClear.classList.remove('armed');
  btnClear.setAttribute('aria-label', 'Delete all paths');
  showStore();
}
btnClear.addEventListener('click', () => {
  if (Date.now() < armed) {
    disarm();
    setPlaying(false);
    touched = true;
    freshTree();
    move = null;
    aimCamera();
    rebuild();
    hud();
    save();
  } else {
    armed = Date.now() + 3000;
    btnClear.classList.add('armed');
    btnClear.setAttribute('aria-label', 'Tap again to delete all paths');
    showStore();
    setTimeout(() => { if (armed && Date.now() >= armed) disarm(); }, 3100);
  }
});

/* ---------- saving ----------
   The tree is kept in this browser straight away and, when the viewer is signed in,
   in their own private space on the artifact so it follows them between devices. */
let remoteDoc = null, remoteOk = false, localOk = true, tooBig = false;
let saveTimer = 0, saving = false, again = false;
function showStore() {
  elStore.textContent = Date.now() < armed ? 'Tap again to delete every path.'
    : tooBig ? 'Too many steps to save. Delete paths to start saving again.'
    : remoteOk ? 'Saved to your account.'
    : localOk ? 'Saved in this browser only.'
    : 'Not saved: this browser blocks storage.';
}
function saveLocal(data) {
  try { localStorage.setItem(LS, JSON.stringify(data)); localOk = true; } catch (err) { localOk = false; }
}
function scheduleSave() { clearTimeout(saveTimer); saveTimer = setTimeout(save, 1200); }
async function save() {
  clearTimeout(saveTimer);
  tooBig = nodes.length > MAX_SAVE;
  if (tooBig) { showStore(); return; }
  const data = serialize();
  saveLocal(data);
  if (remoteDoc) {
    if (saving) { again = true; return; }
    saving = true;
    try { await remoteDoc.set(data); remoteOk = true; }
    catch (err) {
      remoteOk = false;
      const code = err && err.code;
      if (code === 'unavailable') again = true;                 // passing trouble: try once more
      else if (code !== 'resource_exhausted') remoteDoc = null; // not allowed here: stay local this visit
    }
    saving = false;
    if (again) { again = false; saveTimer = setTimeout(save, 2500); }
  }
  showStore();
}
addEventListener('pagehide', () => { if (nodes.length <= MAX_SAVE) saveLocal(serialize()); });

async function connect() {
  const use = window.claude && window.claude.use;
  if (typeof use !== 'function') return;
  try {
    const [db, user] = await Promise.all([window.claude.use('db'), window.claude.use('user')]);
    if (!db || !user) return;
    const id = await user.id();
    if (!id) return;
    const doc = db.doc('data/users/' + id + '/pathway');
    const snap = await doc.get();
    remoteDoc = doc;
    remoteOk = true;
    if (snap.exists) {
      const d = snap.data(), before = nodes.length, map = merge(d);
      if (map) {
        // take the saved position too, unless the viewer has already moved or this browser's copy is newer
        if (!touched && (d.t || 0) >= localT) {
          adoptPosition(d, map);
          if (d.v >= 2 && (d.view === 'first' || d.view === 'third')) { view = d.view; blend = view === 'first' ? 1 : 0; setView(view); }
          move = null;
          aimCamera();
        }
        rebuild();
        hud();
        if (nodes.length !== d.p.length + 1 || before > 1) scheduleSave();
      }
    } else if (nodes.length > 1) scheduleSave();
  } catch (err) { /* stay local */ }
  showStore();
}

/* ---------- input ---------- */
const toScreen = (a) => {
  const p = V(a).project(camera);
  return [(p.x * 0.5 + 0.5) * cv.clientWidth, (-p.y * 0.5 + 0.5) * cv.clientHeight];
};
// first person: the camera is inside the cell, so the tap ray leaves through exactly one face
function faceUnder(x, y) {
  const o = camera.position, cell = nodes[cur].cell;
  const d = new THREE.Vector3((x / cv.clientWidth) * 2 - 1, -(y / cv.clientHeight) * 2 + 1, 0.5)
    .unproject(camera).sub(o).normalize();
  let best = -1, bestT = Infinity;
  for (let k = 0; k < 4; k++) {
    const f = cell.filter((_, i) => i !== k);
    let n = cross(sub(f[1], f[0]), sub(f[2], f[0]));
    if (dot3(n, sub(cell[k], f[0])) > 0) n = n.map((v) => -v); // make it point outward
    const dn = n[0] * d.x + n[1] * d.y + n[2] * d.z;
    if (dn <= 1e-6) continue;
    const t = (n[0] * (f[0][0] - o.x) + n[1] * (f[0][1] - o.y) + n[2] * (f[0][2] - o.z)) / dn;
    if (t > 0 && t < bestT) { bestT = t; best = k; }
  }
  return best;
}
function tap(x, y) {
  if (!panel.hidden) { togglePanel(false); return; }
  if (move) return;
  if (view === 'first') {
    const k = faceUnder(x, y);
    if (k >= 0 && k !== nodes[cur].k) stepThrough(k);
    return;
  }
  let best = -1, bestD = Infinity;
  for (const k of exitsOf(cur)) {
    const s = toScreen(centroid(across(nodes[cur].cell, k)));
    const d = Math.hypot(s[0] - x, s[1] - y);
    if (d < bestD) { bestD = d; best = k; }
  }
  stepThrough(best);
}
function steer(dx, dy) {
  if (move) return;
  const right = new THREE.Vector3(1, 0, 0).applyQuaternion(camera.quaternion);
  const up = new THREE.Vector3(0, 1, 0).applyQuaternion(camera.quaternion);
  const c = V(nodes[cur].c);
  const scored = exitsOf(cur).map((k) => {
    const e = V(centroid(across(nodes[cur].cell, k))).sub(c);
    const sx = e.dot(right), sy = e.dot(up), len = Math.hypot(sx, sy);
    return { k, s: len < 0.05 ? -1 : (sx * dx + sy * dy) / len };
  }).sort((a, b) => b.s - a.s);
  if (scored[0].s - scored[1].s < 0.05) return; // key points equally at two exits
  stepThrough(scored[0].k);
}
function orbit(dx, dy) {
  const u = new THREE.Vector3(0, 1, 0).applyQuaternion(qT);
  const r = new THREE.Vector3(1, 0, 0).applyQuaternion(qT);
  const d = new THREE.Quaternion().setFromAxisAngle(u, -dx * 0.006)
    .multiply(new THREE.Quaternion().setFromAxisAngle(r, -dy * 0.006));
  qT.premultiply(d);
  q.premultiply(d);
}

let ptr = null;
cv.addEventListener('pointerdown', (e) => {
  if (ptr) return;
  ptr = { id: e.pointerId, x: e.clientX, y: e.clientY, x0: e.clientX, y0: e.clientY, moved: false };
  try { cv.setPointerCapture(e.pointerId); } catch (err) {}
});
cv.addEventListener('pointermove', (e) => {
  if (!ptr || e.pointerId !== ptr.id) return;
  if (!ptr.moved && Math.hypot(e.clientX - ptr.x0, e.clientY - ptr.y0) > 6) ptr.moved = true;
  if (ptr.moved) {
    const sgn = view === 'first' ? -1 : 1; // the scene follows the finger in both views
    orbit(sgn * (e.clientX - ptr.x), sgn * (e.clientY - ptr.y));
  }
  ptr.x = e.clientX; ptr.y = e.clientY;
});
cv.addEventListener('pointerup', (e) => {
  if (!ptr || e.pointerId !== ptr.id) return;
  const wasTap = !ptr.moved;
  ptr = null;
  if (wasTap) {
    const r = cv.getBoundingClientRect();
    tap(e.clientX - r.left, e.clientY - r.top);
  }
});
cv.addEventListener('pointercancel', () => { ptr = null; });

const KEYS = {
  ArrowLeft: [-1, 0], a: [-1, 0], ArrowRight: [1, 0], d: [1, 0],
  ArrowUp: [0, 1], w: [0, 1], ArrowDown: [0, -1], s: [0, -1],
};
addEventListener('keydown', (e) => {
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  if (e.target === scrub) return; // the slider handles its own arrow keys
  const k = e.key.length === 1 ? e.key.toLowerCase() : e.key;
  if (k === 'Escape') { togglePanel(false); return; }
  if (k === 'v') { setView(view === 'first' ? 'third' : 'first'); return; }
  if (k === 'z' || k === 'Backspace') { e.preventDefault(); stepBack(); return; }
  if (k === 'x') { stepForward(); return; }
  if (k === 'r') { scrubTo(0); return; }
  if (k === ' ' && e.target === document.body) { e.preventDefault(); togglePlay(); return; }
  if (KEYS[k]) { e.preventDefault(); steer(KEYS[k][0], KEYS[k][1]); }
});

/* ---------- frame ---------- */
let fovThird = 50, fovFirst = 80;
function resize() {
  const w = cv.clientWidth, h = cv.clientHeight;
  if (!w || !h) return;
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
  renderer.setSize(w, h, false);
  camera.aspect = w / h;
  // keep the horizontal view wide enough on a tall phone screen
  const v = 2 * Math.atan(Math.tan(23 * Math.PI / 180) / camera.aspect) * 180 / Math.PI;
  fovThird = Math.max(46, Math.min(82, v));
  const w1 = 2 * Math.atan(Math.tan(35 * Math.PI / 180) / camera.aspect) * 180 / Math.PI;
  fovFirst = Math.max(78, Math.min(108, w1));
  camera.fov = fovThird + (fovFirst - fovThird) * blend;
  camera.updateProjectionMatrix();
}
new ResizeObserver(resize).observe(cv);
resize();

const fwd = new THREE.Vector3(), upv = new THREE.Vector3(), look = new THREE.Vector3(), ahead = new THREE.Vector3();
let last = performance.now();
function frame(now) {
  const dt = Math.min(0.05, (now - last) / 1000);
  last = now;
  const still = reduce.matches;
  const pulse = still ? 0 : Math.sin(now / 420);

  // replay: keep stepping along the path until its end
  if (playing && !move && now >= playAt) {
    if (cur === tip) setPlaying(false);
    else { goTo(line[nodes[cur].depth + 1], true); playAt = now + (still ? 450 : (view === 'first' ? 610 : 430)); }
  }

  // sphere position, eased across the face it is passing through
  const c = V(nodes[cur].c);
  let k = 1;
  if (move) {
    const t = Math.min(1, (now - move.t0) / move.dur);
    k = t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
    pos.copy(move.from).lerp(c, k);
    if (t >= 1) move = null;
  } else pos.copy(c);

  if (!settled || still) { focus.copy(pos); q.copy(qT); settled = true; }
  else {
    focus.lerp(pos, 1 - Math.exp(-dt * 5));
    q.slerp(qT, 1 - Math.exp(-dt * 4));
  }
  fwd.set(0, 0, -1).applyQuaternion(q);
  upv.set(0, 1, 0).applyQuaternion(q);
  // glide between the chase camera and the view from inside the sphere
  const goal = view === 'first' ? 1 : 0;
  blend = still ? goal : blend + (goal - blend) * (1 - Math.exp(-dt * 6));
  if (Math.abs(goal - blend) < 0.001) blend = goal;
  const b = blend;
  camera.position.copy(focus).addScaledVector(fwd, -4.6).addScaledVector(upv, 1.0).lerp(pos, b);
  camera.up.copy(upv);
  camera.lookAt(look.copy(focus).addScaledVector(fwd, 0.4).lerp(ahead.copy(pos).add(fwd), b));
  const fov = fovThird + (fovFirst - fovThird) * b;
  if (Math.abs(camera.fov - fov) > 0.01) { camera.fov = fov; camera.updateProjectionMatrix(); }

  sphere.position.copy(pos);
  halo.position.copy(pos);
  halo.scale.setScalar(1.7 * (1 + 0.07 * pulse));
  sphere.visible = halo.visible = b < 0.9;
  halo.material.opacity = Math.max(0, 1 - b / 0.9);
  lattice.position.set(2 * Math.round(pos.x / 2), 2 * Math.round(pos.y / 2), 2 * Math.round(pos.z / 2));
  lattice.material.uniforms.uSphere.value.copy(pos);
  treeLines.material.uniforms.uSphere.value.copy(pos);
  const su = stars.material.uniforms;
  su.uSphere.value.copy(pos);
  su.uTime.value = still ? 0 : (now / 1000) % 3600;
  su.uPx.value = renderer.getPixelRatio();
  su.uScale.value = cv.height / (2 * Math.tan(camera.fov * Math.PI / 360));

  doorFill.material.opacity = (0.1 - 0.045 * b + 0.03 * pulse * (1 - 0.5 * b)) * k;
  doorNew.material.opacity = 0.62 * k;
  doorSeen.material.opacity = 0.5 * k;
  exitEdges.material.opacity = 0.3 * k;
  exitFaces.material.opacity = 0.04 * k;

  renderer.render(scene, camera);
  requestAnimationFrame(frame);
}

/* ---------- boot ---------- */
function start(data) {
  freshTree();
  let d = data && Array.isArray(data.p) ? data : null; // carried across a republish
  if (!d) {
    try { d = JSON.parse(localStorage.getItem(LS) || 'null'); } catch (err) { d = null; localOk = false; }
  }
  const map = merge(d);
  if (map) {
    adoptPosition(d, map);
    localT = d.t || 0;
    if (d.v >= 2 && (d.view === 'first' || d.view === 'third')) view = d.view; // older saves predate the first-person default
  }
  blend = view === 'first' ? 1 : 0;
  syncView();
  pos.copy(V(nodes[cur].c));
  aimCamera();
  rebuild();
  hud();
  showStore();
  requestAnimationFrame(frame);
  connect();
}
window.claude?.hot?.snapshot?.(() => serialize());
if (window.claude?.hot?.ready) window.claude.hot.ready(start);
else start(window.claude?.hot?.data ?? {});
})();
