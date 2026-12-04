"use strict";
const $ = s => document.querySelector(s);
const fx = (n, d) => n == null || !isFinite(n) ? "N/A" : n.toFixed(d);
const fi = n => fx(n, n > 0 && n < 0.1 ? 4 : 3);
const esc = s => String(s).replace(/[&<>"']/g, m => ({"&":"&amp;","<":"&lt;",">":"&gt;","\"":"&quot;","'":"&#39;"}[m]));

/* ============================================================
   1. APPLICATION STATE
   ============================================================ */
const fresh = () => DEF.map(d => ({ id: d.id, R: d.R, s: "on" }));
let S = {
  V: 12,
  mode: "parallel",
  run: true,
  sel: "cl",             // selected appliance ID (always kept for quick controls)
  insp: { type: "app", id: "cl" }, // active inspector target: app | wire | jb | mdp
  vmode: "xray",         // normal | wiring | xray | circuit | split
  room: "all",           // all | Living Room | Bedroom | Kitchen | Bathroom | Dining Area
  wireInsp: false,       // wire inspection mode toggle
  apps: [],
  bt: {},
  pm: 0
};
let P = { theme: "light", mode: "parallel", notes: {}, quiz: {} };
let LOG = [], HIST = [], C = null, T0 = Date.now();

/* ============================================================
   2. APPLIANCE CONFIGURATION & ARCHITECTURAL FLOOR PLAN
   ============================================================ */
let DEF = [], ROOMS = [], MDP = {}, JBS = [];
const df = id => DEF.find(d => d.id === id);
const ap = id => S.apps.find(a => a.id === id);
const jbById = id => JBS.find(j => j.id === id);

/* ============================================================
   3. ELECTRICAL CALCULATION ENGINE (SINGLE SOURCE OF TRUTH)
   ============================================================ */
function compute(mode, apps, V) {
  const r = {
    mode, V, rows: {}, open: false, openCount: 0, breakIds: [],
    Rt: null, I: 0, P: 0, junctions: {}, chk: {}
  };
  const ok = a => a.s === "on" && a.R > 0;
  apps.forEach(a => { if (!(a.R > 0)) a.R = 1; });

  if (mode === "series") {
    const bads = apps.filter(a => !ok(a));
    r.openCount = bads.length;
    r.breakIds = bads.map(a => a.id);
    if (bads.length > 0) {
      r.open = true;
      r.breakId = bads[0].id;
      apps.forEach(a => {
        const isBad = !ok(a);
        // Single open gap carries full V across the open break; multiple open breaks leave individual gap voltages indeterminate in an ideal circuit.
        const vVal = !isBad ? 0 : (bads.length === 1 ? V : null);
        r.rows[a.id] = {
          v: vVal, i: 0, p: 0,
          vNote: !isBad ? "0 V (no current through closed load)" : (bads.length === 1 ? "Open-circuit potential across single break" : "Indeterminate (multiple open breaks in ideal series loop)")
        };
      });
    } else {
      r.Rt = apps.reduce((s, a) => s + a.R, 0);
      r.I = V / r.Rt;
      apps.forEach(a => {
        const v = r.I * a.R;
        r.rows[a.id] = { v, i: r.I, p: v * r.I, vNote: "Series voltage drop (I × R)" };
      });
    }
  } else {
    const act = apps.filter(ok);
    const bads = apps.filter(a => !ok(a));
    r.openCount = bads.length;
    r.breakIds = bads.map(a => a.id);
    apps.forEach(a => {
      if (ok(a)) {
        const i = V / a.R;
        r.rows[a.id] = { v: V, i, p: V * i, vNote: "Full parallel supply voltage across active load" };
      } else {
        r.rows[a.id] = {
          v: a.s === "burnt" ? V : 0,
          vBranch: V,
          i: 0, p: 0,
          vNote: a.s === "burnt" ? "Open filament: supply voltage across open terminals, I = 0 A" : "Switch open: 0 V across disconnected load (supply voltage across open switch)"
        };
      }
    });
    if (act.length > 0) {
      r.Rt = 1 / act.reduce((s, a) => s + 1 / a.R, 0);
      r.I = V / r.Rt;
    } else {
      r.open = true;
    }
  }
  r.P = V * r.I;

  // Compute per-junction incoming & outgoing currents for KCL verification
  const ci = id => r.rows[id].i;
  const eps = 1e-9;
  if (mode === "parallel") {
    const iJB1 = ci("cl") + ci("lf");
    const iJB3 = ci("bl") + ci("bf");
    const iJB4 = ci("rf") + ci("kl");
    const iJB5 = ci("dl");
    const iTV  = ci("tv");
    const iSum = iJB1 + iTV + iJB3 + iJB4 + iJB5;
    r.junctions = {
      MDP: { id:"MDP", room:MDP.room, inConns:["DC Source (+)"], outConns:["Trunk to JB2"], apps:DEF.map(d=>d.id), iIn:r.I, iOut:iSum },
      JB2: { id:"JB2", room:"Living Room", inConns:["Trunk from MDP"], outConns:["JB1 Feeder","TV Branch","JB3 Feeder","JB4 Feeder","JB5 Feeder"], apps:["tv","cl","lf","bl","bf","rf","kl","dl"], iIn:r.I, iOut:iSum },
      JB1: { id:"JB1", room:"Living Room", inConns:["Feeder from JB2"], outConns:["Ceiling Light Branch","Living Room Fan Branch"], apps:["cl","lf"], iIn:iJB1, iOut:ci("cl")+ci("lf") },
      JB3: { id:"JB3", room:"Bedroom",     inConns:["Feeder from JB2"], outConns:["Bedroom Light Branch","Bedroom Fan Branch"], apps:["bl","bf"], iIn:iJB3, iOut:ci("bl")+ci("bf") },
      JB4: { id:"JB4", room:"Kitchen",     inConns:["Feeder from JB2"], outConns:["Refrigerator Branch","Kitchen Light Branch"], apps:["rf","kl"], iIn:iJB4, iOut:ci("rf")+ci("kl") },
      JB5: { id:"JB5", room:"Dining Area", inConns:["Feeder from JB2"], outConns:["Dining Light Branch"], apps:["dl"], iIn:iJB5, iOut:ci("dl") }
    };
  } else {
    const I = r.I;
    r.junctions = {
      MDP: { id:"MDP", room:MDP.room, inConns:["Series Return from RF"], outConns:["Series Feed to JB2"], apps:DEF.map(d=>d.id), iIn:I, iOut:I },
      JB2: { id:"JB2", room:"Living Room", inConns:["Feed from MDP"], outConns:["Series Pass to JB1"], apps:["tv"], iIn:I, iOut:I },
      JB1: { id:"JB1", room:"Living Room", inConns:["Feed from JB2"], outConns:["Series Chain CL→LF→TV"], apps:["cl","lf"], iIn:I, iOut:I },
      JB3: { id:"JB3", room:"Bedroom",     inConns:["Series Feed from TV"], outConns:["Series Chain BL→BF"], apps:["bl","bf"], iIn:I, iOut:I },
      JB5: { id:"JB5", room:"Dining Area", inConns:["Series Feed from BF"], outConns:["Series Chain DL→JB4"], apps:["dl"], iIn:I, iOut:I },
      JB4: { id:"JB4", room:"Kitchen",     inConns:["Series Feed from DL"], outConns:["Series Chain KL→RF→MDP"], apps:["rf","kl"], iIn:I, iOut:I }
    };
  }
  Object.values(r.junctions).forEach(j => {
    j.diff = Math.abs(j.iIn - j.iOut);
    j.ok = j.diff < eps;
  });

  // Global verification flags
  const rs = Object.values(r.rows);
  const sumI = mode === "series" ? r.I : rs.reduce((s, x) => s + x.i, 0);
  const sumP = rs.reduce((s, x) => s + x.p, 0);
  const allJbOk = Object.values(r.junctions).every(j => j.ok);
  r.chk.kcl = Math.abs(sumI - r.I) < eps && allJbOk;
  r.chk.kclDiff = Math.abs(sumI - r.I);
  if (mode === "series") {
    if (r.openCount > 1) {
      r.chk.kvlStatus = "NA";
      r.chk.kvl = true;
      r.chk.kvlDiff = null;
    } else {
      const sumV = rs.reduce((s, x) => s + (x.v || 0), 0);
      r.chk.kvlDiff = Math.abs(sumV - V);
      r.chk.kvl = r.chk.kvlDiff < eps;
      r.chk.kvlStatus = r.chk.kvl ? "VERIFIED" : "ERROR";
    }
  } else {
    const act = apps.filter(ok);
    if (act.length === 0) {
      r.chk.kvlStatus = "NA";
      r.chk.kvl = true;
      r.chk.kvlDiff = null;
    } else {
      const maxD = Math.max(...act.map(a => Math.abs(r.rows[a.id].v - V)));
      r.chk.kvlDiff = maxD;
      r.chk.kvl = maxD < eps;
      r.chk.kvlStatus = r.chk.kvl ? "VERIFIED" : "ERROR";
    }
  }
  r.chk.powDiff = Math.abs(sumP - r.P);
  r.chk.pow = r.chk.powDiff < eps;
  return r;
}

const stat = (a, r) => a.s === "burnt" ? ["BURNED OUT", "BURN"] : a.s === "off" ? ["OFF", "OFF"] : r.i > 0 ? ["ON", "ON"] : ["NO CURRENT", "NC"];

/* ============================================================
   4. WIRING TOPOLOGY GENERATOR (SYNCHRONIZED TO STATE)
   ============================================================ */
function buildWiringTopology(c) {
  const wires = [];
  const ci = id => c.rows[id].i;
  const addW = (w) => wires.push(w);

  if (c.mode === "parallel") {
    // Helper to add a paired Positive (+DC) and Negative (-DC) orthogonal trunk/branch
    const addPair = (idBase, from, to, room, apps, branchLabel, pts, offsetDir) => {
      const curr = apps.reduce((s, id) => s + ci(id), 0);
      const anyFault = apps.length === 1 && ap(apps[0]).s === "burnt";
      const anyOff   = apps.length === 1 && ap(apps[0]).s === "off";
      const cond = anyFault ? "FAULT (Burned Out)" : anyOff ? "OPEN (Switch Off)" : curr > 0 ? "CLOSED (Active)" : "INACTIVE (No Active Loads)";
      const dPos = pts.map((p, idx) => (idx ? "L" : "M") + (p[0] + (offsetDir[0] || 0)) + " " + (p[1] + (offsetDir[1] || 0))).join(" ");
      const dNeg = pts.map((p, idx) => (idx ? "L" : "M") + (p[0] - (offsetDir[0] || 0)) + " " + (p[1] - (offsetDir[1] || 0))).join(" ");
      const vPos = c.V;
      addW({
        id: idBase + "-POS", polarity: "pos", type: "Positive DC Supply (+)",
        from, to, room, apps, branch: branchLabel, v: vPos, i: curr,
        cond, active: curr > 0, openSw: anyOff, fault: anyFault, d: dPos
      });
      addW({
        id: idBase + "-NEG", polarity: "neg", type: "Negative DC Return (−)",
        from: to, to: from, room, apps, branch: branchLabel, v: 0, i: curr,
        cond, active: curr > 0, openSw: anyOff, fault: anyFault, d: dNeg
      });
    };

    // Main Trunk: MDP -> JB2
    addPair("W-TRK-01", "MDP", "JB2", "Living Room", DEF.map(d=>d.id), "Main DC Trunk", [[78,205],[180,205]], [0,-3]);
    // Feeders from JB2
    addPair("W-FDR-JB1", "JB2", "JB1", "Living Room", ["cl","lf"], "Living Room North Feeder", [[180,205],[180,44]], [-3,0]);
    addPair("W-FDR-JB3", "JB2", "JB3", "Bedroom",     ["bl","bf"], "Bedroom Feeder", [[180,205],[320,205],[320,44],[460,44]], [0,-3]);
    addPair("W-FDR-JB4", "JB2", "JB4", "Kitchen",     ["rf","kl"], "Kitchen Feeder", [[180,205],[140,205],[140,228]], [-3,0]);
    addPair("W-FDR-JB5", "JB2", "JB5", "Dining Area", ["dl"],      "Dining Area Feeder", [[180,205],[510,205],[510,228]], [0,3]);

    // Individual Appliance Branches (from Junction Box via Switch to Appliance)
    addPair("W-BR-CL", "JB1", "Ceiling Light",   "Living Room", ["cl"], "Branch 1 (CL)", [[180,44],[115,44],[115,108]], [-3,0]);
    addPair("W-BR-LF", "JB1", "Living Room Fan", "Living Room", ["lf"], "Branch 2 (LF)", [[180,44],[245,44],[245,108]], [3,0]);
    addPair("W-BR-TV", "JB2", "Television",      "Living Room", ["tv"], "Branch 3 (TV)", [[180,205],[144,205],[144,152],[196,152]], [3,0]);
    addPair("W-BR-BL", "JB3", "Bedroom Light",   "Bedroom",     ["bl"], "Branch 4 (BL)", [[460,44],[410,44],[410,108]], [-3,0]);
    addPair("W-BR-BF", "JB3", "Bedroom Fan",     "Bedroom",     ["bf"], "Branch 5 (BF)", [[460,44],[565,44],[565,132]], [3,0]);
    addPair("W-BR-RF", "JB4", "Refrigerator",    "Kitchen",     ["rf"], "Branch 6 (RF)", [[140,228],[92,228],[92,324]], [-3,0]);
    addPair("W-BR-KL", "JB4", "Kitchen Light",   "Kitchen",     ["kl"], "Branch 7 (KL)", [[140,228],[185,228],[185,304]], [3,0]);
    addPair("W-BR-DL", "JB5", "Dining Light",    "Dining Area", ["dl"], "Branch 8 (DL)", [[510,228],[510,318]], [-3,0]);
  } else {
    // Series Mode: ONE continuous clockwise daisy-chain loop through all 8 appliances
    const I = c.I;
    const isClosed = !c.open && I > 0;
    const segs = [
      { id:"W-SER-01", from:"MDP (+)",       to:"JB1 / Ceiling Light", room:"Living Room", apps:["cl"], pts:[[78,200],[180,200],[180,44],[115,44],[115,108]] },
      { id:"W-SER-02", from:"Ceiling Light", to:"Living Room Fan",     room:"Living Room", apps:["cl","lf"], pts:[[115,102],[115,44],[245,44],[245,102]] },
      { id:"W-SER-03", from:"Living Room Fan", to:"Television",        room:"Living Room", apps:["lf","tv"], pts:[[245,108],[245,152],[196,152]] },
      { id:"W-SER-04", from:"Television",    to:"JB3 / Bedroom Light", room:"Bedroom",     apps:["tv","bl"], pts:[[196,152],[320,152],[320,44],[410,44],[410,108]] },
      { id:"W-SER-05", from:"Bedroom Light", to:"Bedroom Fan",         room:"Bedroom",     apps:["bl","bf"], pts:[[410,102],[410,44],[565,44],[565,130]] },
      { id:"W-SER-06", from:"Bedroom Fan",   to:"JB5 / Dining Light",  room:"Dining Area", apps:["bf","dl"], pts:[[565,130],[565,228],[510,228],[510,312]] },
      { id:"W-SER-07", from:"Dining Light",  to:"JB4 / Kitchen Light", room:"Kitchen",     apps:["dl","kl"], pts:[[510,312],[510,368],[185,368],[185,300]] },
      { id:"W-SER-08", from:"Kitchen Light", to:"Refrigerator",        room:"Kitchen",     apps:["kl","rf"], pts:[[185,300],[185,228],[92,228],[92,322]] },
      { id:"W-SER-09", from:"Refrigerator",  to:"MDP (−)",             room:"Kitchen",     apps:["rf"],      pts:[[92,322],[48,322],[48,228]] }
    ];
    segs.forEach((sg, idx) => {
      const targetApp = sg.apps[sg.apps.length - 1];
      const a = ap(targetApp);
      const isFault = a && a.s === "burnt";
      const isOff   = a && a.s === "off";
      const dStr = sg.pts.map((p, i) => (i ? "L" : "M") + p[0] + " " + p[1]).join(" ");
      addW({
        id: sg.id, polarity: idx === segs.length - 1 ? "neg" : "pos",
        type: idx === segs.length - 1 ? "Series Return Conductor (−)" : "Series Loop Conductor",
        from: sg.from, to: sg.to, room: sg.room, apps: sg.apps,
        branch: "Single Series Loop (Segment " + (idx + 1) + "/9)",
        v: isClosed ? c.rows[targetApp].v : null,
        i: I,
        cond: isFault ? "FAULT (Loop Interrupted)" : isOff ? "OPEN (Switch Off)" : isClosed ? "CLOSED (Active Loop)" : "OPEN CIRCUIT (Broken Elsewhere)",
        active: isClosed, openSw: isOff, fault: isFault, d: dStr
      });
    });
  }
  return wires;
}

/* ============================================================
   5. HOUSE VISUALIZATION & 6. PHYSICAL WIRE RENDERING
   ============================================================ */
function ico(d, a, r) {
  const run = r.p > 0;
  const g = run ? Math.max(0.25, Math.min(1, Math.sqrt(r.p / (144 / a.R)))) : 0;
  const bt = a.s === "burnt";
  const burning = bt && Date.now() - (S.bt[a.id] || 0) < 900;
  let h = "";
  if (d.t === "light") {
    h = `<circle r="24" fill="#ffd23f" opacity="${(g * 0.38).toFixed(2)}"/>
         <circle r="11" fill="${run ? "#ffd23f" : bt ? "#2b2b2b" : "#94a3b8"}" fill-opacity="${run ? (0.35 + 0.65 * g).toFixed(2) : 1}" stroke="#475569" stroke-width="2"/>
         <path d="M-4 11h8M-3 14h6" stroke="#475569" stroke-width="1.8"/>`;
  } else if (d.t === "fan") {
    const bl = [0, 120, 240].map(k => `<path transform="rotate(${k})" d="M0 0C-5-9 3-18 0-18 8-15 7-5 0 0Z" fill="${run ? "#1f7bff" : "#94a3b8"}"/>`).join("");
    h = `<circle r="20" fill="var(--pn)" fill-opacity=".6" stroke="#475569" stroke-width="2"/>
         <g class="${run ? "spin" : ""}" style="animation-duration:${(2.2 - 1.8 * g).toFixed(2)}s">${bl}</g>
         <circle r="3" fill="#475569"/>`;
  } else if (d.t === "tv") {
    h = `<rect x="-24" y="-14" width="48" height="28" rx="3" fill="#1e293b" stroke="#475569" stroke-width="2"/>
         <rect x="-20" y="-10" width="40" height="20" fill="#3b82f6" fill-opacity="${run ? (0.3 + 0.7 * g).toFixed(2) : 0.05}"/>
         <path d="M-9 18h18M0 14v4" stroke="#475569" stroke-width="2.5"/>`;
  } else {
    h = `<rect x="-14" y="-22" width="28" height="44" rx="3" fill="${run ? "#dbeafe" : "#e2e8f0"}" stroke="#475569" stroke-width="2"/>
         <path d="M-14 -4h28M-9 -13v6M-9 3v8" stroke="#475569" stroke-width="2"/>
         <circle cx="8" cy="-13" r="3" fill="${run ? "#16a34a" : "#94a3b8"}"/>`;
  }
  if (bt) {
    h += `<path d="M-11 -11 11 11M11 -11 -11 11" stroke="#dc2626" stroke-width="3.5"/>` +
         (burning ? `<circle r="12" class="pop" fill="none" stroke="#dc2626" stroke-width="3"/>` : "");
  }
  return `<g class="${burning ? "burn" : ""}">${h}</g>`;
}

function renderHouseSVG(c, wires, vmode) {
  const sp = `--s:${Math.max(0.28, Math.min(1.5, 0.38 / Math.max(0.03, c.I || 0.03))).toFixed(2)}s`;
  const hlSet = getHighlightSet(c, wires);
  const rm = S.room;
  const modeCls = vmode === "normal" ? "mode-normal" : vmode === "wiring" ? "mode-wiring" : "mode-xray";

  let s = `<svg class="${modeCls}" viewBox="0 0 680 415" role="group" aria-label="House floor plan and DC wiring visualization">`;

  // Technical Blueprint Grid Background
  s += `<defs>
    <pattern id="grid" width="20" height="20" patternUnits="userSpaceOnUse">
      <path d="M20 0L0 0 0 20" fill="none" stroke="var(--bd)" stroke-width="0.5" opacity="0.45"/>
    </pattern>
  </defs>
  <rect width="680" height="415" fill="url(#grid)"/>`;

  // LAYER 1: Architectural House Floor Plan
  s += `<g class="arch-layer">`;
  // Outer structural wall frame
  s += `<rect x="26" y="26" width="628" height="368" fill="none" stroke="var(--wall-str)" stroke-width="4" rx="2"/>`;
  ROOMS.forEach(r => {
    const isSel = rm === r.name;
    const isDim = rm !== "all" && !isSel;
    const cls = "room-rect" + (isSel ? " room-hl" : "") + (isDim ? " room-dim" : "");
    s += `<rect class="${cls}" x="${r.x}" y="${r.y}" width="${r.w}" height="${r.h}" data-a="room" data-rm="${r.name}" style="cursor:pointer"/>`;
    s += `<text x="${r.lx}" y="${r.ly}" font-size="11.5" font-weight="700" opacity="${isDim ? 0.35 : 1}">${r.name.toUpperCase()}</text>`;
  });

  // Architectural Doors connecting every room + Main Entrance + Bathroom fixtures
  s += `<g class="doors-layer">
    <!-- Main Entrance Door (Exterior Left Wall -> Living Room) -->
    <line x1="30" y1="118" x2="30" y2="150" stroke="var(--room-bg)" stroke-width="6"/>
    <line class="door-leaf" x1="30" y1="118" x2="58" y2="132"/>
    <path class="door-arc" d="M58 132 A30 30 0 0 1 30 150"/>
    <text x="16" y="138" font-size="7.5" font-weight="700" text-anchor="middle" transform="rotate(-90 16 138)" style="fill:var(--wa)">ENTRY</text>

    <!-- Door: Living Room <-> Bedroom -->
    <line x1="320" y1="108" x2="320" y2="138" stroke="var(--room-bg)" stroke-width="5"/>
    <line class="door-leaf" x1="320" y1="108" x2="346" y2="122"/>
    <path class="door-arc" d="M346 122 A28 28 0 0 1 320 138"/>

    <!-- Door: Living Room <-> Kitchen -->
    <line x1="96" y1="210" x2="126" y2="210" stroke="var(--room-bg)" stroke-width="5"/>
    <line class="door-leaf" x1="96" y1="210" x2="112" y2="234"/>
    <path class="door-arc" d="M112 234 A28 28 0 0 0 126 210"/>

    <!-- Door: Living Room <-> Bathroom -->
    <line x1="274" y1="210" x2="302" y2="210" stroke="var(--room-bg)" stroke-width="5"/>
    <line class="door-leaf" x1="274" y1="210" x2="288" y2="234"/>
    <path class="door-arc" d="M288 234 A26 26 0 0 0 302 210"/>

    <!-- Door: Bedroom <-> Dining Area -->
    <line x1="418" y1="210" x2="448" y2="210" stroke="var(--room-bg)" stroke-width="5"/>
    <line class="door-leaf" x1="418" y1="210" x2="434" y2="235"/>
    <path class="door-arc" d="M434 235 A28 28 0 0 0 448 210"/>

    <!-- Door: Bathroom <-> Dining Area -->
    <line x1="370" y1="262" x2="370" y2="290" stroke="var(--room-bg)" stroke-width="5"/>
    <line class="door-leaf" x1="370" y1="262" x2="394" y2="276"/>
    <path class="door-arc" d="M394 276 A26 26 0 0 1 370 290"/>

    <!-- Bathroom fixtures (non-electrical) -->
    <g stroke="var(--wall-str)" stroke-width="1.5" fill="none" opacity="0.65">
      <rect x="258" y="330" width="94" height="44" rx="6"/><circle cx="276" cy="352" r="5"/>
      <rect x="282" y="242" width="44" height="20" rx="4"/><circle cx="304" cy="252" r="3.5"/>
    </g>
  </g>
  <text x="305" y="302" font-size="9.5" text-anchor="middle" style="fill:var(--mut)" opacity="${rm !== "all" && rm !== "Bathroom" ? 0.3 : 0.85}">Architectural Only</text>
  <text x="305" y="314" font-size="9" text-anchor="middle" style="fill:var(--mut)" opacity="${rm !== "all" && rm !== "Bathroom" ? 0.3 : 0.85}">(No DC Loads)</text>`;

  // Representative Outlet Symbols (clearly labeled DC Outlet symbol)
  DEF.forEach(d => {
    if (!d.outlet) return;
    const isDim = rm !== "all" && rm !== d.room;
    s += `<g transform="translate(${d.outlet.x} ${d.outlet.y})" opacity="${isDim ? 0.25 : 0.9}">
      <rect x="-7" y="-7" width="14" height="14" rx="2" fill="var(--pn)" stroke="var(--mut)" stroke-width="1.4"/>
      <circle cx="-2.5" cy="0" r="1.4" fill="var(--ac)"/><circle cx="2.5" cy="0" r="1.4" fill="var(--wire-neg)"/>
      <title>Representative DC Outlet for ${d.n}</title>
    </g>`;
  });
  s += `</g>`;

  // LAYER 2: Physical Hidden Wiring Pathways
  s += `<g class="wire-layer">`;
  wires.forEach(w => {
    const isHl = hlSet.wires.has(w.id);
    const isDim = (rm !== "all" && w.room !== rm && !w.apps.some(id => df(id).room === rm)) || (hlSet.active && !isHl && S.insp.type === "wire");
    let cls = "wire" + (w.polarity === "neg" ? " wire-neg" : "");
    if (w.fault) cls += " fault";
    else if (w.openSw) cls += " open-sw";
    else if (w.active) cls += " live";
    if (isHl) cls += " hl-wire";
    if (isDim) cls += " wire-dim";

    // Invisible wide hit target for easy clicking/touching
    s += `<path class="wire-hit" d="${w.d}" fill="none" stroke="transparent" stroke-width="14" data-a="selWire" data-id="${w.id}"><title>${w.id}: ${w.type} (${fi(w.i)} A) — Click to inspect</title></path>`;
    s += `<path class="${cls}" d="${w.d}" pointer-events="none"/>`;
    if (w.active && S.run) {
      s += `<path class="flow-ov ${w.polarity === "neg" ? "neg" : ""}" style="${sp}" d="${w.d}"/>`;
    }
  });

  // Visible Inline Resistor Symbols along each appliance wire branch
  DEF.forEach(d => {
    const a = ap(d.id), r = c.rows[d.id];
    const isDim = rm !== "all" && rm !== d.room;
    const isSel = S.sel === d.id && S.insp.type === "app";
    const rCol = a.s === "burnt" ? "var(--er)" : a.s === "off" ? "var(--wa)" : r.i > 0 ? "var(--ac)" : "var(--wire)";
    const rx = d.res.x, ry = d.res.y;
    if (d.res.o === "h") {
      s += `<g class="res-el" data-a="sel" data-id="${d.id}" opacity="${isDim ? 0.25 : 1}">
        <rect class="res-bg" x="${rx - 15}" y="${ry - 7}" width="30" height="14" rx="2" stroke="${isSel ? "var(--ac)" : "var(--bd)"}" stroke-width="${isSel ? 1.8 : 1}"/>
        <path class="res-zig" stroke="${rCol}" d="M${rx - 13} ${ry} l3 -4 l4 8 l4 -8 l4 8 l4 -8 l4 8 l3 -4"/>
        <text x="${rx}" y="${ry - 9}" font-size="8" font-weight="700" text-anchor="middle" style="fill:${rCol}">${a.R}Ω</text>
        <title>Resistor for ${d.n}: ${a.R} Ω (${fi(r.i)} A) — Click to inspect/adjust</title>
      </g>`;
    } else {
      s += `<g class="res-el" data-a="sel" data-id="${d.id}" opacity="${isDim ? 0.25 : 1}">
        <rect class="res-bg" x="${rx - 7}" y="${ry - 14}" width="14" height="28" rx="2" stroke="${isSel ? "var(--ac)" : "var(--bd)"}" stroke-width="${isSel ? 1.8 : 1}"/>
        <path class="res-zig" stroke="${rCol}" d="M${rx} ${ry - 12} l-4 3 l8 4 l-8 4 l8 4 l-8 4 l8 3 l-4 2"/>
        <text x="${rx + 10}" y="${ry + 3}" font-size="8" font-weight="700" text-anchor="start" style="fill:${rCol}">${a.R}Ω</text>
        <title>Resistor for ${d.n}: ${a.R} Ω (${fi(r.i)} A) — Click to inspect/adjust</title>
      </g>`;
    }
  });
  s += `</g>`;

  // Main Power Supply / Distribution Panel (MDP)
  const mdpSel = S.insp.type === "mdp" || hlSet.mdp;
  const mdpStatusCol = c.open ? "var(--er)" : "var(--ok)";
  s += `<g class="mdp-el" data-a="selMdp" tabindex="0" role="button" aria-label="Main Power Supply, ${c.V} V DC, ${fi(c.I)} A">
    <rect x="14" y="172" width="64" height="66" rx="5" fill="var(--nv)" stroke="${mdpSel ? "var(--ac)" : "#60a5fa"}" stroke-width="${mdpSel ? 3 : 2}"/>
    <rect x="14" y="172" width="64" height="15" rx="4" fill="#1d4ed8"/>
    <text x="46" y="182.5" font-size="7.4" font-weight="800" text-anchor="middle" style="fill:#fff;letter-spacing:.35px">MAIN POWER</text>
    <circle cx="70" cy="195" r="3" fill="${mdpStatusCol}"/>
    <path d="M33 196h22M38 201h12" stroke="#ffd23f" stroke-width="2.2" stroke-linecap="round"/>
    <text x="46" y="214" font-size="8.8" font-weight="700" text-anchor="middle" style="fill:#fff">${c.V}V DC</text>
    <text x="46" y="223" font-size="7.5" text-anchor="middle" style="fill:#93c5fd">${fi(c.I)} A</text>
    <circle cx="30" cy="231" r="3.6" fill="#3b82f6"/><text x="30" y="233.5" font-size="7.2" font-weight="700" text-anchor="middle" style="fill:#fff">+</text>
    <circle cx="62" cy="231" r="3.6" fill="#64748b"/><text x="62" y="233.5" font-size="7.2" font-weight="700" text-anchor="middle" style="fill:#fff">−</text>
    <title>Main Power Supply / MDP (${c.V} V DC, I = ${fi(c.I)} A, P = ${fx(c.P, 2)} W) — Click to inspect</title>
  </g>`;

  // Interactive Junction Boxes (JB1–JB5)
  JBS.forEach(j => {
    const jData = c.junctions[j.id];
    const isSel = S.insp.type === "jb" && S.insp.id === j.id;
    const isHl = hlSet.jbs.has(j.id);
    const isDim = rm !== "all" && rm !== j.room;
    s += `<g class="jb ${isSel ? "sel" : ""} ${isHl ? "hl" : ""}" data-a="selJb" data-id="${j.id}" tabindex="0" role="button" aria-label="${j.name}, ${fi(jData.iIn)} A" opacity="${isDim ? 0.3 : 1}">
      <rect class="jb-box" x="${j.x - 14}" y="${j.y - 9}" width="28" height="18" rx="3"/>
      <text x="${j.x}" y="${j.y + 3}" font-size="8.5" font-weight="700" text-anchor="middle">${j.id}</text>
      <circle cx="${j.x + 11}" cy="${j.y - 6}" r="2.3" fill="${jData.ok ? "var(--ok)" : "var(--er)"}"/>
      <title>${j.name} (${j.room}): In ${fi(jData.iIn)} A = Out ${fi(jData.iOut)} A — Click to inspect</title>
    </g>`;
  });

  // Interactive Wall Switches (visible & clickable directly on the floor plan)
  DEF.forEach(d => {
    const a = ap(d.id);
    const isDim = rm !== "all" && rm !== d.room;
    const isOpen = a.s !== "on";
    const swCol = a.s === "burnt" ? "var(--er)" : a.s === "off" ? "var(--wa)" : "var(--ok)";
    const swBg  = a.s === "burnt" ? "var(--erbg)" : a.s === "off" ? "var(--wabg)" : "var(--okbg)";
    s += `<g class="sw-el" data-a="tog" data-id="${d.id}" tabindex="0" role="button" aria-label="${d.sw.lbl} Switch for ${d.n}, currently ${a.s}" opacity="${isDim ? 0.28 : 1}">
      <rect x="${d.sw.x - 13}" y="${d.sw.y - 9}" width="26" height="18" rx="3" fill="${swBg}" stroke="${swCol}" stroke-width="1.8"/>
      <circle cx="${d.sw.x - 6}" cy="${d.sw.y + 1}" r="1.8" fill="${swCol}"/>
      <circle cx="${d.sw.x + 6}" cy="${d.sw.y + 1}" r="1.8" fill="${swCol}"/>
      <line x1="${d.sw.x - 6}" y1="${d.sw.y + 1}" x2="${d.sw.x + 6}" y2="${isOpen ? d.sw.y - 4.5 : d.sw.y + 1}" stroke="${swCol}" stroke-width="2.1" stroke-linecap="round"/>
      <text x="${d.sw.sd === "l" ? d.sw.x - 16 : d.sw.x + 16}" y="${d.sw.y + 3}" font-size="8" font-weight="700" text-anchor="${d.sw.sd === "l" ? "end" : "start"}" style="fill:${swCol}">${d.sw.lbl}</text>
      <title>${d.sw.lbl} — Wall Switch for ${d.n} (${a.s.toUpperCase()}) — Click to toggle ON/OFF</title>
    </g>`;
  });

  // Appliances (Layer 1 + Interactive Status)
  DEF.forEach(d => {
    const a = ap(d.id);
    const r = c.rows[d.id];
    const [t, k] = stat(a, r);
    const col = k === "ON" ? "var(--ok)" : k === "BURN" ? "var(--er)" : k === "NC" ? "var(--wa)" : "var(--mut)";
    const isSel = S.sel === d.id && S.insp.type === "app";
    const isDim = rm !== "all" && rm !== d.room;
    s += `<g class="ap ${isSel ? "sel" : ""}" data-a="sel" data-id="${d.id}" tabindex="0" role="button" aria-label="${d.n}, ${t}" transform="translate(${d.x} ${d.y})" opacity="${isDim ? 0.3 : 1}">
      <rect class="ring" x="-34" y="-28" width="68" height="82" rx="7"/>
      ${ico(d, a, r)}
      <text y="34" font-size="9.5" font-weight="600" text-anchor="middle">${d.n}</text>
      <text y="45" font-size="9" font-weight="700" text-anchor="middle" style="fill:${col}">${t} · ${fi(r.i)}A</text>
    </g>`;
  });

  s += `</svg>`;
  return s;
}

/* ============================================================
   7. CONVENTIONAL CIRCUIT DIAGRAM RENDERING (SELECTABLE)
   ============================================================ */
function renderDiagramSVG(c) {
  const run = !c.open && S.run;
  const sp = `--s:${Math.max(0.3, Math.min(1.5, 0.38 / Math.max(0.03, c.I || 0.03))).toFixed(2)}s`;
  const hlSet = getHighlightSet(c, buildWiringTopology(c));

  const swMark = (x, y, a) => a.s === "burnt"
    ? `<path d="M${x - 7} ${y - 7}l14 14M${x + 7} ${y - 7}l-14 14" stroke="var(--er)" stroke-width="2.8"/>`
    : a.s === "off"
    ? `<line x1="${x - 8}" y1="${y}" x2="${x + 6}" y2="${y - 8}" stroke="var(--wa)" stroke-width="2.8"/>`
    : `<line x1="${x - 8}" y1="${y}" x2="${x + 8}" y2="${y}" stroke="var(--ok)" stroke-width="2.4"/>`;

  if (c.mode === "series") {
    let s = `<svg viewBox="0 0 780 250" role="img" aria-label="Series circuit diagram">
      <path class="wire ${run ? "live flow" : c.open ? "open-sw" : ""}" style="${sp}" d="M44 106V46H740V196H44V136"/>
      <path d="M28 106h32" stroke="var(--ink)" stroke-width="4"/>
      <path d="M35 121h18" stroke="var(--ink)" stroke-width="4"/>
      <text x="64" y="102" font-size="14" font-weight="700" style="fill:var(--ac)">+</text>
      <text x="64" y="135" font-size="16" font-weight="700">−</text>
      <text x="12" y="226" font-size="11.5" font-weight="600">${c.V} V DC Source</text>
      <text x="12" y="241" font-size="10.5" style="fill:var(--mut)">I_total = ${fi(c.I)} A · R_total = ${fx(c.Rt, 1)}${c.Rt == null ? "" : " Ω"}</text>`;

    DEF.forEach((d, i) => {
      const a = ap(d.id), r = c.rows[d.id], x = 114 + i * 82;
      const isSel = hlSet.apps.has(d.id);
      const isDim = S.room !== "all" && d.room !== S.room;
      const strokeCol = a.s === "burnt" ? "var(--er)" : a.s === "off" ? "var(--wa)" : isSel ? "var(--ac)" : "var(--wall-str)";
      const words = d.n.split(" ");
      s += `<g class="diag-node ${isSel ? "sel" : ""}" data-a="sel" data-id="${d.id}" tabindex="0" role="button" aria-label="${d.n} in series diagram" opacity="${isDim ? 0.3 : 1}">
        <rect class="comp-box" x="${x - 32}" y="30" width="64" height="32" rx="4" fill="var(--pn)" stroke="${strokeCol}" stroke-width="${isSel ? 3 : 2}"/>
        <text x="${x}" y="44" font-size="10.5" font-weight="700" text-anchor="middle">${a.R} Ω</text>
        <text x="${x}" y="57" font-size="9" text-anchor="middle" style="fill:var(--mut)">${r.v == null ? "N/A" : fx(r.v, 2) + " V"}</text>
        <g transform="translate(${x}, 74)">${swMark(0, 0, a)}</g>
        <text x="${x}" y="94" font-size="9.5" font-weight="600" text-anchor="middle">${words[0]}</text>
        ${words[1] ? `<text x="${x}" y="105" font-size="9" text-anchor="middle">${words.slice(1).join(" ")}</text>` : ""}
        <text x="${x}" y="121" font-size="9.5" text-anchor="middle" style="fill:var(--ac)">${fi(r.i)} A</text>
        <title>${d.n} (${d.room}): R=${a.R} Ω, V=${fx(r.v, 2)} V, I=${fi(r.i)} A — Click to highlight wiring</title>
      </g>`;
    });

    s += `<text x="430" y="226" font-size="12" text-anchor="middle" font-weight="700" style="fill:${c.open ? "var(--er)" : "var(--ok)"}">${c.open ? "OPEN SERIES LOOP — Current = 0 A everywhere" : "CLOSED SERIES LOOP — Equal current (" + fi(c.I) + " A) through all 8 loads"}</text></svg>`;
    return s;
  }

  // Parallel Circuit Diagram
  const n = DEF.length, yb = 48 + n * 38 + 30, bx = 390;
  let s = `<svg viewBox="0 0 780 ${yb + 46}" role="img" aria-label="Parallel circuit diagram">
    <text x="76" y="22" font-size="12" font-weight="700" text-anchor="middle" style="fill:var(--ac)">+ DC Rail (${c.V} V)</text>
    <text x="704" y="22" font-size="12" font-weight="700" text-anchor="middle">− DC Return Rail (0 V)</text>
    <path class="wire ${run && c.I > 0 ? "live flow" : ""}" style="${sp}" d="M${bx - 12} ${yb}H76V42"/>
    <path class="wire wire-neg ${run && c.I > 0 ? "live flow" : ""}" style="${sp}" d="M704 42V${yb}H${bx + 12}"/>
    <path d="M${bx - 12} ${yb - 15}v30" stroke="var(--ink)" stroke-width="4"/>
    <path d="M${bx + 12} ${yb - 9}v18" stroke="var(--ink)" stroke-width="4"/>
    <text x="${bx - 24}" y="${yb - 14}" font-size="13" font-weight="700" style="fill:var(--ac)">+</text>
    <text x="${bx + 20}" y="${yb - 14}" font-size="14" font-weight="700">−</text>
    <text x="${bx}" y="${yb + 32}" font-size="11.5" font-weight="700" text-anchor="middle">${c.V} V DC Source · I_total = ${fi(c.I)} A · P_total = ${fx(c.P, 2)} W</text>`;

  DEF.forEach((d, i) => {
    const a = ap(d.id), r = c.rows[d.id], y = 42 + i * 38;
    const on = run && r.i > 0;
    const isSel = hlSet.apps.has(d.id);
    const isDim = S.room !== "all" && d.room !== S.room;
    const brCls = a.s === "burnt" ? "fault" : a.s === "off" ? "open-sw" : on ? "live flow" : "";
    const strokeCol = a.s === "burnt" ? "var(--er)" : a.s === "off" ? "var(--wa)" : isSel ? "var(--ac)" : "var(--wall-str)";
    s += `<g class="diag-node ${isSel ? "sel" : ""}" data-a="sel" data-id="${d.id}" tabindex="0" role="button" aria-label="${d.n} parallel branch" opacity="${isDim ? 0.3 : 1}">
      <circle cx="76" cy="${y}" r="3.5" fill="${on ? "var(--ac)" : "var(--wire)"}"/>
      <circle cx="704" cy="${y}" r="3.5" fill="${on ? "var(--wire-neg)" : "var(--wire)"}"/>
      <path class="wire ${brCls} ${isSel ? "hl-wire" : ""}" style="${sp}" d="M76 ${y}H264"/>
      <path class="wire ${brCls} ${isSel ? "hl-wire" : ""}" style="${sp}" d="M294 ${y}H332"/>
      <path class="wire wire-neg ${brCls} ${isSel ? "hl-wire" : ""}" style="${sp}" d="M510 ${y}H704"/>
      <g transform="translate(279, ${y})">${swMark(0, 0, a)}</g>
      <rect class="comp-box" x="332" y="${y - 14}" width="178" height="28" rx="4" fill="var(--pn)" stroke="${strokeCol}" stroke-width="${isSel ? 3 : 2}"/>
      <text x="421" y="${y + 4}" font-size="11" font-weight="600" text-anchor="middle">${d.n} · ${a.R} Ω</text>
      <text x="66" y="${y + 4}" font-size="10" font-weight="600" text-anchor="end" style="fill:${on ? "var(--ac)" : "var(--mut)"}">${fi(r.i)} A</text>
      <text x="714" y="${y + 4}" font-size="10" text-anchor="start" style="fill:var(--mut)">${fx(r.p, 1)} W</text>
      <title>${d.n} (${d.room}): Branch ${i + 1}, V=${fx(r.v, 2)} V, I=${fi(r.i)} A, P=${fx(r.p, 2)} W — Click to highlight wiring</title>
    </g>`;
  });
  return s + `</svg>`;
}

/* ============================================================
   8. SYNCHRONIZED HIGHLIGHTING & 9. CURRENT FLOW ANIMATION
   ============================================================ */
function getHighlightSet(c, wires) {
  const apps = new Set(), jbs = new Set(), wireIds = new Set();
  let mdp = false;
  if (S.insp.type === "app") {
    const id = S.insp.id;
    const d = df(id);
    apps.add(id);
    mdp = true;
    if (d) {
      jbs.add(d.jb);
      if (c.mode === "parallel") jbs.add("JB2");
      wires.forEach(w => {
        if (w.apps.includes(id)) wireIds.add(w.id);
      });
    }
  } else if (S.insp.type === "wire") {
    const w = wires.find(x => x.id === S.insp.id);
    if (w) {
      wireIds.add(w.id);
      w.apps.forEach(id => apps.add(id));
      if (w.from === "MDP" || w.to === "MDP" || w.from.startsWith("MDP") || w.to.startsWith("MDP")) mdp = true;
      JBS.forEach(j => { if (w.from.includes(j.id) || w.to.includes(j.id)) jbs.add(j.id); });
    }
  } else if (S.insp.type === "jb") {
    jbs.add(S.insp.id);
    const j = jbById(S.insp.id);
    if (j) j.apps.forEach(id => apps.add(id));
    wires.forEach(w => {
      if (w.from.includes(S.insp.id) || w.to.includes(S.insp.id)) wireIds.add(w.id);
    });
  } else if (S.insp.type === "mdp") {
    mdp = true;
    wires.forEach(w => wireIds.add(w.id));
    DEF.forEach(d => apps.add(d.id));
  }
  return { active: true, apps, jbs, wires: wireIds, mdp };
}

/* ============================================================
   10. INTERACTIVE INSPECTION PANEL
   ============================================================ */
function renderInspector(c, wires) {
  const badge = $("#inspType"), body = $("#inspBody"), appCtrl = $("#appControls");
  if (S.insp.type === "app") {
    const d = df(S.insp.id), a = ap(S.insp.id), r = c.rows[S.insp.id];
    const [t, k] = stat(a, r), idx = DEF.indexOf(d) + 1;
    $("#dn").textContent = d.n;
    $("#dr").textContent = d.room + " · Junction " + d.jb;
    badge.textContent = "APPLIANCE"; badge.className = "b " + k;
    const route = c.mode === "parallel"
      ? `MDP (+) → JB2 → ${d.jb === "JB2" ? "" : d.jb + " → "}SW-${d.id.toUpperCase()} → ${d.n} → MDP (−)`
      : `MDP (+) → Series Loop (Pos ${idx}/8) → SW-${d.id.toUpperCase()} → ${d.n} → MDP (−)`;
    body.innerHTML = `
      <div style="display:flex;gap:10px;align-items:center;margin-top:4px">
        <svg viewBox="-36 -30 72 72" width="76" aria-hidden="true">${ico(d, a, r)}</svg>
        <div style="flex:1">
          <table>
            <tr><td>Status</td><td><span class="b ${k}">${t}</span></td></tr>
            <tr><td>Voltage</td><td><b>${r.v == null ? "N/A" : fx(r.v, 2) + " V"}</b></td></tr>
            <tr><td>Current</td><td><b>${fi(r.i)} A</b></td></tr>
            <tr><td>Resistance</td><td><b>${a.R} Ω</b></td></tr>
            <tr><td>Power</td><td><b>${fx(r.p, 2)} W</b></td></tr>
          </table>
        </div>
      </div>
      <div class="mut" style="margin-top:6px"><b>Physical Route:</b> ${route}</div>
      <div class="mut"><b>Circuit Position:</b> ${c.mode === "series" ? "Series position " + idx + " of 8" : "Parallel branch " + idx + " of 8"} · ${r.vNote}</div>`;
    appCtrl.style.display = "block";
    const rs = $("#drs");
    if (document.activeElement !== rs) rs.value = a.R;
    $("#dro").textContent = a.R;
    $("#bOn").disabled = a.s !== "off";
    $("#bOff").disabled = a.s !== "on";
    $("#bBurn").disabled = a.s === "burnt";
    $("#bRep").disabled = !(a.s === "burnt" || a.R !== d.R);
  } else if (S.insp.type === "wire") {
    const w = wires.find(x => x.id === S.insp.id) || wires[0];
    $("#dn").textContent = w.id;
    $("#dr").textContent = w.type + " · " + w.room;
    const wk = w.fault ? "BURN" : w.openSw ? "NC" : w.active ? "ON" : "OFF";
    badge.textContent = "CONDUCTOR"; badge.className = "b " + wk;
    body.innerHTML = `<table>
      <tr><td>Wire ID</td><td><b>${w.id}</b></td></tr>
      <tr><td>Conductor</td><td>${w.type}</td></tr>
      <tr><td>Route</td><td>${esc(w.from)} → ${esc(w.to)}</td></tr>
      <tr><td>Room</td><td>${w.room}</td></tr>
      <tr><td>Appliances</td><td>${w.apps.map(id => df(id).n).join(", ")}</td></tr>
      <tr><td>Configuration</td><td>${c.mode.toUpperCase()} · ${w.branch}</td></tr>
      <tr><td>Voltage</td><td>${w.v == null ? "N/A (Open)" : fx(w.v, 2) + " V"}</td></tr>
      <tr><td>Current</td><td><b>${fi(w.i)} A</b></td></tr>
      <tr><td>Condition</td><td><span class="b ${wk}">${w.cond}</span></td></tr>
      <tr><td>Flow Status</td><td>${w.active && S.run ? "Active conventional flow (+ → −)" : w.active ? "Paused" : "No current flow"}</td></tr>
    </table>`;
    appCtrl.style.display = "none";
  } else if (S.insp.type === "jb") {
    const j = c.junctions[S.insp.id];
    $("#dn").textContent = "Junction Box " + j.id;
    $("#dr").textContent = j.room + " · Distribution Node";
    badge.textContent = j.ok ? "KCL VERIFIED" : "KCL ERROR";
    badge.className = "b " + (j.ok ? "VERIFIED" : "ERROR");
    body.innerHTML = `<table>
      <tr><td>Junction ID</td><td><b>${j.id}</b></td></tr>
      <tr><td>Connections</td><td>${j.inConns.length + j.outConns.length} (${j.inConns.length} in / ${j.outConns.length} out)</td></tr>
      <tr><td>Incoming</td><td>${j.inConns.join(", ")}</td></tr>
      <tr><td>Outgoing</td><td>${j.outConns.join(", ")}</td></tr>
      <tr><td>Appliances</td><td>${j.apps.map(id => df(id).n).join(", ")}</td></tr>
      <tr><td>Incoming I</td><td><b>${fi(j.iIn)} A</b></td></tr>
      <tr><td>Outgoing I</td><td><b>${fi(j.iOut)} A</b></td></tr>
      <tr><td>KCL Check</td><td><span class="b ${j.ok ? "VERIFIED" : "ERROR"}">${j.ok ? "VERIFIED (Δ = 0 A)" : "DISCREPANCY"}</span></td></tr>
    </table>
    <div class="mut" style="margin-top:6px">A junction point allows electrical connections to branch toward different components while conserving total current.</div>`;
    appCtrl.style.display = "none";
  } else {
    const j = c.junctions.MDP;
    $("#dn").textContent = MDP.name;
    $("#dr").textContent = MDP.room;
    badge.textContent = c.open ? "OPEN" : "ACTIVE";
    badge.className = "b " + (c.open ? "NC" : "ON");
    body.innerHTML = `<table>
      <tr><td>DC Source</td><td><b>${c.V} V DC</b> (+ Blue / − Dark Gray)</td></tr>
      <tr><td>Topology</td><td>${c.mode.toUpperCase()} Wiring</td></tr>
      <tr><td>Total Resistance</td><td>${c.Rt == null ? "Open (∞)" : fx(c.Rt, 2) + " Ω"}</td></tr>
      <tr><td>Main Current</td><td><b>${fi(c.I)} A</b></td></tr>
      <tr><td>Source Power</td><td><b>${fx(c.P, 2)} W</b></td></tr>
      <tr><td>KCL at MDP</td><td><span class="b ${j.ok ? "VERIFIED" : "ERROR"}">${j.ok ? "VERIFIED" : "ERROR"}</span></td></tr>
    </table>`;
    appCtrl.style.display = "none";
  }
}

/* ============================================================
   11. ROOM INSPECTION PANEL
   ============================================================ */
function renderRoomPanel(c) {
  const card = $("#roomCard");
  $("#btnFullHouse").style.display = S.room === "all" ? "none" : "inline-block";
  document.querySelectorAll("#roomBar .pill").forEach(b => b.classList.toggle("on", b.dataset.rm === S.room));
  if (S.room === "all") { card.style.display = "none"; return; }
  card.style.display = "block";
  $("#rmTitle").textContent = "Room Inspection: " + S.room;
  const rApps = DEF.filter(d => d.room === S.room);
  const rJbs = JBS.filter(j => j.room === S.room);
  if (rApps.length === 0) {
    $("#rmBody").innerHTML = `<p class="mut" style="margin:0"><b>${S.room}</b> is shown for architectural completeness. No simulated DC appliances or electrical loads are assigned to this room in the current model.</p>`;
    return;
  }
  const rI = c.mode === "parallel" ? rApps.reduce((s, d) => s + c.rows[d.id].i, 0) : c.I;
  const rP = rApps.reduce((s, d) => s + c.rows[d.id].p, 0);
  const outlets = rApps.filter(d => d.outlet).length;
  $("#rmBody").innerHTML = `
    <div class="tiles" style="margin-bottom:8px">
      <div class="tile"><span>Appliances</span><b>${rApps.length}</b></div>
      <div class="tile"><span>Junction Boxes</span><b>${rJbs.map(j => j.id).join(", ")}</b></div>
      <div class="tile"><span>Room Current</span><b>${fi(rI)} A</b></div>
      <div class="tile"><span>Room Power</span><b>${fx(rP, 2)} W</b></div>
    </div>
    <div class="tw"><table>
      <tr><th>Appliance</th><th>Status</th><th>V</th><th>I</th><th>P</th></tr>
      ${rApps.map(d => {
        const a = ap(d.id), r = c.rows[d.id], [t, k] = stat(a, r);
        return `<tr><td><button class="sm" data-a="sel" data-id="${d.id}">${d.n}</button></td><td><span class="b ${k}">${t}</span></td><td>${r.v == null ? "N/A" : fx(r.v, 2) + " V"}</td><td>${fi(r.i)} A</td><td>${fx(r.p, 2)} W</td></tr>`;
      }).join("")}
    </table></div>
    <div class="mut" style="margin-top:6px">Switches: ${rApps.length} · Representative Outlets: ${outlets}</div>`;
}

/* ============================================================
   12. MATHEMATICAL VERIFICATION ENGINE & PANEL
   ============================================================ */
function buildVerificationChecks(c) {
  const list = S.apps, act = list.filter(a => a.s === "on"), V = c.V;
  const checks = [];

  // 1. Equivalent Resistance
  if (c.mode === "series") {
    if (c.open) {
      checks.push({
        title: "Total Resistance (Series)",
        status: "NA",
        body: `Formula: R_total = R1 + R2 + ... + R8\nCondition: Open circuit (${c.openCount} open component${c.openCount > 1 ? "s" : ""})\nResult: R_total = ∞ (Open Circuit)\nVerification: NOT APPLICABLE (path interrupted)`
      });
    } else {
      checks.push({
        title: "Total Resistance (Series)",
        status: "VERIFIED",
        body: `Formula: R_total = Σ R_n\nValues: ${list.map(a => a.R).join(" + ")}\nResult: R_total = ${fx(c.Rt, 2)} Ω`
      });
    }
  } else {
    if (act.length === 0) {
      checks.push({
        title: "Total Resistance (Parallel)",
        status: "NA",
        body: `Formula: 1/R_total = Σ (1/R_active)\nCondition: All parallel branches open\nResult: R_total = ∞ (Open Circuit)`
      });
    } else {
      const sumInv = act.reduce((s, a) => s + 1 / a.R, 0);
      checks.push({
        title: "Total Resistance (Parallel)",
        status: "VERIFIED",
        body: `Formula: 1/R_total = Σ (1/R_active)\nSub: ${act.map(a => "1/" + a.R).join(" + ")} = ${fx(sumInv, 4)} S\nResult: R_total = 1 / ${fx(sumInv, 4)} = ${fx(c.Rt, 2)} Ω`
      });
    }
  }

  // 2. Ohm's Law (Total Current)
  if (c.open || c.Rt == null) {
    checks.push({
      title: "Ohm's Law (Total Current)",
      status: "VERIFIED",
      body: `Formula: I_total = V / R_total\nSub: I_total = ${V} V / ∞ (Open Circuit)\nResult: I_total = 0.000 A`
    });
  } else {
    const calcI = V / c.Rt;
    const ok = Math.abs(calcI - c.I) < 1e-9;
    checks.push({
      title: "Ohm's Law (Total Current)",
      status: ok ? "VERIFIED" : "ERROR",
      body: `Formula: I_total = V / R_total\nSub: I_total = ${V} V / ${fx(c.Rt, 2)} Ω\nResult: I_total = ${fi(c.I)} A (Δ = ${fx(Math.abs(calcI - c.I), 6)} A)`
    });
  }

  // 3. Kirchhoff's Current Law (KCL)
  const jbFails = Object.values(c.junctions).filter(j => !j.ok);
  const branchSum = c.mode === "parallel" ? DEF.reduce((s, d) => s + c.rows[d.id].i, 0) : c.I;
  checks.push({
    title: "Kirchhoff's Current Law (KCL)",
    status: c.chk.kcl ? "VERIFIED" : "ERROR",
    body: c.mode === "parallel"
      ? `Formula: I_total = Σ I_branch (and Σ I_in = Σ I_out at all 6 nodes)\nSub: ${act.length ? act.map(a => fi(c.rows[a.id].i)).join(" + ") : "0"} = ${fi(branchSum)} A\nSource I = ${fi(c.I)} A · Discrepancy = ${fx(c.chk.kclDiff, 6)} A\nJunctions Verified: ${6 - jbFails.length}/6`
      : `Formula: I_in = I_out at every node in single series loop\nLoop Current: ${fi(c.I)} A at all 6 junctions\nDiscrepancy = 0.000000 A · Junctions Verified: 6/6`
  });

  // 4. Kirchhoff's Voltage Law (KVL)
  if (c.mode === "series") {
    if (c.openCount > 1) {
      checks.push({
        title: "Kirchhoff's Voltage Law (KVL)",
        status: "NA",
        body: `Formula: V_source − Σ V_drops = 0\nCondition: ${c.openCount} open components create floating segment(s)\nNote: Σ V_open_gaps = ${V} V, but individual gap voltages are indeterminate in an ideal circuit.`
      });
    } else {
      const sumV = DEF.reduce((s, d) => s + (c.rows[d.id].v || 0), 0);
      checks.push({
        title: "Kirchhoff's Voltage Law (KVL)",
        status: c.chk.kvlStatus,
        body: `Formula: V_source − Σ V_n = 0\nSub: ${V} V − (${DEF.map(d => fx(c.rows[d.id].v, 2)).join(" + ")}) V\nSum = ${fx(sumV, 2)} V · Difference = ${fx(c.chk.kvlDiff, 6)} V`
      });
    }
  } else {
    if (act.length === 0) {
      checks.push({
        title: "Kirchhoff's Voltage Law (KVL)",
        status: "NA",
        body: `Formula: V_branch = V_source across every closed loop\nCondition: No closed parallel branches currently active.`
      });
    } else {
      checks.push({
        title: "Kirchhoff's Voltage Law (KVL)",
        status: c.chk.kvlStatus,
        body: `Formula: V_source − V_branch = 0 for all ${act.length} active branch(es)\nSub: ${V} V − ${V} V = 0.00 V\nMax Loop Discrepancy = ${fx(c.chk.kvlDiff, 6)} V`
      });
    }
  }

  // 5. Power Conservation
  const sumP = DEF.reduce((s, d) => s + c.rows[d.id].p, 0);
  checks.push({
    title: "Power Conservation",
    status: c.chk.pow ? "VERIFIED" : "ERROR",
    body: `Formula: P_source = V × I_total = Σ P_appliance\nSource Power: ${V} V × ${fi(c.I)} A = ${fx(c.P, 2)} W\nSum of Appliances: ${fx(sumP, 2)} W\nDifference = ${fx(c.chk.powDiff, 6)} W`
  });

  // 6. Selected Appliance 3-Way Power Identity
  const selA = ap(S.sel), selR = c.rows[S.sel], selD = df(S.sel);
  const pVI = (selR.v || 0) * selR.i;
  const pI2R = selR.i * selR.i * selA.R;
  const isClosedLoad = selA.s === "on" && !c.open;
  const pV2R = isClosedLoad ? ((selR.v * selR.v) / selA.R) : 0;
  const pOk = Math.abs(pVI - pI2R) < 1e-9 && Math.abs(pVI - pV2R) < 1e-9;
  checks.push({
    title: `Power Equations (${selD.n})`,
    status: pOk ? "VERIFIED" : "ERROR",
    body: `P = V × I = ${selR.v == null ? "0" : fx(selR.v, 2)} × ${fi(selR.i)} = ${fx(pVI, 2)} W\nP = I² × R = ${fi(selR.i)}² × ${selA.R} = ${fx(pI2R, 2)} W\nP = V² / R_eff = ${isClosedLoad ? fx(selR.v, 2) + "² / " + selA.R : "0 (open path)"} = ${fx(pV2R, 2)} W`
  });

  return checks;
}

/* ============================================================
   13. DASHBOARD & MAIN RENDERING
   ============================================================ */
function renderVisualStage(c, wires) {
  const stage = $("#visStage"), sub = $("#visSub");
  document.querySelectorAll("#viewModes .pill").forEach(b => b.classList.toggle("on", b.dataset.vm === S.vmode));

  const subMap = {
    normal:  "Normal House View — Architectural Floor Plan & Appliance Operating States",
    wiring:  "Hidden Wiring View — Physical DC Conductors, Switches & Junction Boxes",
    xray:    "X-Ray House View — Semi-Transparent Walls with Synchronized Physical Wiring",
    circuit: "Circuit Diagram View — Conventional Electrical Schematic",
    split:   "Split Comparison View — Physical House Wiring & Conventional Circuit Diagram Side-by-Side"
  };
  sub.textContent = subMap[S.vmode];

  if (S.vmode === "circuit") {
    stage.innerHTML = `<div class="dw" style="border:0;border-radius:0">${renderDiagramSVG(c)}</div>`;
  } else if (S.vmode === "split") {
    stage.innerHTML = `<div class="split-grid" style="padding:8px;background:var(--p2)">
      <div><div class="mut" style="font-weight:700;margin-bottom:4px">1. Architectural + Physical DC Wiring (X-Ray)</div><div class="svg-wrap">${renderHouseSVG(c, wires, "xray")}</div></div>
      <div><div class="mut" style="font-weight:700;margin-bottom:4px">2. Conventional Electrical Circuit Diagram</div><div class="dw">${renderDiagramSVG(c)}</div></div>
    </div>`;
  } else {
    stage.innerHTML = `<div class="svg-wrap" style="border:0;border-radius:0">${renderHouseSVG(c, wires, S.vmode)}</div>`;
  }
}

function formulas(c) {
  const V = c.V, list = S.apps;
  let h = "";
  if (S.mode === "series") {
    h = c.open
      ? `Series loop OPEN (${c.openCount} open component${c.openCount > 1 ? "s" : ""})<br>R_total = ∞ (N/A)<br>I = 0 A, P = 0 W<br>${c.openCount === 1 ? "The single open gap carries the full " + V + " V (KVL)." : "Multiple open gaps create floating segments; individual open-gap voltages are indeterminate."}`
      : `R_total = ${list.map(a => a.R).join(" + ")} = ${fx(c.Rt, 1)} Ω<br>I = V / R = ${V} / ${fx(c.Rt, 1)} = ${fi(c.I)} A<br>V_n = I × R_n,  P_n = I² × R_n<br>P_total = V × I = ${V} × ${fi(c.I)} = ${fx(c.P, 2)} W`;
  } else {
    const act = list.filter(a => a.s === "on");
    h = act.length
      ? `1/R_total = ${act.map(a => "1/" + a.R).join(" + ")}<br>R_total = ${fx(c.Rt, 2)} Ω<br>I_n = V / R_n  (each closed branch gets ${V} V)<br>I_total = ${act.map(a => fi(c.rows[a.id].i)).join(" + ")} = ${fi(c.I)} A<br>P_total = V × I = ${V} × ${fi(c.I)} = ${fx(c.P, 2)} W`
      : `All parallel branches OPEN: R_total = ∞ (N/A), I = 0 A, P = 0 W`;
  }
  return h + `<br><br>Verification: KCL ${c.chk.kcl ? "✔" : "✘"} · KVL ${c.chk.kvlStatus} · Power ${c.chk.pow ? "✔" : "✘"}`;
}

function render() {
  const c = C = compute(S.mode, S.apps, S.V);
  const wires = buildWiringTopology(c);
  const rows = DEF.map(d => [d, ap(d.id), c.rows[d.id]]);
  const cnt = f => rows.filter(f).length;

  document.body.className = (P.theme === "dark" ? "dark" : "") + (S.run ? "" : " paused");
  document.body.dataset.pm = S.pm;
  $("#pmb").textContent = "View: " + ["Normal", "Presentation", "Clean"][S.pm];
  $("#st").textContent = (S.run ? "RUNNING" : "PAUSED") + " · " + (c.open ? "OPEN CIRCUIT" : "CLOSED CIRCUIT");
  $("#runb").textContent = S.run ? "Pause simulation" : "Resume simulation";
  $("#mS").className = $("#mS2").className = S.mode === "series" ? "on" : "";
  $("#mP").className = $("#mP2").className = S.mode === "parallel" ? "on" : "";
  $("#vo").textContent = S.V;
  if (document.activeElement !== $("#vs")) $("#vs").value = S.V;
  $("#btnWireInsp").textContent = "Wire Inspection: " + (S.wireInsp ? "ON" : "OFF");
  $("#btnWireInsp").classList.toggle("on", S.wireInsp);

  // Main Synchronized Visualization
  renderVisualStage(c, wires);
  renderRoomPanel(c);
  renderInspector(c, wires);

  // Contextual Guidance
  const modeMsg = S.mode === "series"
    ? "In a series circuit, all appliances share one continuous electrical pathway. An open connection interrupts the entire circuit."
    : "In a parallel circuit, appliances have separate branches connected across the supply. Opening one branch does not interrupt the other branches.";
  $("#eduNote").textContent = (S.vmode === "wiring" || S.vmode === "xray"
    ? "This view reveals the simulated electrical cable routes that would normally be concealed inside walls and ceilings. "
    : "") + modeMsg;

  // Quick Toggle Chips
  $("#chips").innerHTML = rows.map(([d, a, r]) => {
    const [t, k] = stat(a, r);
    const isSel = S.sel === d.id && S.insp.type === "app";
    return `<button class="chip ${k} ${isSel ? "sel" : ""}" data-a="tog" data-id="${d.id}" aria-label="Toggle ${d.n}, now ${t}">${d.n}: ${t}</button>`;
  }).join("");

  // Live Totals Tiles
  const tileData = [
    ["Supply Voltage", S.V + " V"],
    ["Total Resistance", c.Rt == null ? "Open (∞)" : fx(c.Rt, 2) + " Ω"],
    ["Total Current", fi(c.I) + " A"],
    ["Total Power", fx(c.P, 2) + " W"],
    ["Active Loads", cnt(x => x[2].i > 0) + " / 8"],
    ["Switched Off", cnt(x => x[1].s === "off")],
    ["Burned Out", cnt(x => x[1].s === "burnt")],
    ["Circuit State", c.open ? "OPEN" : "CLOSED"]
  ];
  const tileHTML = tileData.map(t => `<div class="tile"><span>${t[0]}</span><b>${t[1]}</b></div>`).join("");
  $("#tiles").innerHTML = tileHTML;
  $("#dashTiles").innerHTML = tileHTML;
  $("#dashIntegrity").innerHTML = `<span class="b ${c.open ? "BURN" : "ON"}">${c.open ? "OPEN CIRCUIT (" + c.openCount + " break" + (c.openCount > 1 ? "s" : "") + ")" : "CLOSED & VERIFIED"}</span>`;

  // Circuit Simulator Tab Diagram
  $("#dg").innerHTML = renderDiagramSVG(c);
  $("#diagNote").textContent = modeMsg;

  // Dashboard Appliance Monitor Table
  $("#tb").innerHTML = `<table>
    <tr><th>Appliance</th><th>Room</th><th>Junction</th><th>Status</th><th>Voltage</th><th>Current</th><th>Resistance</th><th>Power</th></tr>
    ${rows.map(([d, a, r]) => {
      const [t, k] = stat(a, r);
      return `<tr style="cursor:pointer" data-a="sel" data-id="${d.id}">
        <td><b>${d.n}</b></td><td>${d.room}</td><td>${d.jb}</td>
        <td><span class="b ${k}">${t}</span></td>
        <td>${r.v == null ? "N/A" : fx(r.v, 2) + " V"}</td>
        <td>${fi(r.i)} A</td><td>${a.R} Ω</td><td>${fx(r.p, 2)} W</td>
      </tr>`;
    }).join("")}
    <tr><th colspan="3">Total (${S.mode.toUpperCase()})</th><th>${c.open ? "OPEN" : "CLOSED"}</th><th>${S.V} V</th><th>${fi(c.I)} A</th><th>${c.Rt == null ? "∞" : fx(c.Rt, 2) + " Ω"}</th><th>${fx(c.P, 2)} W</th></tr>
  </table>`;

  // Junction Monitor Table (KCL)
  $("#jbTable").innerHTML = `<table>
    <tr><th>Node</th><th>Location</th><th>Incoming Current</th><th>Outgoing Current</th><th>Difference</th><th>KCL Status</th></tr>
    ${Object.values(c.junctions).map(j => `<tr>
      <td><b>${j.id}</b></td><td>${j.room}</td><td>${fi(j.iIn)} A</td><td>${fi(j.iOut)} A</td><td>${fx(j.diff, 6)} A</td>
      <td><span class="b ${j.ok ? "VERIFIED" : "ERROR"}">${j.ok ? "VERIFIED" : "ERROR"}</span></td>
    </tr>`).join("")}
  </table>`;

  // Calculation Verification Panel + Compact Home Summary
  const checks = buildVerificationChecks(c);
  $("#verPanel").innerHTML = checks.map(ch => `
    <div class="ver-card">
      <div class="vh"><span>${ch.title}</span><span class="b ${ch.status}">${ch.status === "NA" ? "NOT APPLICABLE" : ch.status}</span></div>
      <div class="ver-steps">${esc(ch.body)}</div>
    </div>`).join("");

  $("#compactVer").innerHTML = [
    ["Ohm's Law", checks[1].status, fi(c.I) + " A"],
    ["KCL (6 Nodes)", c.chk.kcl ? "VERIFIED" : "ERROR", c.chk.kcl ? "Δ = 0 A" : "Check"],
    ["KVL (Loops)", c.chk.kvlStatus, c.chk.kvlStatus === "NA" ? "Open" : "Δ = 0 V"],
    ["Power Conservation", c.chk.pow ? "VERIFIED" : "ERROR", fx(c.P, 2) + " W"]
  ].map(x => `<div class="tile"><span>${x[0]}</span><b>${x[2]}</b><span class="b ${x[1]}" style="margin-top:3px">${x[1] === "NA" ? "NOT APPLICABLE" : x[1]}</span></div>`).join("");

  // Formula Explorer, Power Bars, Trend SVG, Log
  $("#fx").innerHTML = formulas(c);
  const mx = Math.max(1, ...rows.map(x => x[2].p));
  $("#bars").innerHTML = rows.map(([d, a, r]) => `<div class="bar-wrap"><div class="mut">${d.n} — ${fx(r.p, 2)} W</div><div class="bar" style="width:${(r.p / mx * 100).toFixed(1)}%"></div></div>`).join("");

  const last = HIST[HIST.length - 1];
  if (!last || last.I !== c.I || last.P !== c.P) {
    HIST.push({ I: c.I, P: c.P });
    if (HIST.length > 40) HIST.shift();
  }
  const mI = Math.max(1e-9, ...HIST.map(h => h.I));
  const mP = Math.max(1e-9, ...HIST.map(h => h.P));
  const pt = k => HIST.map((h, i) => `${(10 + i * (280 / Math.max(1, HIST.length - 1))).toFixed(1)},${(100 - h[k] / (k === "I" ? mI : mP) * 90).toFixed(1)}`).join(" ");
  $("#tr").innerHTML = `<rect width="300" height="110" fill="var(--p2)"/><polyline points="${pt("I")}" fill="none" stroke="#1f7bff" stroke-width="2"/><polyline points="${pt("P")}" fill="none" stroke="#e08a00" stroke-width="2"/>`;
  $("#log").innerHTML = LOG.map(l => `<div>${esc(l)}</div>`).join("");

  powerLab();
  document.querySelectorAll(".live-res").forEach(e => {
    e.textContent = `Live: ${S.mode} wiring, ${S.V} V, I = ${fi(c.I)} A, P = ${fx(c.P, 2)} W, ${cnt(x => x[2].i > 0)} of 8 appliances running${c.open ? " (circuit OPEN)" : ""}`;
  });
}

function powerLab() {
  const id = $("#ps").value || S.sel;
  const r = C.rows[id], a = ap(id), R = a.R;
  const isClosed = a.s === "on" && !C.open;
  const pV2R = isClosed ? (r.v * r.v / R) : 0;
  $("#peq").innerHTML = `V = ${r.v == null ? "N/A" : fx(r.v, 2) + " V"}, I = ${fi(r.i)} A, R = ${R} Ω<br>` +
    `P = V × I = ${r.v == null ? "0" : fx(r.v, 2)} × ${fi(r.i)} = ${fx((r.v || 0) * r.i, 2)} W<br>` +
    `P = I² × R = ${fi(r.i)}² × ${R} = ${fx(r.i * r.i * R, 2)} W<br>` +
    `P = V² / R_eff = ${isClosed ? fx(r.v, 2) + "² / " + R : "V² / ∞ (open circuit)"} = ${fx(pV2R, 2)} W` +
    (!isClosed ? `<br><i>Open path: current is 0 A, so effective resistance is infinite and no power is dissipated.</i>` : "");
}

function ohm() {
  const V = +$("#ov").value, R = +$("#or").value, I = V / R;
  $("#ovv").textContent = V; $("#orv").textContent = R;
  $("#oeq").innerHTML = `V = I × R<br>I = V / R = ${V} / ${R} = ${fx(I, 3)} A<br>P = V × I = ${V} × ${fx(I, 3)} = ${fx(V * I, 2)} W`;
  $("#ob").setAttribute("width", Math.min(196, I / 4 * 196));
  $("#obulb").setAttribute("fill-opacity", Math.min(1, 0.15 + I / 2).toFixed(2));
  $("#ot").textContent = `Doubling V doubles I; doubling R halves I. (Bar full at 4 A.)`;
}

/* ============================================================
   14. EVENT HANDLING & ACTIONS
   ============================================================ */
function log(m) { LOG.unshift("T+" + Math.round((Date.now() - T0) / 1000) + "s — " + m); LOG.length = Math.min(LOG.length, 60); }
function msg(m) { $("#msg").textContent = m; }
function ask(m) { return new Promise(res => { $("#cm").textContent = m; const d = $("#dlg"); d.returnValue = ""; d.onclose = () => res(d.returnValue === "ok"); d.showModal(); }); }

function setS(id, s) {
  const a = ap(id);
  if (a.s === s) return;
  a.s = s;
  log(df(id).n + (s === "on" ? " switched ON" : s === "off" ? " switched OFF" : " burned out"));
  render();
}

function toggle(id) {
  const a = ap(id);
  S.sel = id;
  S.insp = { type: "app", id };
  if (a.s === "burnt") { msg(df(id).n + " is burned out. Replace it first."); render(); return; }
  setS(id, a.s === "on" ? "off" : "on");
  if (a.s === "off") {
    msg(S.mode === "series"
      ? df(id).n + " is open, so the single series path is broken and every appliance loses current."
      : df(id).n + " is open, while the other parallel branches remain energized at " + S.V + " V.");
  }
}

async function burn(id) {
  if (ap(id).s === "burnt") return;
  if (!await ask("Burn out " + df(id).n + "? Its branch becomes an open circuit until replaced.")) return;
  S.sel = id;
  S.insp = { type: "app", id };
  S.bt[id] = Date.now();
  setS(id, "burnt");
  msg(S.mode === "series"
    ? "Series fault: " + df(id).n + " burned out, opening the single loop. All appliances stopped (I = 0 A)."
    : "Parallel fault: only the " + df(id).n + " branch opened. Other active branches still receive " + S.V + " V.");
  setTimeout(render, 950);
}

function replace(id) {
  const a = ap(id);
  if (a.s !== "burnt" && a.R === df(id).R) return;
  a.R = df(id).R;
  if (a.s === "burnt") a.s = "on";
  log(df(id).n + " replaced (R = " + a.R + " Ω)");
  msg(df(id).n + " replaced with its default resistance (" + a.R + " Ω); its connection is restored.");
  render();
}

const ACT = {
  mode: b => {
    S.mode = b.dataset.m;
    P.mode = S.mode;
    store.set();
    if (S.insp.type === "wire") S.insp = { type: "app", id: S.sel };
    log("Wiring changed to " + S.mode);
    msg(S.mode === "series"
      ? "Series Wiring active: all 8 appliances are wired in one continuous loop from MDP (+) to MDP (−)."
      : "Parallel Wiring active: each appliance connects across its own branch fed through room junction boxes.");
    render();
  },
  vmode: b => {
    S.vmode = b.dataset.vm;
    log("View mode changed to " + S.vmode);
    render();
  },
  room: b => {
    S.room = b.dataset.rm;
    log(S.room === "all" ? "Returned to full house view" : "Inspecting room: " + S.room);
    render();
  },
  wireInsp: () => {
    S.wireInsp = !S.wireInsp;
    if (S.wireInsp && S.vmode === "normal") S.vmode = "xray";
    msg(S.wireInsp
      ? "Wire Inspection Mode ON: click any wire conductor, junction box (JB1–JB5), or the Main Distribution Panel (MDP) to inspect its live electrical parameters."
      : "Wire Inspection Mode OFF.");
    render();
  },
  sel: b => {
    const id = b.dataset.id || b.getAttribute("data-id");
    S.sel = id;
    S.insp = { type: "app", id };
    msg("Selected " + df(id).n + " (" + df(id).room + ") — synchronized across floor plan, physical wiring, and circuit diagram.");
    render();
  },
  selWire: b => {
    const id = b.dataset.id || b.getAttribute("data-id");
    S.insp = { type: "wire", id };
    msg("Inspecting conductor " + id + " — highlighted across the house wiring model.");
    render();
  },
  selJb: b => {
    const id = b.dataset.id || b.getAttribute("data-id");
    S.insp = { type: "jb", id };
    msg("Inspecting " + id + " — verifying Kirchhoff's Current Law (I_in = I_out).");
    render();
  },
  selMdp: () => {
    S.insp = { type: "mdp", id: "MDP" };
    msg("Inspecting Main Distribution Panel (MDP) — " + S.V + " V DC supply.");
    render();
  },
  tog: b => toggle(b.dataset.id),
  dOn: () => setS(S.sel, "on"),
  dOff: () => setS(S.sel, "off"),
  dBurn: () => burn(S.sel),
  dRep: () => replace(S.sel),
  run: () => { S.run = !S.run; log(S.run ? "Simulation resumed" : "Simulation paused"); render(); },
  allOn: () => { S.apps.forEach(a => { if (a.s === "off") a.s = "on"; }); log("All working appliances switched ON"); render(); },
  allOff: () => { S.apps.forEach(a => { if (a.s === "on") a.s = "off"; }); log("All appliances switched OFF"); render(); },
  rnd: async () => { const l = S.apps.filter(a => a.s !== "burnt"); if (l.length) burn(l[Math.floor(Math.random() * l.length)].id); },
  repAll: () => { S.apps.forEach(a => { if (a.s === "burnt") replace(a.id); }); },
  resApp: async () => { if (await ask("Restore all appliances to default?")) { S.apps = fresh(); S.bt = {}; log("Appliances reset"); render(); } },
  reset: async () => { if (await ask("Reset the simulation to its default state?")) resetSim(); },
  pm: () => { S.pm = (S.pm + 1) % 3; render(); },
  pm0: () => { S.pm = 0; render(); },
  help: () => $("#hd").showModal(),
  set: () => $("#sd").showModal(),
  theme: () => { P.theme = P.theme === "dark" ? "light" : "dark"; store.set(); render(); },
  wipe: async () => {
    if (await ask("Erase saved theme, notes and quiz progress?")) {
      store.clear();
      P = { theme: "light", mode: S.mode, notes: {}, quiz: {} };
      document.querySelectorAll("textarea").forEach(t => t.value = "");
      buildQuiz();
      render();
    }
  },
  cmp: () => {
    const base = DEF.map(d => ({ id: d.id, R: d.R, s: "on" }));
    base[0].s = "burnt";
    $("#cmpo").innerHTML = ["series", "parallel"].map(m => {
      const c = compute(m, base, S.V);
      const n = Object.values(c.rows).filter(x => x.i > 0).length;
      return `<div class="tile"><b>${m === "series" ? "Series" : "Parallel"}</b>${df("cl").n} burned out:<br>Running: ${n} of 8<br>Total current: ${fi(c.I)} A<br>Total power: ${fx(c.P, 2)} W<br><b style="font-size:13.5px;color:${c.open ? "var(--er)" : "var(--ok)"}">${c.open ? "OPEN CIRCUIT: everything stops" : "Circuit stays operational"}</b></div>`;
    }).join("");
    log("Live fault comparison run");
  }
};

function resetSim() {
  S.V = 12; S.mode = P.mode || "parallel"; S.run = true; S.apps = fresh(); S.bt = {};
  S.sel = "cl"; S.insp = { type: "app", id: "cl" }; S.room = "all"; S.vmode = "xray"; S.wireInsp = false;
  LOG = []; HIST = []; T0 = Date.now();
  log("Circuit laboratory started");
  msg("Simulation reset. Click any appliance, switch, junction box, or wire to explore the synchronized DC wiring model.");
  render();
}

/* ============================================================
   15. LOCAL STORAGE, LESSONS, EXPERIMENTS & INITIALIZATION
   ============================================================ */
const store = {
  get() { try { return JSON.parse(localStorage.getItem("unplugged") || "{}"); } catch (e) { return {}; } },
  set() { try { localStorage.setItem("unplugged", JSON.stringify(P)); } catch (e) {} },
  clear() { try { localStorage.removeItem("unplugged"); } catch (e) {} }
};

let LES = [], EXP = [], QZ = [];

function applyConfigData(cfg) {
  DEF = cfg.appliances;
  ROOMS = cfg.rooms;
  MDP = cfg.mdp;
  JBS = cfg.junctionBoxes;
  LES = cfg.lessons.map(l => [l.title, l.body]);
  EXP = cfg.experiments.map(e => [e.title, e.objective, e.steps, () => {
    S.mode = e.preset.mode || "parallel";
    if (e.preset.V != null) S.V = e.preset.V;
    if (e.preset.vmode) S.vmode = e.preset.vmode;
    S.apps = fresh();
  }]);
  QZ = cfg.quiz.map(q => [q.question, q.options, q.answer, q.explanation]);
}

function buildQuiz() {
  const q = P.quiz || {};
  $("#quiz").innerHTML = QZ.map((x, i) => `<div class="q" data-q="${i}"><b>${i + 1}. ${x[0]}</b>${x[1].map((o, j) => `<button data-j="${j}">${o}</button>`).join("")}<div class="mut"></div></div>`).join("");
  document.querySelectorAll(".q").forEach(el => { const i = +el.dataset.q; if (q[i] !== undefined) ans(el, i, q[i], true); });
  const sc = Object.keys(q).filter(i => q[i] === QZ[i][2]).length;
  $("#qs").textContent = `Score ${sc}/${QZ.length}`;
}

function ans(el, i, j, quiet) {
  el.querySelectorAll("button").forEach((b, k) => {
    b.disabled = true;
    if (k === QZ[i][2]) b.classList.add("good");
    else if (k === j) b.classList.add("bad");
  });
  el.lastChild.textContent = (j === QZ[i][2] ? "Correct. " : "Not quite. ") + QZ[i][3];
  if (!quiet) { P.quiz[i] = j; store.set(); buildQuiz(); }
}

function init() {
  S.apps = fresh();
  const sv = store.get();
  P = Object.assign(P, sv);
  P.notes = P.notes || {};
  P.quiz = P.quiz || {};
  S.mode = P.mode === "series" ? "series" : "parallel";
  $("#les").innerHTML = LES.map(l => `<details><summary>${l[0]}</summary><p>${l[1]}</p></details>`).join("");
  $("#exps").innerHTML = EXP.map((e, i) => `<div class="card"><h2>${e[0]}</h2><p class="mut">Objective: ${e[1]}</p><ol>${e[2].map(s => `<li>${s}</li>`).join("")}</ol><div class="tile live-res" style="margin-bottom:8px"></div><label>Observations<textarea data-n="o${i}"></textarea></label><label>Conclusion<textarea data-n="c${i}"></textarea></label><div class="btns"><button data-x="${i}">Reset experiment</button></div></div>`).join("");
  document.querySelectorAll("textarea").forEach(t => t.value = P.notes[t.dataset.n] || "");
  $("#ps").innerHTML = DEF.map(d => `<option value="${d.id}">${d.n}</option>`).join("");
  buildQuiz();
  ohm();
  log("Circuit laboratory initialized");
  msg("Explore Normal, Hidden Wiring, X-Ray, Circuit Diagram, or Split views. Click any appliance, switch, junction box, or wire to trace its connection.");
  render();
}

// Delegated Event Listeners (Single pass, zero duplicates)
document.addEventListener("click", e => {
  const s = e.target.closest("[data-s]");
  if (s) {
    const target = s.dataset.s;
    document.querySelectorAll(".nav button").forEach(b => b.classList.toggle("on", b.dataset.s === target));
    document.querySelectorAll(".sec").forEach(x => x.classList.toggle("on", x.id === "s-" + target));
    scrollTo(0, 0);
    return;
  }
  const x = e.target.closest("[data-x]");
  if (x) {
    ask("Reset this experiment and the simulation?").then(ok => {
      if (ok) { S.V = 12; S.bt = {}; EXP[+x.dataset.x][3](); P.mode = S.mode; log("Experiment reset"); render(); }
    });
    return;
  }
  const qBtn = e.target.closest(".q button");
  if (qBtn) { const el = qBtn.closest(".q"); ans(el, +el.dataset.q, +qBtn.dataset.j); return; }

  const b = e.target.closest("[data-a]");
  if (!b) return;
  const f = ACT[b.dataset.a];
  if (f) f(b);
});

document.addEventListener("keydown", e => {
  if (e.key === "Escape" && S.pm) { S.pm = 0; render(); return; }
  if (e.key === "Enter" || e.key === " ") {
    const el = e.target.closest("[data-a]");
    if (el && el.tagName !== "BUTTON") {
      e.preventDefault();
      const f = ACT[el.dataset.a];
      if (f) f(el);
    }
  }
});

document.addEventListener("input", e => {
  const t = e.target;
  if (t.id === "vs") { S.V = +t.value; log("Supply voltage set to " + S.V + " V"); render(); }
  else if (t.id === "drs") { ap(S.sel).R = +t.value; log(df(S.sel).n + " resistance set to " + t.value + " Ω"); render(); }
  else if (t.id === "ov" || t.id === "or") ohm();
  else if (t.id === "ps") powerLab();
  else if (t.dataset && t.dataset.n) { P.notes[t.dataset.n] = t.value; store.set(); }
});

const FALLBACK_DATA = {
  "project": {
    "name": "The Unplugged House",
    "subtitle": "Interactive DC Circuit Simulator & Household Wiring Laboratory",
    "defaultVoltage": 12,
    "minVoltage": 1,
    "maxVoltage": 24,
    "defaultMode": "parallel"
  },
  "appliances": [
    {
      "id": "cl",
      "n": "Ceiling Light",
      "room": "Living Room",
      "t": "light",
      "R": 24,
      "x": 115,
      "y": 108,
      "jb": "JB1",
      "sw": {
        "x": 115,
        "y": 66,
        "lbl": "SW1",
        "sd": "l"
      },
      "res": {
        "x": 148,
        "y": 44,
        "o": "h"
      },
      "outlet": null
    },
    {
      "id": "lf",
      "n": "Living Room Fan",
      "room": "Living Room",
      "t": "fan",
      "R": 12,
      "x": 245,
      "y": 108,
      "jb": "JB1",
      "sw": {
        "x": 245,
        "y": 66,
        "lbl": "SW2",
        "sd": "r"
      },
      "res": {
        "x": 214,
        "y": 44,
        "o": "h"
      },
      "outlet": {
        "x": 288,
        "y": 44
      }
    },
    {
      "id": "tv",
      "n": "Television",
      "room": "Living Room",
      "t": "tv",
      "R": 8,
      "x": 196,
      "y": 152,
      "jb": "JB2",
      "sw": {
        "x": 144,
        "y": 166,
        "lbl": "SW3",
        "sd": "l"
      },
      "res": {
        "x": 144,
        "y": 190,
        "o": "v"
      },
      "outlet": {
        "x": 236,
        "y": 196
      }
    },
    {
      "id": "bl",
      "n": "Bedroom Light",
      "room": "Bedroom",
      "t": "light",
      "R": 24,
      "x": 410,
      "y": 108,
      "jb": "JB3",
      "sw": {
        "x": 410,
        "y": 66,
        "lbl": "SW4",
        "sd": "l"
      },
      "res": {
        "x": 434,
        "y": 44,
        "o": "h"
      },
      "outlet": null
    },
    {
      "id": "bf",
      "n": "Bedroom Fan",
      "room": "Bedroom",
      "t": "fan",
      "R": 12,
      "x": 565,
      "y": 132,
      "jb": "JB3",
      "sw": {
        "x": 565,
        "y": 74,
        "lbl": "SW5",
        "sd": "r"
      },
      "res": {
        "x": 516,
        "y": 44,
        "o": "h"
      },
      "outlet": {
        "x": 615,
        "y": 132
      }
    },
    {
      "id": "rf",
      "n": "Refrigerator",
      "room": "Kitchen",
      "t": "fridge",
      "R": 6,
      "x": 92,
      "y": 324,
      "jb": "JB4",
      "sw": {
        "x": 92,
        "y": 264,
        "lbl": "SW6",
        "sd": "l"
      },
      "res": {
        "x": 114,
        "y": 228,
        "o": "h"
      },
      "outlet": {
        "x": 52,
        "y": 324
      }
    },
    {
      "id": "kl",
      "n": "Kitchen Light",
      "room": "Kitchen",
      "t": "light",
      "R": 24,
      "x": 185,
      "y": 304,
      "jb": "JB4",
      "sw": {
        "x": 185,
        "y": 258,
        "lbl": "SW7",
        "sd": "r"
      },
      "res": {
        "x": 164,
        "y": 228,
        "o": "h"
      },
      "outlet": null
    },
    {
      "id": "dl",
      "n": "Dining Light",
      "room": "Dining Area",
      "t": "light",
      "R": 24,
      "x": 510,
      "y": 318,
      "jb": "JB5",
      "sw": {
        "x": 510,
        "y": 256,
        "lbl": "SW8",
        "sd": "r"
      },
      "res": {
        "x": 510,
        "y": 284,
        "o": "v"
      },
      "outlet": null
    }
  ],
  "rooms": [
    {
      "name": "Living Room",
      "x": 30,
      "y": 30,
      "w": 290,
      "h": 180,
      "lx": 40,
      "ly": 47
    },
    {
      "name": "Bedroom",
      "x": 320,
      "y": 30,
      "w": 330,
      "h": 180,
      "lx": 332,
      "ly": 64
    },
    {
      "name": "Kitchen",
      "x": 30,
      "y": 210,
      "w": 210,
      "h": 180,
      "lx": 40,
      "ly": 382
    },
    {
      "name": "Bathroom",
      "x": 240,
      "y": 210,
      "w": 130,
      "h": 180,
      "lx": 250,
      "ly": 228
    },
    {
      "name": "Dining Area",
      "x": 370,
      "y": 210,
      "w": 280,
      "h": 180,
      "lx": 382,
      "ly": 228
    }
  ],
  "mdp": {
    "id": "MDP",
    "name": "Main Distribution Panel",
    "room": "Living Room / Utility Wall",
    "x": 48,
    "y": 205
  },
  "junctionBoxes": [
    {
      "id": "JB1",
      "name": "Junction Box JB1",
      "room": "Living Room",
      "x": 180,
      "y": 44,
      "apps": [
        "cl",
        "lf"
      ]
    },
    {
      "id": "JB2",
      "name": "Junction Box JB2",
      "room": "Living Room",
      "x": 180,
      "y": 205,
      "apps": [
        "tv"
      ]
    },
    {
      "id": "JB3",
      "name": "Junction Box JB3",
      "room": "Bedroom",
      "x": 460,
      "y": 44,
      "apps": [
        "bl",
        "bf"
      ]
    },
    {
      "id": "JB4",
      "name": "Junction Box JB4",
      "room": "Kitchen",
      "x": 140,
      "y": 228,
      "apps": [
        "rf",
        "kl"
      ]
    },
    {
      "id": "JB5",
      "name": "Junction Box JB5",
      "room": "Dining Area",
      "x": 510,
      "y": 228,
      "apps": [
        "dl"
      ]
    }
  ],
  "lessons": [
    {
      "title": "1. Direct Current & Conventional Flow",
      "body": "Direct current (DC) flows in one direction. Conventional current leaves the positive (+) terminal of the DC source, travels through the external circuit, and returns to the negative (−) terminal. Electrons physically drift in the opposite direction."
    },
    {
      "title": "2. Series Circuits",
      "body": "One shared electrical pathway. The same current flows through every component, R_total = R1 + R2 + …, and the source voltage divides across loads (V_n = I × R_n). Opening any switch or burning out any appliance interrupts the entire loop."
    },
    {
      "title": "3. Parallel Circuits",
      "body": "Each appliance has its own independent branch across the DC rails. Every closed branch receives the full source voltage, I_n = V / R_n, I_total = ΣI_n, and 1/R_total = Σ(1/R_n). Opening one branch does not stop the others."
    },
    {
      "title": "4. Ohm's Law",
      "body": "V = I × R, where V is voltage in volts (V), I is current in amperes (A), and R is resistance in ohms (Ω). Example: 12 V across a 24 Ω light gives I = 12 / 24 = 0.500 A."
    },
    {
      "title": "5. Electrical Power & Conservation",
      "body": "P = V × I = I² × R = V² / R, measured in watts (W). By conservation of energy, total power delivered by the DC source equals the sum of power dissipated by all active appliances."
    },
    {
      "title": "6. Kirchhoff's Laws (KCL & KVL)",
      "body": "Kirchhoff's Current Law (KCL) states that total current entering any junction box equals total current leaving it. Kirchhoff's Voltage Law (KVL) states that the algebraic sum of voltage rises and drops around any closed loop equals zero."
    },
    {
      "title": "7. Open Circuits & Household DC Model Limits",
      "body": "An open switch or burned-out filament breaks the conducting path (I = 0 A, P = 0 W). Note that this lab uses a low-voltage DC model for clarity; real residential buildings use AC mains with live, neutral, and protective earth grounding conductors."
    }
  ],
  "experiments": [
    {
      "title": "Experiment 1: One bulb burns out",
      "objective": "Compare fault behavior in series vs parallel wiring.",
      "steps": [
        "Select Series Wiring.",
        "Turn on all appliances.",
        "Burn out the Ceiling Light.",
        "Observe the house, wiring layer, and circuit diagram.",
        "Switch to Parallel Wiring and repeat.",
        "Compare the results."
      ],
      "preset": {
        "mode": "series",
        "V": 12
      }
    },
    {
      "title": "Experiment 2: Changing the supply voltage",
      "objective": "Verify Ohm's Law across appliances.",
      "steps": [
        "Select an appliance (Dashboard table).",
        "Keep its resistance constant.",
        "Gradually raise the supply voltage from 12 V to 24 V.",
        "Observe the branch current and verification panel.",
        "Record your findings."
      ],
      "preset": {
        "mode": "parallel",
        "V": 12
      }
    },
    {
      "title": "Experiment 3: Understanding electrical power",
      "objective": "Relate V, I, R, and P.",
      "steps": [
        "Select an appliance in the Power experiment.",
        "Note its readings.",
        "Change the supply voltage.",
        "Compare P = V×I, I²×R, and V²/R.",
        "Explain the results."
      ],
      "preset": {
        "mode": "parallel",
        "V": 12
      }
    },
    {
      "title": "Experiment 4: Switching appliances independently",
      "objective": "Inspect junction currents and branch isolation.",
      "steps": [
        "Select Parallel Wiring and X-Ray House view.",
        "Turn on all appliances and click Junction Box JB4.",
        "Switch off the Refrigerator.",
        "Observe JB4's updated current and the Kitchen Light.",
        "Turn the Refrigerator back on."
      ],
      "preset": {
        "mode": "parallel",
        "V": 12,
        "vmode": "xray"
      }
    }
  ],
  "quiz": [
    {
      "question": "One bulb burns out in a series circuit. What happens to the others?",
      "options": [
        "They get brighter",
        "They go out",
        "Nothing changes"
      ],
      "answer": 1,
      "explanation": "Series has one path; an open component stops current everywhere."
    },
    {
      "question": "In parallel, the voltage across each active branch is…",
      "options": [
        "Divided among branches",
        "Zero",
        "Equal to the source voltage"
      ],
      "answer": 2,
      "explanation": "Every parallel branch connects directly across the supply rails."
    },
    {
      "question": "12 V is applied across 24 Ω. The current is…",
      "options": [
        "0.5 A",
        "2 A",
        "288 A"
      ],
      "answer": 0,
      "explanation": "I = V / R = 12 / 24 = 0.5 A."
    },
    {
      "question": "A load draws 0.5 A at 12 V. Its power is…",
      "options": [
        "0.04 W",
        "6 W",
        "24 W"
      ],
      "answer": 1,
      "explanation": "P = V × I = 12 × 0.5 = 6 W."
    },
    {
      "question": "Two 12 Ω appliances in parallel have a total resistance of…",
      "options": [
        "24 Ω",
        "12 Ω",
        "6 Ω"
      ],
      "answer": 2,
      "explanation": "1/R = 1/12 + 1/12 = 1/6, so R = 6 Ω."
    },
    {
      "question": "Conventional current flows through the external circuit from…",
      "options": [
        "− to +",
        "+ to −",
        "Both ways"
      ],
      "answer": 1,
      "explanation": "By convention, current flows from + toward −; electrons drift the opposite way."
    },
    {
      "question": "According to Kirchhoff's Current Law (KCL), at any junction box…",
      "options": [
        "Incoming current exceeds outgoing current",
        "Total incoming current equals total outgoing current",
        "Current is always zero"
      ],
      "answer": 1,
      "explanation": "Charge is conserved, so total current entering a junction equals total current leaving it."
    }
  ]
};

async function boot() {
  let cfg = FALLBACK_DATA;
  try {
    const res = await fetch("./data.json");
    if (res.ok) cfg = await res.json();
  } catch (err) {}
  applyConfigData(cfg);
  init();
}

boot();
