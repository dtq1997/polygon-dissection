/**
 * Mathematically grounded symmetry-generator choreography engine.
 *
 * Every motion is computed strictly from the exact Euclidean isometries in the
 * geometry JSON: the relative motion sending part i to part j is H = g_j o g_i^{-1}.
 * All disconnected components of a part move rigidly as one body.
 *
 * Visual rhythm & cues follow dodecagon/dodecagon-motion.svg:
 *  - Brief full hold -> calm fade to unrevealed ghost leaving the seed vivid
 *  - Optional seed hold so multi-component prototypes register as one rigid body
 *  - Ordered mathematical generator acts (central rotations, off-center rotations
 *    with marked pivots & sweeping circular arcs, 3D mirror folds across dashed
 *    axes, glide reflections showing axis + directional slide vector simultaneously,
 *    and pure translations) with source-copy soft lightening and rhythmic holds
 *  - Progressive acceleration for repeated group actions; longer pauses on key
 *    intermediate geometric patterns (voids, petals, glide-to-translation pairs)
 */

export function ease5(s) {
  const c = Math.max(0, Math.min(1, s));
  return c * c * c * (10 + c * (6 * c - 15));
}

function motionMatrix(m) {
  const rad = ((m.deg || 0) * Math.PI) / 180;
  const c = Math.cos(rad);
  const s = Math.sin(rad);
  const r = m.reflect ? -1 : 1;
  return [c, -s * r, s, c * r, m.tx || 0, m.ty || 0];
}

/**
 * Exact relative Euclidean isometry H = M_to o M_from^{-1}.
 * Optional angleOverrideDeg enforces clockwise/counterclockwise direction (e.g. -120 deg).
 */
export function computeRelIsometry(mFrom, mTo, angleOverrideDeg = null) {
  const [a1, b1, c1, d1, tx1, ty1] = motionMatrix(mFrom);
  const [a2, b2, c2, d2, tx2, ty2] = motionMatrix(mTo);
  // A1^{-1} = A1^T because A1 in O(2)
  const ia1 = a1, ib1 = c1, ic1 = b1, id1 = d1;
  const itx1 = -(ia1 * tx1 + ib1 * ty1);
  const ity1 = -(ic1 * tx1 + id1 * ty1);

  const A = a2 * ia1 + b2 * ic1;
  const B = a2 * ib1 + b2 * id1;
  const C = c2 * ia1 + d2 * ic1;
  const D = c2 * ib1 + d2 * id1;
  const tx = a2 * itx1 + b2 * ity1 + tx2;
  const ty = c2 * itx1 + d2 * ity1 + ty2;
  const det = A * D - B * C;

  if (det > 0) {
    let deg = (Math.atan2(C, A) * 180) / Math.PI;
    if (deg > 180) deg -= 360;
    if (deg <= -180) deg += 360;
    if (Math.abs(deg) < 1e-3 && angleOverrideDeg === null) {
      return {
        type: "trans",
        deg: 0,
        vx: tx,
        vy: ty,
        len: Math.hypot(tx, ty),
      };
    }
    if (angleOverrideDeg !== null) deg = angleOverrideDeg;
    const m00 = 1 - A, m01 = -B, m10 = -C, m11 = 1 - D;
    const dd = m00 * m11 - m01 * m10;
    const cx = Math.abs(dd) > 1e-10 ? (m11 * tx - m01 * ty) / dd : 0;
    const cy = Math.abs(dd) > 1e-10 ? (-m10 * tx + m00 * ty) / dd : 0;
    return {
      type: "rot",
      deg,
      cx,
      cy,
      centerDist: Math.hypot(cx, cy),
    };
  }

  // Improper isometry: reflection or glide reflection
  let alpha = 0.5 * Math.atan2(C, A);
  if (alpha < 0) alpha += Math.PI;
  if (alpha >= Math.PI - 1e-6) alpha = 0;
  const ux = Math.cos(alpha), uy = Math.sin(alpha);
  const nx = -uy, ny = ux;
  const slide = tx * ux + ty * uy;
  const tPerp = tx * nx + ty * ny;
  const ax = 0.5 * tPerp * nx;
  const ay = 0.5 * tPerp * ny;
  return {
    type: Math.abs(slide) < 1e-3 ? "refl" : "glide",
    angleRad: alpha,
    angleDeg: (alpha * 180) / Math.PI,
    ux,
    uy,
    nx,
    ny,
    ax,
    ay,
    slide,
    axisDist: Math.abs(0.5 * tPerp),
  };
}

/**
 * Evaluate exact 2D (or perspective-projected 3D fold) image of world point `pt`
 * under relative isometry `iso` at eased progress `e` in [0, 1].
 * At e = 0 -> identity; at e = 1 -> exact target motion M_to(M_from^{-1}(pt)).
 */
export function applyRelIsoPoint(pt, iso, e) {
  const x = pt[0], y = pt[1];
  if (iso.type === "trans") {
    return [x + iso.vx * e, y + iso.vy * e];
  }
  if (iso.type === "rot") {
    const rad = (iso.deg * e * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const dx = x - iso.cx, dy = y - iso.cy;
    return [iso.cx + c * dx - s * dy, iso.cy + s * dx + c * dy];
  }
  // Reflection or glide reflection: genuine 3D fold across mirror axis + simultaneous glide slide
  const rx = x - iso.ax, ry = y - iso.ay;
  const pPar = rx * iso.ux + ry * iso.uy;
  const pPerp = rx * iso.nx + ry * iso.ny;
  const phi = Math.PI * e;
  const cp = Math.cos(phi), sp = Math.sin(phi);
  const newPerp = pPerp * cp;
  const zHeight = pPerp * sp;
  const wx = iso.ax + (pPar + iso.slide * e) * iso.ux + newPerp * iso.nx;
  const wy = iso.ay + (pPar + iso.slide * e) * iso.uy + newPerp * iso.ny;
  const camZ = 5.8;
  const k = camZ / (camZ - zHeight);
  return [wx * k, wy * k];
}

/**
 * Exact 2D affine matrix [a, b, c, d, tx, ty] for fast Canvas ctx.transform rendering
 * of rotations, translations, and orthographic 3D folds on high-polygon prototypes.
 * Maps world (x, y) -> (a*x + c*y + tx, b*x + d*y + ty).
 */
export function relIsoAffine2D(iso, e) {
  if (iso.type === "trans") {
    return [1, 0, 0, 1, iso.vx * e, iso.vy * e];
  }
  if (iso.type === "rot") {
    const rad = (iso.deg * e * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const tx = iso.cx - c * iso.cx + s * iso.cy;
    const ty = iso.cy - s * iso.cx - c * iso.cy;
    return [c, s, -s, c, tx, ty];
  }
  const cp = Math.cos(Math.PI * e);
  const ux = iso.ux, uy = iso.uy, nx = iso.nx, ny = iso.ny;
  const a = ux * ux + cp * nx * nx;
  const b = ux * uy + cp * nx * ny;
  const c = ux * uy + cp * nx * ny;
  const d = uy * uy + cp * ny * ny;
  const sx = iso.slide * e * ux;
  const sy = iso.slide * e * uy;
  const tx = iso.ax + sx - (a * iso.ax + c * iso.ay);
  const ty = iso.ay + sy - (b * iso.ax + d * iso.ay);
  return [a, b, c, d, tx, ty];
}

function makeMove(motions, from, to, opts = {}) {
  return {
    from,
    to,
    iso: computeRelIsometry(motions[from], motions[to], opts.angleDeg ?? null),
    startFrac: opts.startFrac ?? 0,
    endFrac: opts.endFrac ?? 1,
    showSpoke: Boolean(opts.showSpoke),
    showArc: Boolean(opts.showArc),
    showGlideArrow: opts.showGlideArrow ?? false,
  };
}

function finalizeTimeline(spec) {
  const {
    paradigm,
    seeds,
    acts,
    introHold = 0.75,
    fadeOut = 0.65,
    seedHold = 0.45,
    outroHold = 1.6,
  } = spec;
  const segments = [];
  let t = 0;

  // 1. Full assembled hold
  segments.push({ kind: "full_hold", t0: t, t1: (t += introHold) });
  // 2. Fade non-seed parts to ghost
  segments.push({ kind: "fade_to_seed", t0: t, t1: (t += fadeOut) });
  // 3. Seed contemplation pause (lets multi-component prototypes register as one rigid body)
  if (seedHold > 0) {
    segments.push({ kind: "seed_hold", t0: t, t1: (t += seedHold) });
  }

  // 4. Ordered mathematical acts
  for (let ai = 0; ai < acts.length; ai++) {
    const act = acts[ai];
    const dur = act.duration ?? 1.65;
    segments.push({ kind: "act", actIndex: ai, act, t0: t, t1: (t += dur) });
    const hold = act.holdAfter ?? 0.38;
    if (hold > 0) {
      segments.push({ kind: "act_hold", actIndex: ai, act, t0: t, t1: (t += hold) });
    }
  }

  // 5. Tour fades back to full; progressive already has all k parts locked in place
  if (paradigm === "tour") {
    segments.push({ kind: "fade_to_full", t0: t, t1: (t += fadeOut) });
  }
  segments.push({ kind: "full_hold", t0: t, t1: (t += outroHold) });

  return {
    paradigm,
    seeds: [...seeds],
    acts,
    segments,
    totalSec: t,
  };
}

/**
 * Evaluate choreography state at normalized time u in [0, 1].
 * Returns:
 *   - isFull, ghostMix, revealed (Set<number>)
 *   - dimmedSources: Map<number, number> (partIdx -> lighten weight in [0, 0.36])
 *   - moving: Array<{ from, to, iso, e, colorU, showSpoke, showArc, showGlideArrow }>
 *   - centers: Array<{ cx, cy, alpha }>
 *   - axes: Array<{ ax, ay, ux, uy, alpha }>
 *   - glideArrows: Array<{ ax, ay, ux, uy, slide, e, alpha }>
 *   - stage: { index, total, count, label_en, label_zh } | null
 */
export function evalChoreography(choreo, u) {
  const clamped = Math.max(0, Math.min(1, u));
  const sec = clamped * choreo.totalSec;
  const revealed = new Set(choreo.seeds);
  const dimmedSources = new Map();

  let seg = choreo.segments[choreo.segments.length - 1];
  for (let i = 0; i < choreo.segments.length; i++) {
    if (sec <= choreo.segments[i].t1 + 1e-9) {
      seg = choreo.segments[i];
      break;
    }
  }

  if (seg.kind === "full_hold") {
    return {
      isFull: true,
      ghostMix: 0,
      revealed,
      dimmedSources,
      moving: [],
      centers: [],
      axes: [],
      glideArrows: [],
      stage: null,
    };
  }

  const local = Math.max(0, Math.min(1, (sec - seg.t0) / Math.max(1e-6, seg.t1 - seg.t0)));

  if (seg.kind === "fade_to_seed") {
    return {
      isFull: false,
      ghostMix: ease5(local),
      revealed,
      dimmedSources,
      moving: [],
      centers: [],
      axes: [],
      glideArrows: [],
      stage: {
        index: 0,
        total: choreo.acts.length,
        count: revealed.size,
        label_en: "Single prototype",
        label_zh: "单独一份原型",
      },
    };
  }

  if (seg.kind === "seed_hold") {
    // Gently pre-fade cues for Act 0 if Act 0 is a reflection/glide or off-center rotation
    const axes = [];
    const centers = [];
    const firstAct = choreo.acts[0];
    if (firstAct && firstAct.showCues !== false && local > 0.55) {
      const leadAlpha = ease5((local - 0.55) / 0.45) * 0.7;
      collectPreCues(firstAct, leadAlpha, centers, axes);
    }
    return {
      isFull: false,
      ghostMix: 1,
      revealed,
      dimmedSources,
      moving: [],
      centers,
      axes,
      glideArrows: [],
      stage: {
        index: 0,
        total: choreo.acts.length,
        count: revealed.size,
        label_en: "Single prototype",
        label_zh: "单独一份原型",
      },
    };
  }

  if (seg.kind === "fade_to_full") {
    if (choreo.paradigm === "tour") {
      const lastAct = choreo.acts[choreo.acts.length - 1];
      if (lastAct && lastAct.moves.length) {
        revealed.clear();
        revealed.add(lastAct.moves[0].to);
      }
    }
    return {
      isFull: false,
      ghostMix: 1 - ease5(local),
      revealed,
      dimmedSources,
      moving: [],
      centers: [],
      axes: [],
      glideArrows: [],
      stage: null,
    };
  }

  const curIdx = seg.actIndex;
  if (choreo.paradigm === "progressive") {
    for (let i = 0; i < curIdx; i++) {
      for (const mv of choreo.acts[i].moves) revealed.add(mv.to);
    }
  } else {
    revealed.clear();
    if (seg.kind === "act_hold") {
      for (const mv of seg.act.moves) revealed.add(mv.to);
    }
  }

  if (seg.kind === "act_hold") {
    if (choreo.paradigm === "progressive") {
      for (const mv of seg.act.moves) revealed.add(mv.to);
    }
    // Gentle post-fade of previous act's cues & pre-fade of next act's cues
    const centers = [];
    const axes = [];
    if (seg.act.showCues !== false && local < 0.35) {
      const tailAlpha = (1 - ease5(local / 0.35)) * 0.7;
      collectPreCues(seg.act, tailAlpha, centers, axes);
    }
    const nextAct = choreo.acts[curIdx + 1];
    if (nextAct && nextAct.showCues !== false && local > 0.65) {
      const leadAlpha = ease5((local - 0.65) / 0.35) * 0.7;
      collectPreCues(nextAct, leadAlpha, centers, axes);
    }
    return {
      isFull: false,
      ghostMix: 1,
      revealed,
      dimmedSources,
      moving: [],
      centers,
      axes,
      glideArrows: [],
      stage: {
        index: curIdx + 1,
        total: choreo.acts.length,
        count: revealed.size,
        label_en: seg.act.label_en || "",
        label_zh: seg.act.label_zh || "",
      },
    };
  }

  // Active act
  const act = seg.act;
  const moving = [];
  const centers = [];
  const axes = [];
  const glideArrows = [];
  const seenCenter = new Set();
  const seenAxis = new Set();

  // Smooth cue envelope: already partially faded in from hold, stays solid through middle
  const fadeIn = Math.min(1, local / 0.14);
  const fadeOut = Math.min(1, (1 - local) / 0.14);
  const cueEnv = Math.max(0.7, Math.min(1, Math.min(fadeIn, fadeOut)));

  const doDimSources = choreo.paradigm === "progressive" && act.dimSources !== false;

  for (const mv of act.moves) {
    const span = Math.max(1e-4, mv.endFrac - mv.startFrac);
    const rawM = (local - mv.startFrac) / span;
    if (rawM <= 0) continue;
    if (rawM >= 1) {
      if (choreo.paradigm === "progressive") revealed.add(mv.to);
      continue;
    }
    const e = ease5(rawM);

    // Source softening pulse (matching dodecagon-motion.svg where originals softly pale during copy)
    if (doDimSources) {
      const pulse = Math.sin(Math.PI * rawM);
      const dimW = 0.28 * Math.pow(pulse, 0.75);
      const prev = dimmedSources.get(mv.from) || 0;
      if (dimW > prev) dimmedSources.set(mv.from, dimW);
    }

    // Smooth perceptual color transition (matches dodecagon-motion.svg; tour keeps crisp card flip)
    let colorU = e;
    if (choreo.paradigm === "tour") {
      if (mv.iso.type === "refl" || mv.iso.type === "glide") {
        colorU = e < 0.5 ? 0 : 1;
      } else {
        colorU = ease5(Math.max(0, Math.min(1, (rawM - 0.7) / 0.3)));
      }
    }

    moving.push({
      from: mv.from,
      to: mv.to,
      iso: mv.iso,
      e,
      colorU,
      showSpoke: mv.showSpoke,
      showArc: mv.showArc,
      showGlideArrow: mv.showGlideArrow || (mv.iso.type === "glide" && act.moves.length <= 3),
    });

    if (act.showCues !== false) {
      if (mv.iso.type === "rot" && centers.length < 6) {
        const ck = `${Math.round(mv.iso.cx * 100)},${Math.round(mv.iso.cy * 100)}`;
        if (!seenCenter.has(ck) && mv.iso.centerDist <= 1.25) {
          seenCenter.add(ck);
          centers.push({ cx: mv.iso.cx, cy: mv.iso.cy, alpha: cueEnv });
        }
      } else if ((mv.iso.type === "refl" || mv.iso.type === "glide") && axes.length < 6) {
        const ak = `${Math.round(mv.iso.angleDeg * 2)},${Math.round(mv.iso.ax * 100)},${Math.round(mv.iso.ay * 100)}`;
        if (!seenAxis.has(ak) && mv.iso.axisDist <= 0.98) {
          seenAxis.add(ak);
          axes.push({ ax: mv.iso.ax, ay: mv.iso.ay, ux: mv.iso.ux, uy: mv.iso.uy, alpha: cueEnv });
          if (mv.iso.type === "glide" && (mv.showGlideArrow || act.moves.length <= 3)) {
            glideArrows.push({
              fromIdx: mv.from,
              ax: mv.iso.ax,
              ay: mv.iso.ay,
              ux: mv.iso.ux,
              uy: mv.iso.uy,
              slide: mv.iso.slide,
              e,
              alpha: cueEnv,
            });
          }
        }
      }
    }
  }

  return {
    isFull: false,
    ghostMix: 1,
    revealed,
    dimmedSources,
    moving,
    centers,
    axes,
    glideArrows,
    stage: {
      index: curIdx + 1,
      total: choreo.acts.length,
      count: revealed.size,
      label_en: act.label_en || "",
      label_zh: act.label_zh || "",
    },
  };
}

function collectPreCues(act, alpha, centers, axes) {
  const seenC = new Set();
  const seenA = new Set();
  for (const mv of act.moves) {
    if (mv.iso.type === "rot" && centers.length < 6 && mv.iso.centerDist <= 1.25) {
      const ck = `${Math.round(mv.iso.cx * 100)},${Math.round(mv.iso.cy * 100)}`;
      if (!seenC.has(ck)) {
        seenC.add(ck);
        centers.push({ cx: mv.iso.cx, cy: mv.iso.cy, alpha });
      }
    } else if ((mv.iso.type === "refl" || mv.iso.type === "glide") && axes.length < 6 && mv.iso.axisDist <= 0.98) {
      const ak = `${Math.round(mv.iso.angleDeg * 2)},${Math.round(mv.iso.ax * 100)},${Math.round(mv.iso.ay * 100)}`;
      if (!seenA.has(ak)) {
        seenA.add(ak);
        axes.push({ ax: mv.iso.ax, ay: mv.iso.ay, ux: mv.iso.ux, uy: mv.iso.uy, alpha });
      }
    }
  }
}

/* =========================================================================
 * Priority 9 Flagship & Signature Choreographies (Verified Against Geometry)
 * ========================================================================= */

// (1) dodecagon-9-dtq: Exact dodecagon-motion.svg choreography (1 -> 2 -> 3 -> 6 -> 9)
function buildDodecagon9(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.45,
    outroHold: 1.7,
    acts: [
      {
        duration: 1.75,
        holdAfter: 0.28,
        label_en: "1 → 2 · Rotate −120° about center",
        label_zh: "1 → 2 · 绕中心顺时针转 120°",
        moves: [makeMove(motions, 0, 6, { angleDeg: -120, showSpoke: true })],
      },
      {
        duration: 1.75,
        holdAfter: 0.58,
        label_en: "2 → 3 · Rotate −120° about center",
        label_zh: "2 → 3 · 再绕中心顺时针转 120°",
        moves: [makeMove(motions, 6, 3, { angleDeg: -120, showSpoke: true })],
      },
      {
        duration: 1.95,
        holdAfter: 0.65,
        label_en: "3 → 6 · Reflect all three simultaneously",
        label_zh: "3 → 6 · 三份同时沿镜轴翻面",
        moves: [
          makeMove(motions, 0, 1),
          makeMove(motions, 3, 4),
          makeMove(motions, 6, 7),
        ],
      },
      {
        duration: 2.15,
        holdAfter: 0.35,
        label_en: "6 → 9 · Rotate −90° about three marked centers",
        label_zh: "6 → 9 · 三份同时绕各自旋心顺时针转 90°",
        moves: [
          makeMove(motions, 3, 2, { angleDeg: -90, showSpoke: true, showArc: true }),
          makeMove(motions, 6, 5, { angleDeg: -90, showSpoke: true, showArc: true }),
          makeMove(motions, 0, 8, { angleDeg: -90, showSpoke: true, showArc: true }),
        ],
      },
    ],
  });
}

// (2) gallery-12-18-pair: Folding-fan choreography (1 -> 3 -> 6 -> 9 -> 12 -> 15 -> 18)
function buildGallery1218Pair(motions) {
  const acts = [
    {
      duration: 1.5,
      holdAfter: 0.62,
      showCues: false,
      label_en: "1 → 3 · Translate symmetrically to both sides",
      label_zh: "1 → 3 · 从中间折带同时向两侧平移",
      moves: [
        makeMove(motions, 1, 0),
        makeMove(motions, 1, 2),
      ],
    },
  ];
  // Five successive +30° central fan sweeps, smoothly accelerating like an opening folding fan
  const durs = [1.55, 1.38, 1.22, 1.10, 1.00];
  const holds = [0.34, 0.28, 0.24, 0.22, 0.40];
  for (let g = 0; g < 5; g++) {
    const a = g * 3;
    const b = (g + 1) * 3;
    const before = (g + 1) * 3;
    const after = (g + 2) * 3;
    acts.push({
      duration: durs[g],
      holdAfter: holds[g],
      showCues: true,
      label_en: `${before} → ${after} · Fan sweep +30°`,
      label_zh: `${before} → ${after} · 整组三份绕中心旋转 30°`,
      moves: [
        makeMove(motions, a, b, { angleDeg: 30 }),
        makeMove(motions, a + 1, b + 1, { angleDeg: 30, showSpoke: g === 0 }),
        makeMove(motions, a + 2, b + 2, { angleDeg: 30 }),
      ],
    });
  }
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [1],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.5,
    outroHold: 1.7,
    acts,
  });
}

// (3) gallery-12-18-three: Angle-halving 1 -> 3 -> 6 -> 12 -> 18 with dramatic void pause
function buildGallery1218Three(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.5,
    outroHold: 1.75,
    acts: [
      {
        duration: 1.75,
        holdAfter: 0.45,
        label_en: "1 → 3 · Rotate ±120° about center",
        label_zh: "1 → 3 · 同时绕中心旋转 ±120°",
        moves: [
          makeMove(motions, 0, 4, { angleDeg: 120, showSpoke: true }),
          makeMove(motions, 0, 8, { angleDeg: -120, showSpoke: true }),
        ],
      },
      {
        duration: 1.65,
        holdAfter: 0.45,
        label_en: "3 → 6 · Halve angle: rotate +60°",
        label_zh: "3 → 6 · 转角减半: 三份同时旋转 60°",
        moves: [
          makeMove(motions, 0, 2, { angleDeg: 60 }),
          makeMove(motions, 4, 6, { angleDeg: 60 }),
          makeMove(motions, 8, 10, { angleDeg: 60 }),
        ],
      },
      {
        duration: 1.55,
        holdAfter: 1.05, // Longer hold so the six symmetric voids shine clearly
        label_en: "6 → 12 · Halve angle: rotate +30° (revealing six voids)",
        label_zh: "6 → 12 · 转角再减半: 六份同时旋转 30° (留出六个对称缺口)",
        moves: [
          makeMove(motions, 0, 1, { angleDeg: 30 }),
          makeMove(motions, 2, 3, { angleDeg: 30 }),
          makeMove(motions, 4, 5, { angleDeg: 30 }),
          makeMove(motions, 6, 7, { angleDeg: 30 }),
          makeMove(motions, 8, 9, { angleDeg: 30 }),
          makeMove(motions, 10, 11, { angleDeg: 30 }),
        ],
      },
      {
        duration: 1.85,
        holdAfter: 0.35,
        showCues: false,
        label_en: "12 → 18 · Translate six copies into the warm voids",
        label_zh: "12 → 18 · 六份同时平移填满暖色缺口",
        moves: [
          makeMove(motions, 0, 12),
          makeMove(motions, 2, 13),
          makeMove(motions, 4, 14),
          makeMove(motions, 6, 15),
          makeMove(motions, 8, 16),
          makeMove(motions, 10, 17),
        ],
      },
    ],
  });
}

// (4) dodecagon-16-kermanx-compact & connected: Doubling 1 -> 2 -> 4 -> 8 -> 16
function buildDodecagon16Kermanx(motions, isConnected = false) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: isConnected ? 0.85 : 0.55,
    outroHold: 1.75,
    acts: [
      {
        duration: 1.65,
        holdAfter: 0.42,
        label_en: "1 → 2 · Rotate 180° about center",
        label_zh: "1 → 2 · 绕中心旋转 180°",
        moves: [makeMove(motions, 0, 4, { angleDeg: 180, showSpoke: true })],
      },
      {
        duration: 1.65,
        holdAfter: 0.48,
        label_en: "2 → 4 · Rotate +90° about center",
        label_zh: "2 → 4 · 两份同时绕中心旋转 90°",
        moves: [
          makeMove(motions, 0, 2, { angleDeg: 90, showSpoke: true }),
          makeMove(motions, 4, 6, { angleDeg: 90, showSpoke: true }),
        ],
      },
      {
        duration: 2.05,
        holdAfter: 0.72,
        label_en: "4 → 8 · Rotate −60° about four distinct centers",
        label_zh: "4 → 8 · 四份同时绕四个不同旋心转 −60°",
        moves: [
          makeMove(motions, 2, 1, { angleDeg: -60, showSpoke: true, showArc: true }),
          makeMove(motions, 4, 3, { angleDeg: -60, showSpoke: true, showArc: true }),
          makeMove(motions, 6, 5, { angleDeg: -60, showSpoke: true, showArc: true }),
          makeMove(motions, 0, 7, { angleDeg: -60, showSpoke: true, showArc: true }),
        ],
      },
      {
        duration: 2.1,
        holdAfter: 0.38,
        label_en: "8 → 16 · Reflect all eight across the 15° axis",
        label_zh: "8 → 16 · 八份同时沿 15° 镜轴翻面",
        moves: Array.from({ length: 8 }, (_, i) => makeMove(motions, i, i + 8)),
      },
    ],
  });
}

// (5) gallery-12-20-seven: 1 -> 2 -> 4 -> 12 -> 16 -> 20
function buildGallery1220Seven(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.55,
    outroHold: 1.75,
    acts: [
      {
        duration: 1.55,
        holdAfter: 0.35,
        label_en: "1 → 2 · Rotate 180° about center",
        label_zh: "1 → 2 · 绕中心旋转 180°",
        moves: [makeMove(motions, 0, 6, { angleDeg: 180, showSpoke: true })],
      },
      {
        duration: 1.55,
        holdAfter: 0.42,
        label_en: "2 → 4 · Rotate +90° about center",
        label_zh: "2 → 4 · 两份同时绕中心旋转 90°",
        moves: [
          makeMove(motions, 0, 3, { angleDeg: 90 }),
          makeMove(motions, 6, 9, { angleDeg: 90 }),
        ],
      },
      {
        duration: 1.75,
        holdAfter: 0.78,
        label_en: "4 → 12 · Fan ±30° from all four axes",
        label_zh: "4 → 12 · 四份同时向两侧旋转 ±30°",
        moves: [
          makeMove(motions, 0, 1, { angleDeg: 30 }),
          makeMove(motions, 0, 11, { angleDeg: -30 }),
          makeMove(motions, 3, 4, { angleDeg: 30 }),
          makeMove(motions, 3, 2, { angleDeg: -30 }),
          makeMove(motions, 6, 7, { angleDeg: 30 }),
          makeMove(motions, 6, 5, { angleDeg: -30 }),
          makeMove(motions, 9, 10, { angleDeg: 30 }),
          makeMove(motions, 9, 8, { angleDeg: -30 }),
        ],
      },
      {
        duration: 1.65,
        holdAfter: 0.58,
        showCues: false,
        label_en: "12 → 16 · Translate four copies into the core",
        label_zh: "12 → 16 · 四份分别平移补入核心",
        moves: [
          makeMove(motions, 0, 12),
          makeMove(motions, 3, 14),
          makeMove(motions, 6, 16),
          makeMove(motions, 9, 18),
        ],
      },
      {
        duration: 1.95,
        holdAfter: 0.35,
        label_en: "16 → 20 · Reflect across horizontal and vertical axes",
        label_zh: "16 → 20 · 沿水平与竖直镜轴同时翻面",
        moves: [
          makeMove(motions, 12, 13),
          makeMove(motions, 14, 15),
          makeMove(motions, 16, 17),
          makeMove(motions, 18, 19),
        ],
      },
    ],
  });
}

// (6) pentagon-15-kuyanov (Fedor Kuyanov): Double glide reflection -> pure translation (1 -> 2 -> 3 -> 9 -> 15)
function buildPentagon15Kuyanov(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.5,
    outroHold: 1.75,
    acts: [
      {
        duration: 1.9,
        holdAfter: 0.45,
        label_en: "1 → 2 · First glide reflection",
        label_zh: "1 → 2 · 第一次滑移反射 (平移 + 翻面)",
        moves: [makeMove(motions, 0, 1, { showGlideArrow: true })],
      },
      {
        duration: 1.9,
        holdAfter: 0.95, // Longer hold so the viewer observes that two identical glides yield a pure translation!
        label_en: "2 → 3 · Repeat exact glide (net result: pure translation)",
        label_zh: "2 → 3 · 重复同一滑移反射 (两次合成恰为纯平移)",
        moves: [makeMove(motions, 1, 2, { showGlideArrow: true })],
      },
      {
        duration: 1.7,
        holdAfter: 0.42,
        label_en: "3 → 9 · Rotate the triple ±72° to both sides",
        label_zh: "3 → 9 · 整组三份同时向两侧旋转 ±72°",
        moves: [
          makeMove(motions, 0, 3, { angleDeg: 72 }),
          makeMove(motions, 1, 4, { angleDeg: 72 }),
          makeMove(motions, 2, 5, { angleDeg: 72 }),
          makeMove(motions, 0, 12, { angleDeg: -72 }),
          makeMove(motions, 1, 13, { angleDeg: -72 }),
          makeMove(motions, 2, 14, { angleDeg: -72 }),
        ],
      },
      {
        duration: 1.6,
        holdAfter: 0.35,
        label_en: "9 → 15 · Step ±72° once more to complete the pentagon",
        label_zh: "9 → 15 · 两侧再各旋转 72° 填满正五边形",
        moves: [
          makeMove(motions, 3, 6, { angleDeg: 72 }),
          makeMove(motions, 4, 7, { angleDeg: 72 }),
          makeMove(motions, 5, 8, { angleDeg: 72 }),
          makeMove(motions, 12, 9, { angleDeg: -72 }),
          makeMove(motions, 13, 10, { angleDeg: -72 }),
          makeMove(motions, 14, 11, { angleDeg: -72 }),
        ],
      },
    ],
  });
}

// (7) pentagon-15-dtq: 4 far-apart interior components per part (1 -> 3 -> 5 -> 10 -> 15)
function buildPentagon15Dtq(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.95, // Highlight all four far-apart interior components moving as one rigid part
    outroHold: 1.75,
    acts: [
      {
        duration: 1.65,
        holdAfter: 0.38,
        label_en: "1 → 3 · Rotate ±72° (four components move rigidly together)",
        label_zh: "1 → 3 · 四个分散分支整体旋转 ±72°",
        moves: [
          makeMove(motions, 0, 1, { angleDeg: 72, showSpoke: true }),
          makeMove(motions, 0, 4, { angleDeg: -72, showSpoke: true }),
        ],
      },
      {
        duration: 1.55,
        holdAfter: 0.55,
        label_en: "3 → 5 · Complete the five-fold base orbit",
        label_zh: "3 → 5 · 两侧再转 ±72° 完成五重基准轨道",
        moves: [
          makeMove(motions, 1, 2, { angleDeg: 72 }),
          makeMove(motions, 4, 3, { angleDeg: -72 }),
        ],
      },
      {
        duration: 2.0,
        holdAfter: 0.68,
        label_en: "5 → 10 · Reflect all five parts across symmetry axes",
        label_zh: "5 → 10 · 五份同时沿对称轴翻面",
        moves: [
          makeMove(motions, 0, 10),
          makeMove(motions, 1, 11),
          makeMove(motions, 2, 12),
          makeMove(motions, 3, 13),
          makeMove(motions, 4, 14),
        ],
      },
      {
        duration: 1.85,
        holdAfter: 0.35,
        showCues: false,
        label_en: "10 → 15 · Translate all five base parts simultaneously",
        label_zh: "10 → 15 · 五份同时平移填入剩余空位",
        moves: [
          makeMove(motions, 0, 5),
          makeMove(motions, 1, 6),
          makeMove(motions, 2, 7),
          makeMove(motions, 3, 8),
          makeMove(motions, 4, 9),
        ],
      },
    ],
  });
}

// (8) pentagon-30-dtq: Five-petal flower with 45 components per part (1 -> 2 -> 3 -> 6 -> 12 -> 18 -> 24 -> 30)
function buildPentagon30Dtq(motions) {
  const petals = [
    [3, 13, 23, 7, 17, 27], // Petal 1: Emerald green (top)
    [2, 12, 22, 6, 16, 26], // Petal 2: Gold (-72°)
    [1, 11, 21, 5, 15, 25], // Petal 3: Indigo (-144°)
    [0, 10, 20, 9, 19, 29], // Petal 4: Vermilion (-216°)
    [4, 14, 24, 8, 18, 28], // Petal 5: Peacock teal (-288°)
  ];
  const acts = [
    {
      duration: 1.45,
      holdAfter: 0.32,
      showCues: false,
      label_en: "1 → 2 · First translation (all 45 components move together)",
      label_zh: "1 → 2 · 45 个内部分支整体平移一步",
      moves: [makeMove(motions, 3, 13)],
    },
    {
      duration: 1.35,
      holdAfter: 0.48,
      showCues: false,
      label_en: "2 → 3 · Second identical translation",
      label_zh: "2 → 3 · 再沿同方向平移一步",
      moves: [makeMove(motions, 13, 23)],
    },
    {
      duration: 1.95,
      holdAfter: 0.95, // Longer hold so the complete first emerald petal shines
      showCues: true,
      label_en: "3 → 6 · Reflect across vertical axis (first petal complete)",
      label_zh: "3 → 6 · 沿竖直对称轴同时翻面 (第一瓣翡翠花成形)",
      moves: [
        makeMove(motions, 3, 7),
        makeMove(motions, 13, 17),
        makeMove(motions, 23, 27),
      ],
    },
  ];

  const petalNamesEn = ["gold", "indigo", "vermilion", "peacock"];
  const petalNamesZh = ["金黄", "靛蓝", "朱红", "孔雀蓝"];
  const durs = [1.75, 1.55, 1.40, 1.30];
  const holds = [0.42, 0.35, 0.32, 0.42];
  for (let p = 0; p < 4; p++) {
    const src = petals[p];
    const dst = petals[p + 1];
    const before = (p + 1) * 6;
    const after = (p + 2) * 6;
    acts.push({
      duration: durs[p],
      holdAfter: holds[p],
      showCues: true,
      label_en: `${before} → ${after} · Rotate petal −72° (${petalNamesEn[p]} petal)`,
      label_zh: `${before} → ${after} · 整瓣顺时针旋转 72° (${petalNamesZh[p]}花瓣)`,
      moves: src.map((from, i) => makeMove(motions, from, dst[i], { angleDeg: -72 })),
    });
  }

  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [3],
    introHold: 0.9,
    fadeOut: 0.65,
    seedHold: 0.95, // Let the viewer spot the distant mosaic fragments belonging to part #3!
    outroHold: 1.85,
    acts,
  });
}

/* =========================================================================
 * Classic Flagship & Family Choreographies
 * ========================================================================= */

function buildPentagon4Tour(motions) {
  return finalizeTimeline({
    paradigm: "tour",
    seeds: [2],
    introHold: 0.75,
    fadeOut: 0.65,
    seedHold: 0.35,
    outroHold: 1.1,
    acts: [
      { duration: 1.8, holdAfter: 0.5, label_en: "Reflect across vertical axis", label_zh: "沿竖直镜轴翻面", moves: [makeMove(motions, 2, 0)] },
      { duration: 2.15, holdAfter: 0.5, label_en: "Rotate +144° about marked center", label_zh: "绕标出旋心旋转 144°", moves: [makeMove(motions, 0, 1, { showSpoke: true, showArc: true })] },
      { duration: 1.8, holdAfter: 0.5, label_en: "Reflect across vertical axis", label_zh: "沿竖直镜轴翻面", moves: [makeMove(motions, 1, 3)] },
      { duration: 2.15, holdAfter: 0.5, label_en: "Rotate +144° about marked center", label_zh: "绕标出旋心旋转 144°", moves: [makeMove(motions, 3, 2, { showSpoke: true, showArc: true })] },
    ],
  });
}

function buildOctagon6(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.55,
    outroHold: 1.65,
    acts: [
      { duration: 1.75, holdAfter: 0.42, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°", moves: [makeMove(motions, 0, 1, { angleDeg: 180, showSpoke: true })] },
      {
        duration: 1.9,
        holdAfter: 0.55,
        label_en: "2 → 4 · Reflect across horizontal axis",
        label_zh: "2 → 4 · 两份同时沿水平镜轴翻面",
        moves: [makeMove(motions, 0, 2), makeMove(motions, 1, 3)],
      },
      {
        duration: 2.1,
        holdAfter: 0.35,
        label_en: "4 → 6 · Rotate +45° about two marked centers",
        label_zh: "4 → 6 · 两份同时绕各自旋心转 45°",
        moves: [
          makeMove(motions, 0, 4, { angleDeg: 45, showSpoke: true, showArc: true }),
          makeMove(motions, 1, 5, { angleDeg: 45, showSpoke: true, showArc: true }),
        ],
      },
    ],
  });
}

function buildPatrakeev35(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.55,
    outroHold: 1.5,
    acts: [
      { duration: 1.55, holdAfter: 0.38, label_en: "1 → 2 · Reflect across vertical altitude", label_zh: "1 → 2 · 沿竖直高线翻面", moves: [makeMove(motions, 0, 1)] },
      { duration: 1.55, holdAfter: 0.38, label_en: "2 → 3 · Rotate −120° about center", label_zh: "2 → 3 · 绕中心旋转 −120°", moves: [makeMove(motions, 0, 3, { angleDeg: -120, showSpoke: true })] },
      { duration: 1.35, holdAfter: 0.38, showCues: false, label_en: "3 → 4 · Pure lattice translation", label_zh: "3 → 4 · 沿格向量纯平移", moves: [makeMove(motions, 0, 2)] },
      { duration: 1.7, holdAfter: 0.3, label_en: "4 → 5 · Rotate +120° about interior center", label_zh: "4 → 5 · 绕内部旋心旋转 120°", moves: [makeMove(motions, 2, 4, { angleDeg: 120, showSpoke: true, showArc: true })] },
    ],
  });
}

function buildKuyanovHex5(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.5,
    outroHold: 1.5,
    acts: [
      { duration: 1.75, holdAfter: 0.5, label_en: "1 → 2 · Reflect across 120° diagonal", label_zh: "1 → 2 · 沿 120° 对角线翻面", moves: [makeMove(motions, 0, 3)] },
      {
        duration: 2.05,
        holdAfter: 0.35,
        label_en: "2 → 5 · Three rotations (+60°, −60°, 180°)",
        label_zh: "2 → 5 · 同时旋转 +60°, −60°, 180°",
        moves: [
          makeMove(motions, 3, 1, { angleDeg: 60, showSpoke: true, showArc: true }),
          makeMove(motions, 3, 4, { angleDeg: -60, showSpoke: true, showArc: true }),
          makeMove(motions, 3, 2, { angleDeg: 180, showSpoke: true }),
        ],
      },
    ],
  });
}

function buildKuyanovHex7(motions) {
  let bestP3 = 6;
  let bestScore = Infinity;
  for (const cand of [0, 1, 4, 5, 6]) {
    const iso = computeRelIsometry(motions[cand], motions[3]);
    const sc = iso.type === "refl" ? iso.axisDist : iso.type === "rot" ? 0.5 + iso.centerDist : 2 + (iso.slide ? Math.abs(iso.slide) : 1);
    if (sc < bestScore) { bestScore = sc; bestP3 = cand; }
  }
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.5,
    outroHold: 1.5,
    acts: [
      { duration: 1.5, holdAfter: 0.25, label_en: "1 → 2 · Rotate +120° about center", label_zh: "1 → 2 · 绕中心旋转 120°", moves: [makeMove(motions, 0, 1, { angleDeg: 120, showSpoke: true })] },
      { duration: 1.5, holdAfter: 0.45, label_en: "2 → 3 · Rotate +120° about center", label_zh: "2 → 3 · 再绕中心旋转 120°", moves: [makeMove(motions, 1, 6, { angleDeg: 120, showSpoke: true })] },
      {
        duration: 1.75,
        holdAfter: 0.45,
        label_en: "3 → 5 · Translate and half-turn",
        label_zh: "3 → 5 · 平移与 180° 旋转",
        moves: [makeMove(motions, 0, 5), makeMove(motions, 0, 4, { angleDeg: 180, showSpoke: true })],
      },
      {
        duration: 1.9,
        holdAfter: 0.35,
        label_en: "5 → 7 · Reflections complete the hexagon",
        label_zh: "5 → 7 · 反射补全正六边形",
        moves: [makeMove(motions, 1, 2), makeMove(motions, bestP3, 3)],
      },
    ],
  });
}

function buildGuzenkoTri15(motions) {
  const seeds3 = [1, 6, 14];
  const restMoves = [];
  for (let i = 0; i < motions.length; i++) {
    if ([0, 12, 13, 1, 6, 14].includes(i)) continue;
    let parent = seeds3[0];
    for (const s of seeds3) {
      const iso = computeRelIsometry(motions[s], motions[i]);
      if (iso.type === "trans") { parent = s; break; }
    }
    restMoves.push(makeMove(motions, parent, i));
  }
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.55,
    outroHold: 1.5,
    acts: [
      {
        duration: 1.65,
        holdAfter: 0.4,
        label_en: "1 → 3 · Rotate ±120° about center",
        label_zh: "1 → 3 · 绕中心旋转 ±120°",
        moves: [
          makeMove(motions, 0, 12, { angleDeg: 120, showSpoke: true }),
          makeMove(motions, 0, 13, { angleDeg: -120, showSpoke: true }),
        ],
      },
      {
        duration: 1.8,
        holdAfter: 0.5,
        label_en: "3 → 6 · Reflect across the three altitudes",
        label_zh: "3 → 6 · 三份同时沿高线翻面",
        moves: [makeMove(motions, 0, 6), makeMove(motions, 12, 1), makeMove(motions, 13, 14)],
      },
      {
        duration: 1.85,
        holdAfter: 0.35,
        showCues: false,
        label_en: "6 → 15 · Lattice translations fill the triangle",
        label_zh: "6 → 15 · 九次格平移填满正三角形",
        moves: restMoves,
      },
    ],
  });
}

function buildParamHex2m(motions) {
  const m = motions.length / 2;
  const acts = [];
  if (m > 1) {
    const transMoves = [];
    for (let j = 1; j < m; j++) {
      const sf = ((j - 1) / m) * 0.48;
      const ef = Math.min(1, sf + 0.52);
      transMoves.push(makeMove(motions, 0, j, { startFrac: sf, endFrac: ef }));
    }
    acts.push({
      duration: 1.85,
      holdAfter: 0.5,
      showCues: false,
      label_en: `1 → ${m} · Parallel translations along one half`,
      label_zh: `1 → ${m} · 沿半边依次平移`,
      moves: transMoves,
    });
  }
  const reflMoves = [];
  for (let j = 0; j < m; j++) reflMoves.push(makeMove(motions, j, m + j));
  acts.push({
    duration: 2.0,
    holdAfter: 0.35,
    label_en: `${m} → ${2 * m} · Reflect across the 60° diagonal`,
    label_zh: `${m} → ${2 * m} · 沿 60° 对角线整体翻面`,
    moves: reflMoves,
  });
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.75,
    fadeOut: 0.55,
    seedHold: 0.4,
    outroHold: 1.5,
    acts,
  });
}

function buildParamHexTs2(geom, partCenters) {
  const motions = geom.motions;
  const match = /^param-hex-ts2-(\d+)-(\d+)$/.exec(geom.id || "");
  if (!match) return null;
  const s = Number(match[1]);
  const t = Number(match[2]);
  const effS = s === 4 ? 2 : s;
  const effT = s === 4 ? 4 * t : t;
  const numHooks = effS * effS;
  if (numHooks * effT !== motions.length) return null;

  const hookRadii = [];
  for (let h = 0; h < numHooks; h++) {
    let sx = 0, sy = 0;
    for (let j = 0; j < effT; j++) {
      const c = partCenters[h * effT + j] || [0, 0];
      sx += c[0]; sy += c[1];
    }
    hookRadii.push({ h, r: Math.hypot(sx / effT, sy / effT), cx: sx / effT, cy: sy / effT });
  }
  hookRadii.sort((a, b) => a.r - b.r);
  const seedHook = hookRadii[0].h;

  const acts = [];
  if (effT > 1) {
    const sliceMoves = [];
    for (let j = 1; j < effT; j++) {
      const sf = ((j - 1) / effT) * 0.42;
      const ef = Math.min(1, sf + 0.58);
      sliceMoves.push(makeMove(motions, seedHook * effT, seedHook * effT + j, { startFrac: sf, endFrac: ef }));
    }
    acts.push({
      duration: 1.45,
      holdAfter: 0.35,
      showCues: false,
      label_en: `1 → ${effT} · Parallel slicing inside one hook`,
      label_zh: `1 → ${effT} · 单个钩形块内平行切分`,
      moves: sliceMoves,
    });
  }

  const remaining = hookRadii.slice(1);
  const numShells = numHooks <= 9 ? 2 : numHooks <= 36 ? 3 : 4;
  const litHooks = [seedHook];
  const perShell = Math.ceil(remaining.length / numShells);

  for (let sh = 0; sh < numShells; sh++) {
    const batch = remaining.slice(sh * perShell, (sh + 1) * perShell);
    if (!batch.length) continue;
    const moves = [];
    batch.sort((a, b) => Math.atan2(a.cy, a.cx) - Math.atan2(b.cy, b.cx));
    batch.forEach((item, bi) => {
      let bestParent = litHooks[0];
      let bestScore = Infinity;
      const mDst = motions[item.h * effT];
      for (const lh of litHooks) {
        const mSrc = motions[lh * effT];
        const iso = computeRelIsometry(mSrc, mDst);
        const dc = Math.hypot(item.cx - hookRadii.find((x) => x.h === lh).cx, item.cy - hookRadii.find((x) => x.h === lh).cy);
        let sc = dc;
        if (iso.type === "trans") sc *= 0.85;
        else if (iso.type === "rot") sc += Math.abs(iso.deg) / 240 + iso.centerDist * 0.35;
        else sc += 1.4;
        if (sc < bestScore) { bestScore = sc; bestParent = lh; }
      }
      const sf = batch.length > 1 ? (bi / batch.length) * 0.38 : 0;
      const ef = Math.min(1, sf + 0.62);
      for (let j = 0; j < effT; j++) {
        moves.push(makeMove(motions, bestParent * effT + j, item.h * effT + j, { startFrac: sf, endFrac: ef }));
      }
    });
    for (const item of batch) litHooks.push(item.h);
    acts.push({
      duration: sh === 0 ? 1.7 : 1.55,
      holdAfter: sh < numShells - 1 ? 0.25 : 0.3,
      showCues: numHooks <= 9 && sh === 0,
      label_en: `Shell ${sh + 1} · Expanding hook tiling`,
      label_zh: `第 ${sh + 1} 层环带 · 钩形铺砌扩展`,
      moves,
    });
  }

  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [seedHook * effT],
    introHold: 0.75,
    fadeOut: 0.55,
    seedHold: 0.4,
    outroHold: 1.5,
    acts,
  });
}

/* =========================================================================
 * General Automatic Symmetry-Group Decomposer (Fallback for Unlisted Cases)
 * ========================================================================= */

function findMotionMatch(motions, deg, reflect, tx, ty) {
  const normDeg = ((deg % 360) + 360) % 360;
  for (let i = 0; i < motions.length; i++) {
    const m = motions[i];
    if (Boolean(m.reflect) !== Boolean(reflect)) continue;
    let dd = Math.abs((((m.deg || 0) % 360) + 360) % 360 - normDeg);
    if (dd > 180) dd = 360 - dd;
    if (dd < 0.08 && Math.hypot((m.tx || 0) - tx, (m.ty || 0) - ty) < 1e-3) {
      return i;
    }
  }
  return -1;
}

function detectCentralRotationOrder(motions) {
  const k = motions.length;
  const divs = [];
  for (let m = k; m >= 2; m--) {
    if (k % m === 0) divs.push(m);
  }
  for (const m of divs) {
    const stepDeg = 360 / m;
    const rad = (stepDeg * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const perm = new Int32Array(k);
    let ok = true;
    for (let i = 0; i < k; i++) {
      const mo = motions[i];
      const ntx = c * (mo.tx || 0) - s * (mo.ty || 0);
      const nty = s * (mo.tx || 0) + c * (mo.ty || 0);
      const hit = findMotionMatch(motions, (mo.deg || 0) + stepDeg, mo.reflect, ntx, nty);
      if (hit === -1) { ok = false; break; }
      perm[i] = hit;
    }
    if (ok) return { order: m, perm };
  }
  return null;
}

function scoreIso(iso) {
  if (iso.type === "rot") {
    if (iso.centerDist < 0.02) return 0.1 + Math.abs(iso.deg) / 720;
    return 0.55 + iso.centerDist * 0.7 + Math.abs(iso.deg) / 360;
  }
  if (iso.type === "refl") return 0.25 + iso.axisDist * 0.5;
  if (iso.type === "trans") return 0.5 + iso.len * 0.5;
  return 0.85 + iso.axisDist * 0.4 + Math.abs(iso.slide) * 0.5;
}

function isoBucketKey(iso) {
  if (iso.type === "rot") {
    const cent = iso.centerDist < 0.03 ? "O" : "off";
    return `rot:${cent}:${Math.round(iso.deg / 3) * 3}`;
  }
  if (iso.type === "refl") return `refl:${iso.axisDist < 0.03 ? "O" : "off"}`;
  if (iso.type === "trans") return "trans";
  return `glide:${Math.round(Math.abs(iso.slide) * 20)}`;
}

function buildWaveActsForSubset(motions, subset, seedIdx) {
  const lit = new Set([seedIdx]);
  const remaining = new Set(subset);
  remaining.delete(seedIdx);
  const acts = [];

  while (remaining.size > 0 && acts.length < 6) {
    const bestFor = [];
    for (const dst of remaining) {
      let bestP = -1, bestIso = null, bestSc = Infinity;
      for (const src of lit) {
        const iso = computeRelIsometry(motions[src], motions[dst]);
        const sc = scoreIso(iso);
        if (sc < bestSc) { bestSc = sc; bestP = src; bestIso = iso; }
      }
      bestFor.push({ from: bestP, to: dst, iso: bestIso, score: bestSc, bucket: isoBucketKey(bestIso) });
    }

    const buckets = new Map();
    for (const item of bestFor) {
      if (!buckets.has(item.bucket)) buckets.set(item.bucket, []);
      buckets.get(item.bucket).push(item);
    }
    let chosenBucket = null;
    let bestBucketScore = Infinity;
    for (const [, arr] of buckets) {
      const minS = Math.min(...arr.map((x) => x.score));
      const rank = minS - Math.min(0.18, arr.length * 0.025);
      if (rank < bestBucketScore) { bestBucketScore = rank; chosenBucket = arr; }
    }

    const wave = acts.length >= 4 ? bestFor : chosenBucket;
    const moves = wave.map((w, wi) => ({
      from: w.from,
      to: w.to,
      iso: w.iso,
      startFrac: wave.length > 6 ? (wi / wave.length) * 0.35 : 0,
      endFrac: wave.length > 6 ? Math.min(1, (wi / wave.length) * 0.35 + 0.65) : 1,
      showSpoke: wave.length <= 3 && w.iso.type === "rot" && w.iso.centerDist < 0.7,
      showArc: wave.length <= 3 && w.iso.type === "rot" && w.iso.centerDist > 0.05 && w.iso.centerDist < 0.85,
      showGlideArrow: wave.length <= 2 && w.iso.type === "glide",
    }));
    for (const w of wave) {
      lit.add(w.to);
      remaining.delete(w.to);
    }
    acts.push({
      duration: wave.length === 1 ? 1.55 : 1.85,
      holdAfter: remaining.size > 0 ? 0.42 : 0.32,
      showCues: wave.length <= 6,
      moves,
    });
  }
  return acts;
}

function buildAutomaticChoreography(geom, partCenters) {
  const motions = geom.motions;
  const k = motions.length;
  if (k <= 1) {
    return finalizeTimeline({ paradigm: "progressive", seeds: [0], acts: [] });
  }
  const protoCount = geom.prototype ? geom.prototype.length : 1;
  const seedHold = protoCount >= 100 ? 1.05 : protoCount >= 10 ? 0.6 : 0.4;

  const rotSym = detectCentralRotationOrder(motions);
  if (rotSym && rotSym.order >= 3) {
    const m = rotSym.order;
    const perm = rotSym.perm;
    const r = k / m;

    const orbits = [];
    const visited = new Uint8Array(k);
    for (let i = 0; i < k; i++) {
      if (visited[i]) continue;
      const orb = [];
      let cur = i;
      for (let s = 0; s < m; s++) {
        visited[cur] = 1;
        orb.push(cur);
        cur = perm[cur];
      }
      orbits.push(orb);
    }

    const c0 = partCenters[0] || [1, 0];
    const sector0 = [0];
    for (let oi = 1; oi < orbits.length; oi++) {
      let best = orbits[oi][0], bestD = Infinity;
      for (const idx of orbits[oi]) {
        const ci = partCenters[idx] || [0, 0];
        const d = Math.hypot(ci[0] - c0[0], ci[1] - c0[1]);
        if (d < bestD) { bestD = d; best = idx; }
      }
      sector0.push(best);
    }

    const acts = [];
    if (r > 1 && r <= 12) {
      acts.push(...buildWaveActsForSubset(motions, sector0, 0));
    }

    const baseSector = (r > 1 && r <= 12) ? sector0 : [0];
    if (m <= 4 && r <= 12) {
      let prevSector = baseSector;
      const stepDeg = 360 / m;
      for (let step = 1; step < m; step++) {
        const nextSector = prevSector.map((idx) => perm[idx]);
        acts.push({
          duration: 1.5,
          holdAfter: step < m - 1 ? 0.25 : 0.35,
          showCues: true,
          moves: prevSector.map((from, bi) =>
            makeMove(motions, from, nextSector[bi], { angleDeg: stepDeg, showSpoke: bi === 0 })
          ),
        });
        prevSector = nextSector;
      }
    } else if (r <= 12) {
      const fanMoves = [];
      let curSector = baseSector;
      for (let step = 1; step < m; step++) {
        curSector = curSector.map((idx) => perm[idx]);
        let ang = (360 * step) / m;
        if (ang > 180) ang -= 360;
        const sf = ((step - 1) / (m - 1)) * 0.28;
        const ef = Math.min(1, sf + 0.72);
        for (let bi = 0; bi < baseSector.length; bi++) {
          fanMoves.push(
            makeMove(motions, baseSector[bi], curSector[bi], { angleDeg: ang, startFrac: sf, endFrac: ef })
          );
        }
      }
      acts.push({ duration: 2.2, holdAfter: 0.35, showCues: true, moves: fanMoves });
    }

    if (r <= 12) {
      return finalizeTimeline({
        paradigm: "progressive",
        seeds: [0],
        introHold: 0.75,
        fadeOut: 0.55,
        seedHold,
        outroHold: 1.5,
        acts,
      });
    }
  }

  const allIndices = Array.from({ length: k }, (_, i) => i);
  const acts = buildWaveActsForSubset(motions, allIndices, 0);
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.75,
    fadeOut: 0.55,
    seedHold,
    outroHold: 1.5,
    acts,
  });
}

/* =========================================================================
 * Bespoke Choreographies for All Remaining 40 Interactive Constructions
 * ========================================================================= */

// Octagon cousin of gallery-12-18-pair: 4 groups of 3 bent strips (1 -> 3 -> 6 -> 9 -> 12)
function buildGallery812Pair(motions) {
  const acts = [
    {
      duration: 1.45,
      holdAfter: 0.58,
      showCues: false,
      label_en: "1 → 3 · Translate symmetrically to both sides",
      label_zh: "1 → 3 · 从中间折带同时向两侧平移",
      moves: [makeMove(motions, 1, 0), makeMove(motions, 1, 2)],
    },
  ];
  const durs = [1.55, 1.35, 1.2];
  const holds = [0.35, 0.28, 0.38];
  for (let g = 0; g < 3; g++) {
    const a = g * 3, b = (g + 1) * 3;
    acts.push({
      duration: durs[g],
      holdAfter: holds[g],
      showCues: true,
      label_en: `${(g + 1) * 3} → ${(g + 2) * 3} · Fan sweep +45°`,
      label_zh: `${(g + 1) * 3} → ${(g + 2) * 3} · 整组三份绕中心旋转 45°`,
      moves: [
        makeMove(motions, a, b, { angleDeg: 45 }),
        makeMove(motions, a + 1, b + 1, { angleDeg: 45, showSpoke: g === 0 }),
        makeMove(motions, a + 2, b + 2, { angleDeg: 45 }),
      ],
    });
  }
  return finalizeTimeline({ paradigm: "progressive", seeds: [1], introHold: 0.8, fadeOut: 0.6, seedHold: 0.5, outroHold: 1.65, acts });
}

// Octagon cousin of gallery-12-18-three: angle-halving 1 -> 2 -> 4 -> 8 -> 12
function buildGallery812Three(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.5,
    outroHold: 1.65,
    acts: [
      { duration: 1.55, holdAfter: 0.38, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°", moves: [makeMove(motions, 0, 4, { angleDeg: 180, showSpoke: true })] },
      { duration: 1.55, holdAfter: 0.42, label_en: "2 → 4 · Halve angle: rotate +90°", label_zh: "2 → 4 · 转角减半: 同时旋转 90°", moves: [makeMove(motions, 0, 2, { angleDeg: 90 }), makeMove(motions, 4, 6, { angleDeg: 90 })] },
      {
        duration: 1.5,
        holdAfter: 0.98,
        label_en: "4 → 8 · Halve angle: rotate +45° (revealing four voids)",
        label_zh: "4 → 8 · 转角再减半: 四份同时旋转 45° (留出四个对称缺口)",
        moves: [0, 2, 4, 6].map((i) => makeMove(motions, i, i + 1, { angleDeg: 45 })),
      },
      {
        duration: 1.8,
        holdAfter: 0.35,
        showCues: false,
        label_en: "8 → 12 · Translate four copies into the warm voids",
        label_zh: "8 → 12 · 四份同时平移填满暖色缺口",
        moves: [0, 2, 4, 6].map((src, j) => makeMove(motions, src, 8 + j)),
      },
    ],
  });
}

// octagon-12-4454aa: 38 components, 8 central rotations {0,1,3,4,6,7,9,10} + 4 translations {2,5,8,11}
function buildOctagon124454aa(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.8,
    outroHold: 1.65,
    acts: [
      { duration: 1.55, holdAfter: 0.38, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°", moves: [makeMove(motions, 0, 6, { angleDeg: 180, showSpoke: true })] },
      { duration: 1.55, holdAfter: 0.42, label_en: "2 → 4 · Rotate +90° about center", label_zh: "2 → 4 · 两份同时旋转 90°", moves: [makeMove(motions, 0, 3, { angleDeg: 90 }), makeMove(motions, 6, 9, { angleDeg: 90 })] },
      {
        duration: 1.55,
        holdAfter: 0.9,
        label_en: "4 → 8 · Rotate +45° (revealing four voids)",
        label_zh: "4 → 8 · 四份同时旋转 45° (留出四个对称空位)",
        moves: [[0, 1], [3, 4], [6, 7], [9, 10]].map(([a, b]) => makeMove(motions, a, b, { angleDeg: 45 })),
      },
      {
        duration: 1.85,
        holdAfter: 0.35,
        showCues: false,
        label_en: "8 → 12 · Translate four copies to complete the octagon",
        label_zh: "8 → 12 · 四份同时平移补全正八边形",
        moves: [[0, 2], [3, 5], [6, 8], [9, 11]].map(([a, b]) => makeMove(motions, a, b)),
      },
    ],
  });
}

// Odd-b (2b, 3b) two-component family: gallery-10-15-two (b=5), gallery-14-21-two (b=7)
function buildGallery2b3bTwo(motions, b) {
  const n = 2 * b;
  const stepEven = 360 / b;
  const stepHalf = 180 / b;
  const acts = [];
  // Bilateral stepping around the b even slots: 0 -> ±stepEven -> ...
  const halfSteps = Math.floor(b / 2);
  let curPos = 0, curNeg = 0;
  let count = 1;
  for (let s = 1; s <= halfSteps; s++) {
    const nextPos = (curPos + 2) % n;
    const nextNeg = (curNeg - 2 + n) % n;
    const before = count;
    count += 2;
    acts.push({
      duration: Math.max(1.2, 1.55 - (s - 1) * 0.14),
      holdAfter: s < halfSteps ? 0.3 : 0.48,
      label_en: `${before} → ${count} · Rotate ±${Math.round(stepEven)}° about center`,
      label_zh: `${before} → ${count} · 同时向两侧旋转 ±${Math.round(stepEven)}°`,
      moves: [
        makeMove(motions, curPos, nextPos, { angleDeg: stepEven, showSpoke: s === 1 }),
        makeMove(motions, curNeg, nextNeg, { angleDeg: -stepEven, showSpoke: s === 1 }),
      ],
    });
    curPos = nextPos;
    curNeg = nextNeg;
  }
  // Fill odd slots by +stepHalf
  acts.push({
    duration: 1.55,
    holdAfter: 0.98,
    label_en: `${b} → ${n} · Halve angle: rotate +${stepHalf.toFixed(1).replace(/\.0$/, "")}° (${b} voids appear)`,
    label_zh: `${b} → ${n} · 转角减半旋转 ${stepHalf.toFixed(1).replace(/\.0$/, "")}° (留出 ${b} 个对称缺口)`,
    moves: Array.from({ length: b }, (_, j) => makeMove(motions, 2 * j, 2 * j + 1, { angleDeg: stepHalf })),
  });
  // Translate b copies into the b voids
  acts.push({
    duration: 1.85,
    holdAfter: 0.35,
    showCues: false,
    label_en: `${n} → ${3 * b} · Translate ${b} copies into the warm voids`,
    label_zh: `${n} → ${3 * b} · ${b} 份同时平移填满暖色缺口`,
    moves: Array.from({ length: b }, (_, j) => makeMove(motions, 2 * j, n + j)),
  });
  return finalizeTimeline({ paradigm: "progressive", seeds: [0], introHold: 0.8, fadeOut: 0.6, seedHold: 0.5, outroHold: 1.65, acts });
}

// (6a, 10a) seven-piece board family: gallery-18-30-seven (a=3), gallery-24-40-seven (a=4)
function buildGallery6a10aSeven(motions, a) {
  const n = 6 * a;
  const dTheta = 360 / n; // 20° or 15°
  const baseCount = 2 * a; // 6 or 8 base spokes spaced by 3
  const acts = [];
  if (a === 3) {
    // 1 -> 3 (±120°) -> 6 (+60°)
    acts.push({
      duration: 1.6, holdAfter: 0.38,
      label_en: "1 → 3 · Rotate ±120° about center", label_zh: "1 → 3 · 同时绕中心旋转 ±120°",
      moves: [makeMove(motions, 0, 6, { angleDeg: 120, showSpoke: true }), makeMove(motions, 0, 12, { angleDeg: -120, showSpoke: true })],
    });
    acts.push({
      duration: 1.55, holdAfter: 0.45,
      label_en: "3 → 6 · Rotate +60° about center", label_zh: "3 → 6 · 三份同时旋转 60°",
      moves: [0, 6, 12].map((i) => makeMove(motions, i, i + 3, { angleDeg: 60 })),
    });
  } else {
    // a = 4: 1 -> 2 (180°) -> 4 (+90°) -> 8 (+45°)
    acts.push({
      duration: 1.5, holdAfter: 0.32,
      label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°",
      moves: [makeMove(motions, 0, 12, { angleDeg: 180, showSpoke: true })],
    });
    acts.push({
      duration: 1.45, holdAfter: 0.34,
      label_en: "2 → 4 · Rotate +90° about center", label_zh: "2 → 4 · 两份同时旋转 90°",
      moves: [makeMove(motions, 0, 6, { angleDeg: 90 }), makeMove(motions, 12, 18, { angleDeg: 90 })],
    });
    acts.push({
      duration: 1.45, holdAfter: 0.42,
      label_en: "4 → 8 · Rotate +45° about center", label_zh: "4 → 8 · 四份同时旋转 45°",
      moves: [0, 6, 12, 18].map((i) => makeMove(motions, i, i + 3, { angleDeg: 45 })),
    });
  }
  // Fan ±dTheta from all 2a base spokes -> n parts
  const baseIndices = Array.from({ length: baseCount }, (_, s) => 3 * s);
  const fanMoves = [];
  for (const b of baseIndices) {
    fanMoves.push(makeMove(motions, b, (b + 1) % n, { angleDeg: dTheta }));
    fanMoves.push(makeMove(motions, b, (b - 1 + n) % n, { angleDeg: -dTheta }));
  }
  acts.push({
    duration: 1.75, holdAfter: 0.85,
    label_en: `${baseCount} → ${n} · Fan ±${dTheta}° from all ${baseCount} axes`,
    label_zh: `${baseCount} → ${n} · ${baseCount} 份同时向两侧旋转 ±${dTheta}°`,
    moves: fanMoves,
  });
  // Translate 2a copies into core
  acts.push({
    duration: 1.65, holdAfter: 0.55, showCues: false,
    label_en: `${n} → ${n + baseCount} · Translate ${baseCount} copies into the core`,
    label_zh: `${n} → ${n + baseCount} · ${baseCount} 份分别平移补入核心`,
    moves: baseIndices.map((src, s) => makeMove(motions, src, n + 2 * s)),
  });
  // Simultaneous axial 3D reflections -> 10a
  acts.push({
    duration: 1.95, holdAfter: 0.35,
    label_en: `${n + baseCount} → ${n + 2 * baseCount} · Reflect across symmetry axes`,
    label_zh: `${n + baseCount} → ${n + 2 * baseCount} · 沿对称轴同时翻面填满`,
    moves: baseIndices.map((_, s) => makeMove(motions, n + 2 * s, n + 2 * s + 1)),
  });
  return finalizeTimeline({ paradigm: "progressive", seeds: [0], introHold: 0.8, fadeOut: 0.6, seedHold: 0.5, outroHold: 1.65, acts });
}

// gallery-6-10-rectangles: 5 parallel strips + 120° diagonal reflection (1 -> 3 -> 5 -> 10)
function buildGallery610Rectangles(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [2],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.5,
    outroHold: 1.65,
    acts: [
      { duration: 1.45, holdAfter: 0.35, showCues: false, label_en: "1 → 3 · Translate symmetrically outward", label_zh: "1 → 3 · 从中条向两侧平移一步", moves: [makeMove(motions, 2, 1), makeMove(motions, 2, 3)] },
      { duration: 1.4, holdAfter: 0.72, showCues: false, label_en: "3 → 5 · Complete the five parallel strips", label_zh: "3 → 5 · 再向两侧平移完成半边五条", moves: [makeMove(motions, 1, 0), makeMove(motions, 3, 4)] },
      {
        duration: 2.05,
        holdAfter: 0.35,
        label_en: "5 → 10 · Reflect all five strips across the 120° diagonal",
        label_zh: "5 → 10 · 五条同时沿 120° 对角线翻面",
        moves: [0, 1, 2, 3, 4].map((i) => makeMove(motions, i, 5 + i)),
      },
    ],
  });
}

// Generalized Kuyanov / Analysis glide-reflection star family: (n, n*m) with m = 3, 5, or 7
function buildGlideStarFamily(motions, n, m) {
  const acts = [];
  // Step 1: 0 -> 1 glide reflection
  acts.push({
    duration: 1.8,
    holdAfter: 0.4,
    label_en: "1 → 2 · First glide reflection",
    label_zh: "1 → 2 · 第一次滑移反射 (平移 + 翻面)",
    moves: [makeMove(motions, 0, 1, { showGlideArrow: true })],
  });
  // Step 2: 1 -> 2 identical glide reflection (highlights glide^2 = pure translation)
  acts.push({
    duration: 1.8,
    holdAfter: 0.85,
    label_en: "2 → 3 · Repeat exact glide (net result: pure translation)",
    label_zh: "2 → 3 · 重复同一滑移反射 (两次合成恰为纯平移)",
    moves: [makeMove(motions, 1, 2, { showGlideArrow: true })],
  });
  // Remaining steps in Sector 0 (when m = 5 or 7): apply the exact glide^2 = pure translation!
  if (m >= 5) {
    acts.push({
      duration: 1.45,
      holdAfter: m > 5 ? 0.35 : 0.65,
      showCues: false,
      label_en: "3 → 5 · Apply the induced pure translation (glide²)",
      label_zh: "3 → 5 · 用两次滑移反射合成的纯平移向前延伸",
      moves: [makeMove(motions, 1, 3), makeMove(motions, 2, 4)],
    });
  }
  if (m >= 7) {
    acts.push({
      duration: 1.35,
      holdAfter: 0.65,
      showCues: false,
      label_en: "5 → 7 · Repeat pure translation to complete the 7-tile sector",
      label_zh: "5 → 7 · 再纯平移一步完成七块扇区",
      moves: [makeMove(motions, 3, 5), makeMove(motions, 4, 6)],
    });
  }

  const sector0 = Array.from({ length: m }, (_, j) => j);
  const stepDeg = 360 / n;

  if (n === 8) {
    // Elegant doubling: 1 -> 2 (180°) -> 4 (+90°) -> 8 (+45°)
    acts.push({
      duration: 1.55, holdAfter: 0.35,
      label_en: `${m} → ${2 * m} · Rotate sector 180°`, label_zh: `${m} → ${2 * m} · 整组绕中心转 180°`,
      moves: sector0.map((j) => makeMove(motions, j, 4 * m + j, { angleDeg: 180 })),
    });
    acts.push({
      duration: 1.5, holdAfter: 0.35,
      label_en: `${2 * m} → ${4 * m} · Rotate +90°`, label_zh: `${2 * m} → ${4 * m} · 两组同时转 90°`,
      moves: [
        ...sector0.map((j) => makeMove(motions, j, 2 * m + j, { angleDeg: 90 })),
        ...sector0.map((j) => makeMove(motions, 4 * m + j, 6 * m + j, { angleDeg: 90 })),
      ],
    });
    acts.push({
      duration: 1.55, holdAfter: 0.35,
      label_en: `${4 * m} → ${8 * m} · Rotate +45° to complete octagon`, label_zh: `${4 * m} → ${8 * m} · 四组同时转 45° 填满正八边形`,
      moves: [0, 2, 4, 6].flatMap((s) => sector0.map((j) => makeMove(motions, s * m + j, (s + 1) * m + j, { angleDeg: 45 }))),
    });
  } else if (n === 9) {
    // Three-fold then ±40° fan: 1 -> 3 (±120°) -> 9 (±40°)
    acts.push({
      duration: 1.65, holdAfter: 0.45,
      label_en: `${m} → ${3 * m} · Rotate sector ±120°`, label_zh: `${m} → ${3 * m} · 整组向两侧转 ±120°`,
      moves: [
        ...sector0.map((j) => makeMove(motions, j, 3 * m + j, { angleDeg: 120 })),
        ...sector0.map((j) => makeMove(motions, j, 6 * m + j, { angleDeg: -120 })),
      ],
    });
    acts.push({
      duration: 1.7, holdAfter: 0.35,
      label_en: `${3 * m} → ${9 * m} · Fan ±40° from all three spokes`, label_zh: `${3 * m} → ${9 * m} · 三组同时向两侧转 ±40° 填满`,
      moves: [0, 3, 6].flatMap((s) => [
        ...sector0.map((j) => makeMove(motions, s * m + j, ((s + 1) % 9) * m + j, { angleDeg: 40 })),
        ...sector0.map((j) => makeMove(motions, s * m + j, ((s + 8) % 9) * m + j, { angleDeg: -40 })),
      ]),
    });
  } else {
    // Odd n = 5 or 7: bilateral ±stepDeg waves
    const waves = Math.floor(n / 2);
    let curP = 0, curN = 0, total = m;
    for (let w = 1; w <= waves; w++) {
      const nextP = (curP + 1) % n;
      const nextN = (curN - 1 + n) % n;
      const before = total;
      total += 2 * m;
      acts.push({
        duration: Math.max(1.3, 1.65 - (w - 1) * 0.14),
        holdAfter: w < waves ? 0.34 : 0.35,
        label_en: `${before} → ${total} · Rotate ±${stepDeg.toFixed(1).replace(/\.0$/, "")}° to both sides`,
        label_zh: `${before} → ${total} · 向两侧同时旋转 ±${stepDeg.toFixed(1).replace(/\.0$/, "")}°`,
        moves: [
          ...sector0.map((j) => makeMove(motions, curP * m + j, nextP * m + j, { angleDeg: stepDeg })),
          ...sector0.map((j) => makeMove(motions, curN * m + j, nextN * m + j, { angleDeg: -stepDeg })),
        ],
      });
      curP = nextP;
      curN = nextN;
    }
  }

  return finalizeTimeline({ paradigm: "progressive", seeds: [0], introHold: 0.8, fadeOut: 0.6, seedHold: 0.45, outroHold: 1.65, acts });
}

// gallery-8-40-strip: 8 sectors x 5 parallel strips (1 -> 3 -> 5 -> 10 -> 20 -> 40)
function buildGallery840Strip(motions) {
  const s0 = [0, 1, 2, 3, 4];
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [2],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.45,
    outroHold: 1.65,
    acts: [
      { duration: 1.35, holdAfter: 0.28, showCues: false, label_en: "1 → 3 · Translate outward from middle strip", label_zh: "1 → 3 · 从中条向两侧平移", moves: [makeMove(motions, 2, 1), makeMove(motions, 2, 3)] },
      { duration: 1.3, holdAfter: 0.58, showCues: false, label_en: "3 → 5 · Complete one five-strip sector", label_zh: "3 → 5 · 完成一个五条扇区", moves: [makeMove(motions, 1, 0), makeMove(motions, 3, 4)] },
      { duration: 1.5, holdAfter: 0.32, label_en: "5 → 10 · Rotate sector 180°", label_zh: "5 → 10 · 扇区绕中心转 180°", moves: s0.map((j) => makeMove(motions, j, 20 + j, { angleDeg: 180 })) },
      { duration: 1.45, holdAfter: 0.32, label_en: "10 → 20 · Rotate +90°", label_zh: "10 → 20 · 两扇区同时转 90°", moves: [...s0.map((j) => makeMove(motions, j, 10 + j, { angleDeg: 90 })), ...s0.map((j) => makeMove(motions, 20 + j, 30 + j, { angleDeg: 90 }))] },
      { duration: 1.55, holdAfter: 0.35, label_en: "20 → 40 · Rotate +45° to complete octagon", label_zh: "20 → 40 · 四扇区同时转 45° 填满", moves: [0, 2, 4, 6].flatMap((s) => s0.map((j) => makeMove(motions, s * 5 + j, (s + 1) * 5 + j, { angleDeg: 45 }))) },
    ],
  });
}

// gallery-8-80-strip: 8 sectors x (5 parallel strips + reflection) (1 -> 3 -> 5 -> 10 -> 20 -> 40 -> 80)
function buildGallery880Strip(motions) {
  const s0 = Array.from({ length: 10 }, (_, j) => j);
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [4],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.45,
    outroHold: 1.65,
    acts: [
      { duration: 1.3, holdAfter: 0.25, showCues: false, label_en: "1 → 3 · Translate outward", label_zh: "1 → 3 · 从中条向两侧平移", moves: [makeMove(motions, 4, 2), makeMove(motions, 4, 6)] },
      { duration: 1.25, holdAfter: 0.42, showCues: false, label_en: "3 → 5 · Complete five parallel strips", label_zh: "3 → 5 · 完成半扇区五条", moves: [makeMove(motions, 2, 0), makeMove(motions, 6, 8)] },
      { duration: 1.85, holdAfter: 0.65, label_en: "5 → 10 · Reflect strips across sector mid-axis", label_zh: "5 → 10 · 五条同时沿扇区中轴翻面", moves: [0, 2, 4, 6, 8].map((j) => makeMove(motions, j, j + 1)) },
      { duration: 1.45, holdAfter: 0.3, label_en: "10 → 20 · Rotate herringbone sector 180°", label_zh: "10 → 20 · 人字扇区绕中心转 180°", moves: s0.map((j) => makeMove(motions, j, 40 + j, { angleDeg: 180 })) },
      { duration: 1.45, holdAfter: 0.3, label_en: "20 → 40 · Rotate +90°", label_zh: "20 → 40 · 两扇区同时转 90°", moves: [...s0.map((j) => makeMove(motions, j, 20 + j, { angleDeg: 90 })), ...s0.map((j) => makeMove(motions, 40 + j, 60 + j, { angleDeg: 90 }))] },
      { duration: 1.55, holdAfter: 0.35, label_en: "40 → 80 · Rotate +45° to complete octagon", label_zh: "40 → 80 · 四扇区同时转 45° 填满", moves: [0, 2, 4, 6].flatMap((s) => s0.map((j) => makeMove(motions, s * 10 + j, (s + 1) * 10 + j, { angleDeg: 45 }))) },
    ],
  });
}

// gallery-10-25-alternating: 5 sectors x (2 direct + 3 reflected) (1 -> 2 -> 3 -> 5 -> 15 -> 25)
function buildGallery1025Alternating(motions) {
  const s0 = [0, 1, 2, 3, 4];
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.45,
    outroHold: 1.65,
    acts: [
      { duration: 1.3, holdAfter: 0.32, showCues: false, label_en: "1 → 2 · Translate within direct band", label_zh: "1 → 2 · 同向带内纯平移", moves: [makeMove(motions, 0, 1)] },
      { duration: 1.75, holdAfter: 0.38, label_en: "2 → 3 · Glide-reflect to center of alternating band", label_zh: "2 → 3 · 滑移反射进入反向交替带中位", moves: [makeMove(motions, 0, 3, { showGlideArrow: true })] },
      { duration: 1.4, holdAfter: 0.65, showCues: false, label_en: "3 → 5 · Translate symmetrically outward along reflected band", label_zh: "3 → 5 · 沿反向带向两侧对称平移补齐五块", moves: [makeMove(motions, 3, 2), makeMove(motions, 3, 4)] },
      { duration: 1.65, holdAfter: 0.38, label_en: "5 → 15 · Rotate sector ±72°", label_zh: "5 → 15 · 整组五块向两侧旋转 ±72°", moves: [...s0.map((j) => makeMove(motions, j, 5 + j, { angleDeg: 72 })), ...s0.map((j) => makeMove(motions, j, 20 + j, { angleDeg: -72 }))] },
      { duration: 1.55, holdAfter: 0.35, label_en: "15 → 25 · Step ±72° once more", label_zh: "15 → 25 · 两侧再转 72° 填满正十边形", moves: [...s0.map((j) => makeMove(motions, 5 + j, 10 + j, { angleDeg: 72 })), ...s0.map((j) => makeMove(motions, 20 + j, 15 + j, { angleDeg: -72 }))] },
    ],
  });
}

// gallery-10-60-alternating: inner 15-tile star -> outer 45-tile alternating ring
function buildGallery1060Alternating(motions) {
  // Verified for s=0..4: inner 3*s pairs with outer base b(s) = 15 + ((5 - s) % 5) * 9.
  // 3*s -> b is pure reflection (18° + 72°s); 3*s -> b+6 is pure radial translation.
  const outerBase = (s) => 15 + ((5 - s) % 5) * 9;
  const innerS0 = [0, 1, 2];

  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.45,
    outroHold: 1.65,
    acts: [
      { duration: 1.6, holdAfter: 0.32, label_en: "1 → 2 · Glide-reflect in inner star", label_zh: "1 → 2 · 内星环滑移反射", moves: [makeMove(motions, 0, 1, { showGlideArrow: true })] },
      { duration: 1.3, holdAfter: 0.4, showCues: false, label_en: "2 → 3 · Translate in inner sector", label_zh: "2 → 3 · 内星环平移一步", moves: [makeMove(motions, 1, 2)] },
      {
        duration: 1.45, holdAfter: 0.3,
        label_en: "3 → 9 · Rotate inner triple ±72°",
        label_zh: "3 → 9 · 内组三块向两侧旋转 ±72°",
        moves: [
          ...innerS0.map((j) => makeMove(motions, j, 3 + j, { angleDeg: 72 })),
          ...innerS0.map((j) => makeMove(motions, j, 12 + j, { angleDeg: -72 })),
        ],
      },
      {
        duration: 1.4, holdAfter: 0.82,
        label_en: "9 → 15 · Complete the 5-fold inner star",
        label_zh: "9 → 15 · 两侧再转 72° 成形内星环",
        moves: [
          ...innerS0.map((j) => makeMove(motions, 3 + j, 6 + j, { angleDeg: 72 })),
          ...innerS0.map((j) => makeMove(motions, 12 + j, 9 + j, { angleDeg: -72 })),
        ],
      },
      {
        duration: 1.75, holdAfter: 0.35, showCues: true,
        label_en: "15 → 20 · Reflect across five axes into outer ring",
        label_zh: "15 → 20 · 五份同时沿对称轴翻面进入外环",
        moves: [0, 1, 2, 3, 4].map((s) => makeMove(motions, 3 * s, outerBase(s))),
      },
      {
        duration: 1.55, holdAfter: 0.48, showCues: false,
        label_en: "20 → 35 · Slide out the 15 remaining outer reflected tiles",
        label_zh: "20 → 35 · 纯平移展开外环其余 15 块反像",
        moves: [0, 1, 2, 3, 4].flatMap((s) => {
          const b = outerBase(s);
          return [
            makeMove(motions, b, b + 1, { startFrac: 0, endFrac: 0.65 }),
            makeMove(motions, b, b + 2, { startFrac: 0.14, endFrac: 0.84 }),
            makeMove(motions, b, b + 3, { startFrac: 0.28, endFrac: 1 }),
          ];
        }),
      },
      {
        duration: 1.35, holdAfter: 0.3, showCues: false,
        label_en: "35 → 40 · Translate five anchors into outer direct bands",
        label_zh: "35 → 40 · 五份向外纯平移落入外环正像中位",
        moves: [0, 1, 2, 3, 4].map((s) => makeMove(motions, 3 * s, outerBase(s) + 6)),
      },
      {
        duration: 1.6, holdAfter: 0.35, showCues: false,
        label_en: "40 → 60 · Fan out the final 20 outer direct tiles",
        label_zh: "40 → 60 · 两侧对称平移补齐外环最后 20 块",
        moves: [0, 1, 2, 3, 4].flatMap((s) => {
          const b = outerBase(s);
          return [
            makeMove(motions, b + 6, b + 5, { startFrac: 0, endFrac: 0.72 }),
            makeMove(motions, b + 6, b + 7, { startFrac: 0, endFrac: 0.72 }),
            makeMove(motions, b + 6, b + 4, { startFrac: 0.2, endFrac: 1 }),
            makeMove(motions, b + 6, b + 8, { startFrac: 0.2, endFrac: 1 }),
          ];
        }),
      },
    ],
  });
}

// Concentric-ring bloom family: gallery-10-90-pairs (m=5, k=45) & gallery-14-126-pairs (m=7, k=63)
function buildPairsConcentricBloom(motions, m) {
  const stepDeg = 360 / m;
  const acts = [];
  // Ring 1: center m-fold pinwheel via clean bilateral waves (strictly from landed parents)
  const half = Math.floor(m / 2);
  let curP = 0, curN = 0, count = 1;
  for (let w = 1; w <= half; w++) {
    const nextP = curP + 1;
    const nextN = curN === 0 ? m - 1 : curN - 1;
    const before = count;
    count += 2;
    acts.push({
      duration: Math.max(1.05, 1.35 - (w - 1) * 0.14),
      holdAfter: w < half ? 0.25 : 0.65,
      label_en: `${before} → ${count} · Rotate ±${stepDeg.toFixed(1).replace(/\.0$/, "")}° (${w === half ? `${m}-fold pinwheel complete` : "central pinwheel"})`,
      label_zh: `${before} → ${count} · 向两侧旋转 ±${stepDeg.toFixed(1).replace(/\.0$/, "")}° (${w === half ? `${m} 瓣内花心成形` : "展开内花心"})`,
      moves: [
        makeMove(motions, curP, nextP, { angleDeg: stepDeg, showSpoke: w === 1 }),
        makeMove(motions, curN, nextN, { angleDeg: -stepDeg, showSpoke: w === 1 }),
      ],
    });
    curP = nextP;
    curN = nextN;
  }
  // Ring 2a: direct bilateral translations from inner ring -> +2m
  acts.push({
    duration: 1.55, holdAfter: 0.38, showCues: false,
    label_en: `${m} → ${3 * m} · Translate outward into middle ring`,
    label_zh: `${m} → ${3 * m} · 向外平移展开中环正像`,
    moves: Array.from({ length: m }, (_, s) => [
      makeMove(motions, s, m + 3 * s),
      makeMove(motions, s, m + 3 * s + 1),
    ]).flat(),
  });
  // Ring 2b: glide reflections complete middle ring -> 4m
  acts.push({
    duration: 1.8, holdAfter: 0.72, showCues: false,
    label_en: `${3 * m} → ${4 * m} · Glide-reflect to close the middle ring`,
    label_zh: `${3 * m} → ${4 * m} · 滑移反射闭合中环`,
    moves: Array.from({ length: m }, (_, s) => makeMove(motions, m + 3 * s + 1, m + 3 * s + 2)),
  });
  // Ring 3a: outer direct translations -> 7m
  acts.push({
    duration: 1.6, holdAfter: 0.35, showCues: false,
    label_en: `${4 * m} → ${7 * m} · Translate outward into outer ring`,
    label_zh: `${4 * m} → ${7 * m} · 向外平移展开外环正像`,
    moves: Array.from({ length: m }, (_, s) => [
      makeMove(motions, m + 3 * s, 4 * m + 5 * s),
      makeMove(motions, m + 3 * s, 4 * m + 5 * s + 1),
      makeMove(motions, m + 3 * s + 1, 4 * m + 5 * s + 2),
    ]).flat(),
  });
  // Ring 3b: outer reflected translations -> 9m
  acts.push({
    duration: 1.6, holdAfter: 0.35, showCues: false,
    label_en: `${7 * m} → ${9 * m} · Translate reflected tiles to finish outer ring`,
    label_zh: `${7 * m} → ${9 * m} · 平移反像块完成外环`,
    moves: Array.from({ length: m }, (_, s) => [
      makeMove(motions, m + 3 * s + 2, 4 * m + 5 * s + 3),
      makeMove(motions, m + 3 * s + 2, 4 * m + 5 * s + 4),
    ]).flat(),
  });
  return finalizeTimeline({ paradigm: "progressive", seeds: [0], introHold: 0.8, fadeOut: 0.6, seedHold: 0.45, outroHold: 1.65, acts });
}

// triangle-10-garkavy: clean rotation + altitude reflections + 3 parallel lattice translations
function buildGarkavyTri10(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    seedHold: 0.55,
    outroHold: 1.6,
    acts: [
      { duration: 1.55, holdAfter: 0.38, label_en: "1 → 2 · Rotate −120° about center", label_zh: "1 → 2 · 绕中心旋转 −120°", moves: [makeMove(motions, 0, 7, { angleDeg: -120, showSpoke: true })] },
      { duration: 1.8, holdAfter: 0.45, label_en: "2 → 4 · Reflect across two altitudes", label_zh: "2 → 4 · 沿两条高线同时翻面", moves: [makeMove(motions, 0, 4), makeMove(motions, 7, 5)] },
      { duration: 1.55, holdAfter: 0.48, showCues: false, label_en: "4 → 7 · Three parallel lattice translations", label_zh: "4 → 7 · 三份同时沿格向量平移", moves: [makeMove(motions, 0, 1), makeMove(motions, 4, 2), makeMove(motions, 5, 3)] },
      { duration: 1.7, holdAfter: 0.35, label_en: "7 → 8 · Reflect across vertical altitude", label_zh: "7 → 8 · 沿竖直高线翻面", moves: [makeMove(motions, 3, 8)] },
      { duration: 1.75, holdAfter: 0.35, label_en: "8 → 10 · Reflect and translate to finish", label_zh: "8 → 10 · 翻面与平移补全正三角形", moves: [makeMove(motions, 8, 9), makeMove(motions, 8, 6)] },
    ],
  });
}

// pentagon-4-kermanx: 114-polygon path-connected doubling (1 -> 2 -> 4)
function buildPentagon4Kermanx(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 0.95,
    outroHold: 1.65,
    acts: [
      { duration: 1.85, holdAfter: 0.55, label_en: "1 → 2 · Reflect across horizontal symmetry axis", label_zh: "1 → 2 · 沿水平对称轴翻面", moves: [makeMove(motions, 0, 2)] },
      {
        duration: 2.15,
        holdAfter: 0.35,
        label_en: "2 → 4 · Rotate ±144° about two marked centers",
        label_zh: "2 → 4 · 两份同时绕标出旋心旋转 ±144°",
        moves: [
          makeMove(motions, 0, 1, { angleDeg: 144, showSpoke: true, showArc: true }),
          makeMove(motions, 2, 3, { angleDeg: -144, showSpoke: true, showArc: true }),
        ],
      },
    ],
  });
}

// decagon-6-dtq: 742-piece prototype -> 1 -> 2 -> 4 -> 6
function buildDecagon6Dtq(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 1.15,
    outroHold: 1.7,
    acts: [
      { duration: 1.65, holdAfter: 0.45, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 742 个分支整体绕中心转 180°", moves: [makeMove(motions, 0, 1, { angleDeg: 180, showSpoke: true })] },
      { duration: 1.95, holdAfter: 0.55, label_en: "2 → 4 · Reflect both across diagonal axes", label_zh: "2 → 4 · 两份同时沿对称轴翻面", moves: [makeMove(motions, 0, 2), makeMove(motions, 1, 3)] },
      {
        duration: 2.1,
        holdAfter: 0.35,
        label_en: "4 → 6 · Rotate −72° about two off-center pivots",
        label_zh: "4 → 6 · 两份同时绕偏心旋心转 −72°",
        moves: [
          makeMove(motions, 0, 4, { angleDeg: -72, showSpoke: true, showArc: true }),
          makeMove(motions, 1, 5, { angleDeg: -72, showSpoke: true, showArc: true }),
        ],
      },
    ],
  });
}

// All five decagon-8 constructions: 1 -> 2 (180°) -> 4 (symmetric off-center rots) -> 8 (0° mirror flip)
function buildDecagon8Family(motions, cfg) {
  const { rot180, offPairs, offAngle, reflPairs, seedHold } = cfg;
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold,
    outroHold: 1.7,
    acts: [
      { duration: 1.6, holdAfter: 0.42, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°", moves: [makeMove(motions, 0, rot180, { angleDeg: 180, showSpoke: true })] },
      {
        duration: 1.95,
        holdAfter: 0.62,
        label_en: `2 → 4 · Rotate ${offAngle > 0 ? "+" : ""}${offAngle}° about two symmetric centers`,
        label_zh: `2 → 4 · 两份同时绕对称旋心转 ${offAngle > 0 ? "+" : ""}${offAngle}°`,
        moves: offPairs.map(([a, b]) => makeMove(motions, a, b, { angleDeg: offAngle, showSpoke: true, showArc: true })),
      },
      {
        duration: 2.05,
        holdAfter: 0.38,
        label_en: "4 → 8 · Reflect all four across the horizontal axis",
        label_zh: "4 → 8 · 四份同时沿水平镜轴翻面",
        moves: reflPairs.map(([a, b]) => makeMove(motions, a, b)),
      },
    ],
  });
}

// decagon-12-dtq: 437-piece prototype -> 1 -> 2 -> 4 -> 6 -> 12 (final 6-part horizontal flip!)
function buildDecagon12Dtq(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 1.15,
    outroHold: 1.7,
    acts: [
      { duration: 1.55, holdAfter: 0.38, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 绕中心旋转 180°", moves: [makeMove(motions, 0, 1, { angleDeg: 180, showSpoke: true })] },
      { duration: 1.65, holdAfter: 0.45, label_en: "2 → 4 · Rotate −72° about center", label_zh: "2 → 4 · 两份同时绕中心转 −72°", moves: [makeMove(motions, 0, 4, { angleDeg: -72 }), makeMove(motions, 1, 5, { angleDeg: -72 })] },
      {
        duration: 1.95,
        holdAfter: 0.62,
        label_en: "4 → 6 · Rotate −108° about two symmetric pivots",
        label_zh: "4 → 6 · 两份同时绕对称偏心旋心转 −108°",
        moves: [
          makeMove(motions, 0, 8, { angleDeg: -108, showSpoke: true, showArc: true }),
          makeMove(motions, 1, 9, { angleDeg: -108, showSpoke: true, showArc: true }),
        ],
      },
      {
        duration: 2.1,
        holdAfter: 0.38,
        label_en: "6 → 12 · Reflect all six across the horizontal axis",
        label_zh: "6 → 12 · 六份同时沿水平镜轴翻面",
        moves: [[0, 2], [1, 3], [4, 6], [5, 7], [8, 10], [9, 11]].map(([a, b]) => makeMove(motions, a, b)),
      },
    ],
  });
}

// decagon-14-yingqi: 795-piece prototype -> C_10 ring (1->3->5->10) + 2 shifts + 2 flips (10->12->14)
function buildDecagon14Yingqi(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 1.15,
    outroHold: 1.7,
    acts: [
      { duration: 1.55, holdAfter: 0.35, label_en: "1 → 3 · Rotate ±72° about center", label_zh: "1 → 3 · 795 个分支整体旋转 ±72°", moves: [makeMove(motions, 0, 2, { angleDeg: 72, showSpoke: true }), makeMove(motions, 0, 8, { angleDeg: -72, showSpoke: true })] },
      { duration: 1.45, holdAfter: 0.42, label_en: "3 → 5 · Complete five-fold orbit", label_zh: "3 → 5 · 两侧再转 ±72° 完成五重轨道", moves: [makeMove(motions, 2, 4, { angleDeg: 72 }), makeMove(motions, 8, 6, { angleDeg: -72 })] },
      { duration: 1.6, holdAfter: 0.88, label_en: "5 → 10 · Rotate +36° (revealing four voids)", label_zh: "5 → 10 · 五份同时转 36° (留出四个空位)", moves: [0, 2, 4, 6, 8].map((i) => makeMove(motions, i, i + 1, { angleDeg: 36 })) },
      { duration: 1.6, holdAfter: 0.48, showCues: false, label_en: "10 → 12 · Translate two opposite copies", label_zh: "10 → 12 · 对向两份纯平移补入", moves: [makeMove(motions, 0, 10), makeMove(motions, 5, 12)] },
      { duration: 1.95, holdAfter: 0.38, label_en: "12 → 14 · Reflect both across the 36° axis", label_zh: "12 → 14 · 两份同时沿 36° 镜轴翻面", moves: [makeMove(motions, 10, 11), makeMove(motions, 12, 13)] },
    ],
  });
}

// dodecagon-14-yingqi: 627-piece prototype -> D_4 outer 8 (1->2->4->8) + D_3 inner 6 (8->9->11->14)
function buildDodecagon14Yingqi(motions) {
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.85,
    fadeOut: 0.65,
    seedHold: 1.15,
    outroHold: 1.7,
    acts: [
      { duration: 1.5, holdAfter: 0.32, label_en: "1 → 2 · Rotate 180° about center", label_zh: "1 → 2 · 627 个分支整体转 180°", moves: [makeMove(motions, 0, 4, { angleDeg: 180, showSpoke: true })] },
      { duration: 1.5, holdAfter: 0.38, label_en: "2 → 4 · Rotate +90° about center", label_zh: "2 → 4 · 两份同时转 90°", moves: [makeMove(motions, 0, 2, { angleDeg: 90 }), makeMove(motions, 4, 6, { angleDeg: 90 })] },
      { duration: 1.9, holdAfter: 0.8, label_en: "4 → 8 · Reflect across horizontal & vertical axes", label_zh: "4 → 8 · 四份同时翻面完成八重框架", moves: [[0, 1], [2, 3], [4, 5], [6, 7]].map(([a, b]) => makeMove(motions, a, b)) },
      { duration: 1.75, holdAfter: 0.38, label_en: "8 → 9 · Rotate +30° about marked pivot", label_zh: "8 → 9 · 绕标出偏心旋心转 30° 进入内组", moves: [makeMove(motions, 0, 8, { angleDeg: 30, showSpoke: true, showArc: true })] },
      { duration: 1.6, holdAfter: 0.42, label_en: "9 → 11 · Rotate ±120° about center", label_zh: "9 → 11 · 绕中心旋转 ±120°", moves: [makeMove(motions, 8, 10, { angleDeg: 120 }), makeMove(motions, 8, 12, { angleDeg: -120 })] },
      { duration: 1.95, holdAfter: 0.38, label_en: "11 → 14 · Reflect all three to complete the dodecagon", label_zh: "11 → 14 · 三份同时沿对称轴翻面填满", moves: [[8, 9], [10, 11], [12, 13]].map(([a, b]) => makeMove(motions, a, b)) },
    ],
  });
}

/**
 * Main entry point: build the exact mathematical choreography for `geom`.
 */
export function buildChoreography(geom, partCenters) {
  if (!geom || !geom.motions || geom.motions.length <= 1) {
    return finalizeTimeline({ paradigm: "progressive", seeds: [0], acts: [] });
  }
  const id = geom.id || "";
  const motions = geom.motions;

  // Priority 9 bespoke choreographies
  if (id === "dodecagon-9-dtq" && motions.length === 9) return buildDodecagon9(motions);
  if (id === "gallery-12-18-pair" && motions.length === 18) return buildGallery1218Pair(motions);
  if (id === "gallery-12-18-three" && motions.length === 18) return buildGallery1218Three(motions);
  if (id === "dodecagon-16-kermanx-compact" && motions.length === 16) return buildDodecagon16Kermanx(motions, false);
  if (id === "dodecagon-16-kermanx-connected" && motions.length === 16) return buildDodecagon16Kermanx(motions, true);
  if (id === "gallery-12-20-seven" && motions.length === 20) return buildGallery1220Seven(motions);
  if (id === "pentagon-15-kuyanov" && motions.length === 15) return buildPentagon15Kuyanov(motions);
  if (id === "pentagon-15-dtq" && motions.length === 15) return buildPentagon15Dtq(motions);
  if (id === "pentagon-30-dtq" && motions.length === 30) return buildPentagon30Dtq(motions);

  // Classic flagships & triangles / hexagons / pentagon-4
  if ((id === "pentagon-4-dtq" || id === "pentagon-4-latticedefect") && motions.length === 4) return buildPentagon4Tour(motions);
  if (id === "pentagon-4-kermanx" && motions.length === 4) return buildPentagon4Kermanx(motions);
  if (id === "octagon-6-dtq" && motions.length === 6) return buildOctagon6(motions);
  if (id === "triangle-5-patrakeev" && motions.length === 5) return buildPatrakeev35(motions);
  if (id === "triangle-10-garkavy" && motions.length === 10) return buildGarkavyTri10(motions);
  if (id === "triangle-15-guzenko" && motions.length === 15) return buildGuzenkoTri15(motions);
  if (id === "hexagon-5-kuyanov" && motions.length === 5) return buildKuyanovHex5(motions);
  if (id === "hexagon-7-kuyanov" && motions.length === 7) return buildKuyanovHex7(motions);

  // Cousins of priority 9 & gallery families
  if (id === "gallery-8-12-pair" && motions.length === 12) return buildGallery812Pair(motions);
  if (id === "gallery-8-12-three" && motions.length === 12) return buildGallery812Three(motions);
  if (id === "octagon-12-4454aa" && motions.length === 12) return buildOctagon124454aa(motions);
  if (id === "gallery-10-15-two" && motions.length === 15) return buildGallery2b3bTwo(motions, 5);
  if (id === "gallery-14-21-two" && motions.length === 21) return buildGallery2b3bTwo(motions, 7);
  if (id.startsWith("libra-sector-") && 2 * motions.length === 3 * geom.n && geom.n % 4 === 2) {
    return buildGallery2b3bTwo(motions, geom.n / 2);
  }
  if (id === "gallery-18-30-seven" && motions.length === 30) return buildGallery6a10aSeven(motions, 3);
  if (id === "gallery-24-40-seven" && motions.length === 40) return buildGallery6a10aSeven(motions, 4);
  if (id === "gallery-6-10-rectangles" && motions.length === 10) return buildGallery610Rectangles(motions);

  // Glide-reflection star & equilateral-polygon families
  if (id === "pentagon-15-analysis-eq7" && motions.length === 15) return buildPentagon15Kuyanov(motions);
  if (id === "heptagon-21-equilateral" && motions.length === 21) return buildGlideStarFamily(motions, 7, 3);
  if (id === "octagon-24-analysis-eq11" && motions.length === 24) return buildGlideStarFamily(motions, 8, 3);
  if (id === "gallery-9-27-rhombi" && motions.length === 27) return buildGlideStarFamily(motions, 9, 3);
  if (id === "nonagon-27-analysis-eq13" && motions.length === 27) return buildGlideStarFamily(motions, 9, 3);
  if (id === "gallery-5-25-glide" && motions.length === 25) return buildGlideStarFamily(motions, 5, 5);
  if (id === "gallery-7-35-glide" && motions.length === 35) return buildGlideStarFamily(motions, 7, 5);
  if (id === "gallery-9-45-glide" && motions.length === 45) return buildGlideStarFamily(motions, 9, 5);
  if (id === "gallery-7-49-glide" && motions.length === 49) return buildGlideStarFamily(motions, 7, 7);

  // Strip, alternating, and concentric-ring bloom families
  if (id === "gallery-8-40-strip" && motions.length === 40) return buildGallery840Strip(motions);
  if (id === "gallery-8-80-strip" && motions.length === 80) return buildGallery880Strip(motions);
  if (id === "gallery-10-25-alternating" && motions.length === 25) return buildGallery1025Alternating(motions);
  if (id === "gallery-10-60-alternating" && motions.length === 60) return buildGallery1060Alternating(motions);
  if (id === "gallery-10-90-pairs" && motions.length === 45) return buildPairsConcentricBloom(motions, 5);
  if (id === "gallery-14-126-pairs" && motions.length === 63) return buildPairsConcentricBloom(motions, 7);

  // High-complexity decagons & dodecagon
  if (id === "decagon-6-dtq" && motions.length === 6) return buildDecagon6Dtq(motions);
  if (id === "decagon-8-4454aa" && motions.length === 8) {
    return buildDecagon8Family(motions, { rot180: 4, offPairs: [[0, 1], [4, 5]], offAngle: 72, reflPairs: [[0, 3], [1, 2], [4, 7], [5, 6]], seedHold: 0.65 });
  }
  if (id === "decagon-8-kermanx-compact" && motions.length === 8) {
    return buildDecagon8Family(motions, { rot180: 2, offPairs: [[0, 1], [2, 3]], offAngle: 36, reflPairs: [[0, 4], [1, 5], [2, 6], [3, 7]], seedHold: 0.65 });
  }
  if (id === "decagon-8-kermanx-connected" && motions.length === 8) {
    return buildDecagon8Family(motions, { rot180: 2, offPairs: [[0, 1], [2, 3]], offAngle: -36, reflPairs: [[0, 4], [1, 5], [2, 6], [3, 7]], seedHold: 0.95 });
  }
  if (id === "decagon-8-dtq" && motions.length === 8) {
    return buildDecagon8Family(motions, { rot180: 2, offPairs: [[0, 4], [2, 6]], offAngle: 36, reflPairs: [[0, 1], [2, 3], [4, 5], [6, 7]], seedHold: 1.05 });
  }
  if (id === "decagon-8-knop" && motions.length === 8) {
    return buildDecagon8Family(motions, { rot180: 2, offPairs: [[0, 4], [2, 6]], offAngle: 108, reflPairs: [[0, 1], [2, 3], [4, 5], [6, 7]], seedHold: 1.15 });
  }
  if (id === "decagon-12-dtq" && motions.length === 12) return buildDecagon12Dtq(motions);
  if (id === "decagon-14-yingqi" && motions.length === 14) return buildDecagon14Yingqi(motions);
  if (id === "dodecagon-14-yingqi" && motions.length === 14) return buildDodecagon14Yingqi(motions);

  // Parametric families
  if (id.startsWith("param-kuyanov-hex-")) return buildParamHex2m(motions);
  if (id.startsWith("param-hex-ts2-")) {
    const res = buildParamHexTs2(geom, partCenters);
    if (res) return res;
  }

  return buildAutomaticChoreography(geom, partCenters);
}
