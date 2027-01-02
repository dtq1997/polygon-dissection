/**
 * Rule-based mathematical coverage engine for Regular Polygon Dissection Atlas.
 * Evaluates general theorems and infinite families dynamically for any (n, k),
 * supports multi-theorem set operations (union, intersection, difference, Venn),
 * and aggregates all overlapping constructions, proofs, and obstructions per cell.
 */

export function gcd(a, b) {
  a = Math.abs(a);
  b = Math.abs(b);
  while (b !== 0) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}

function totient(n) {
  let result = n;
  for (let p = 2; p * p <= n; p++) {
    if (n % p !== 0) continue;
    result -= result / p;
    while (n % p === 0) n /= p;
  }
  return n > 1 ? result - result / n : result;
}

export function isPerfectSquare(x) {
  if (x < 1) return false;
  const r = Math.round(Math.sqrt(x));
  return r * r === x;
}

export function isPrime(n) {
  if (n < 2) return false;
  if (n % 2 === 0) return n === 2;
  if (n % 3 === 0) return n === 3;
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false;
  }
  return true;
}

export function squareFreePart(k) {
  let rem = k;
  let sf = 1;
  for (let p = 2; p * p <= rem; p++) {
    let cnt = 0;
    while (rem % p === 0) {
      rem /= p;
      cnt++;
    }
    if (cnt % 2 === 1) sf *= p;
  }
  if (rem > 1) sf *= rem;
  return sf;
}

export function hasNonTrivialSquareFactor(k) {
  for (let p = 2; p * p <= k; p++) {
    if (k % (p * p) === 0) return true;
  }
  return false;
}

// Precompute small Yan X. Zhang (2026) coprime pairs (p < q, c^2 = p^2 +- pq + q^2) with t bounds
const ZHANG_SEEDS = (() => {
  const seeds = [];
  for (let p = 1; p <= 40; p++) {
    for (let q = p + 1; q <= 60; q++) {
      if (gcd(p, q) !== 1) continue;
      const vPlus = p * p + p * q + q * q;
      const cPlus = Math.round(Math.sqrt(vPlus));
      if (cPlus * cPlus === vPlus) {
        const tMin = 3 * Math.ceil((vPlus - p - q) / (p * q));
        seeds.push({ pq: p * q, tMin });
      }
      const vMinus = p * p - p * q + q * q;
      const cMinus = Math.round(Math.sqrt(vMinus));
      if (cMinus * cMinus === vMinus) {
        const tMin = 3 * Math.ceil((p * p + q * q - p - q) / (p * q));
        seeds.push({ pq: p * q, tMin });
      }
    }
  }
  return seeds;
})();

/**
 * Evaluate a declarative mathematical predicate at (n, k) with n >= 3, k >= 1.
 */
export function evalPredicate(pred, n, k) {
  if (!pred || n < 3 || k < 1) return false;
  switch (pred.type) {
    case "libra_da_36": {
      const exact = x => typeof x === "bigint" || Number.isSafeInteger(x);
      if (!exact(n) || !exact(k)) return false;
      const N = BigInt(n), K = BigInt(k);
      for (const q of [3n, 6n]) {
        if (K % q !== 0n) continue;
        const a = K / q;
        if (a < 1900n || N % a !== 0n) continue;
        if (a >= 3800n || (q === 6n && (N / a) % 2n === 0n)) return true;
      }
      return false;
    }
    case "libra_piecewise_interval": {
      const exact = x => typeof x === "bigint" || Number.isSafeInteger(x);
      if (!exact(n) || !exact(k)) return false;
      const N = BigInt(n), K = BigInt(k);
      if (N < 32768n) return false;
      // Libra, Dec 31 correction. Both endpoints are inclusive.
      const lower = N < 42500n ? 33n * N : N + (N < 1360000n ? 42500n : 32768n);
      if (K < lower) return false;
      if (N < 98304n) return K <= N + N * N / 700n;
      return K <= 2n * N + N ** 3n / (N < 268435456n ? 32n : 3n);
    }
    case "direct_divisibility":
      return n >= 3 && k >= 1 && (n % k === 0 || (n % 2 === 0 && k % (n / 2) === 0));
    case "divides_2n":
      return (2 * n) % k === 0;
    case "even_rhombus":
      return n % 2 === 0 && n >= 4 && k % (n / 2) === 0;
    case "square_all":
      return n === 4;
    case "tri_c_sq":
      if (n !== 3) return false;
      return pred.cs.some((c) => k % c === 0 && isPerfectSquare(k / c));
    case "radial_subdiv":
      return (
        (k % n === 0 && isPerfectSquare(k / n)) ||
        (k % (2 * n) === 0 && isPerfectSquare(k / (2 * n)))
      );
    case "hex_even":
      return n === 6 && k % 2 === 0;
    case "k_eq_3n_odd":
      return n >= 5 && n % 2 === 1 && k === 3 * n;
    case "k_eq_3n_even":
      return n >= 4 && n % 2 === 0 && k === 3 * n;
    case "k_eq_3n_over_2_div4":
      return n >= 4 && n % 4 === 0 && 2 * k === 3 * n;
    case "k_eq_3n_over_2_odd_half":
      return n >= 6 && n % 4 === 2 && 2 * k === 3 * n;
    case "k_eq_5n_over_3_div6":
      return n >= 6 && n % 6 === 0 && 3 * k === 5 * n;
    case "hex_ts2":
      return n === 6 && hasNonTrivialSquareFactor(k);
    case "tri_3m":
      return n === 3 && k % 3 === 0;
    case "tri_cain_7t2": {
      if (n !== 3) return false;
      for (const base of [7, 14]) {
        if (k % base === 0) {
          const q = k / base;
          const t = Math.round(Math.sqrt(q));
          if (t * t === q && t >= 36) return true;
        }
      }
      return false;
    }
    case "tri_zhang_pqt2": {
      if (n !== 3) return false;
      for (const s of ZHANG_SEEDS) {
        if (k % s.pq === 0) {
          const q = k / s.pq;
          const t = Math.round(Math.sqrt(q));
          if (t * t === q && t >= s.tMin) return true;
        }
      }
      return false;
    }
    case "divides_4n":
      return k >= 2 && (4 * n) % k === 0;
    case "n_divides_2k":
      return k >= 2 && (2 * k) % n === 0;
    case "pentagon_glide":
      return n === 5 && [15, 25, 35, 45].some((base) => isPerfectSquare(k / base));
    case "six_sixteen":
      return n % 6 === 0 && 3 * k === 8 * n;
    case "lean_positive":
      return (k >= 2 && ((4 * n) % k === 0 || (2 * k) % n === 0)) ||
        (n % 6 === 0 && (3 * k === 5 * n || 3 * k === 8 * n)) ||
        n === 4 || (n === 6 && (k % 2 === 0 || k % 3 === 0 ||
          k === 5 || k === 7 || hasNonTrivialSquareFactor(k)));
    case "thirds_to_three":
      return k >= 2 && (3 * k) % n === 0 && k <= 3 * n && 3 * k !== 7 * n &&
        (n % 2 === 0 || (3 * k !== 5 * n && 3 * k !== 8 * n));
    case "sixths_of_eight":
      return k >= 2 && n % 2 === 0 && (6 * k) % n === 0 && (8 * n) % k === 0;
    case "odd_glide": {
      if (n < 5 || n % 2 === 0 || k % n !== 0) return false;
      const q = k / n;
      const bound = 1 / Math.tan(Math.PI / (2 * n)) ** 2;
      for (let t = 1; t * t <= q; t++) {
        if (q % (t * t) !== 0) continue;
        const m = q / (t * t);
        if (m >= 3 && m % 2 === 1 && m < bound) return true;
      }
      return false;
    }
    case "odd_rings": {
      if (n < 5 || n % 2 === 0 || k % n !== 0) return false;
      const q = k / n;
      const bound = 1 / Math.tan(Math.PI / (2 * n)) ** 2;
      for (let t = 2; t * t <= q; t++) {
        if (q % (t * t) !== 0) continue;
        const m = q / (t * t);
        if (m >= 3 && m % 2 === 1 && m < bound) return true;
      }
      return false;
    }
    case "equilateral_rings":
      return n >= 9 && n % 3 === 0 && isPerfectSquare(k / (3 * n));
    case "uniform_scale": {
      // Test the reduced ratio: the input polygon and piece count are nt and kt.
      if (!Number.isSafeInteger(n) || !Number.isSafeInteger(k) || n < 7000) return false;
      const t = gcd(n, k), m = k / t;
      if (m < 3 || t < 7000) return false;
      if ((m === 3 || m === 6) && t >= 11000) return true;
      if (BigInt(t) >= 7000n * (BigInt(m / gcd(2, m)) - 1n)) return true;
      return t >= 32768 && 32n * BigInt(Math.max(m - 6, 0)) <= 27n * BigInt(t) ** 2n;
    }
    case "cubic_range": {
      if (!Number.isSafeInteger(n) || !Number.isSafeInteger(k) || n < 32768 || k < 2) return false;
      const N = BigInt(n), K = BigInt(k);
      if (gcd(n, k) < 32768 && !(n >= 98304 && K >= 11n * N * BigInt(gcd(2, k)))) return false;
      return (n >= 2 ** 28 ? 3n : 32n) * (K - 2n * N) <= N ** 3n;
    }
    case "even_parts": {
      const exact = x => typeof x === "bigint" || Number.isSafeInteger(x);
      return exact(n) && exact(k) && k >= 2 && BigInt(k) % 2n === 0n;
    }
    case "gcd_at_least_two":
      return Number.isSafeInteger(n) && Number.isSafeInteger(k) && k >= 2 && gcd(n, k) >= 2;
    case "totient": {
      const g = gcd(n, k), m = k / g;
      if (g < 3 || m % 4 === 0 || (m % 2 === 1 && (g & (g - 1)) === 0)) return false;
      return totient(n) <= 2 * totient(2 * g);
    }
    case "six_bars":
      return n % 6 === 0 && n % 18 !== 0 && k % (n / 3) === 0;
    case "odd_three_parts":
      return k >= 9 && k % 6 === 3 && (3 * n === 5 * k || 3 * n === 10 * k);
    case "least_prime":
      if (k < 2 || k >= n) return false;
      for (let p = 2; p <= k && p * p <= n; p++) if (n % p === 0) return false;
      return true;
    case "even_angles":
      return n >= 5 && n % 2 === 1 && k >= 6 && k % 2 === 0;
    case "prime_power_orientation":
      // The prime in the assumed period is independent of the number of sides.
      return n >= 5 && k >= 3;
    case "coprime_rotation_period": {
      // Show the restriction only where it excludes a coprime period.
      if (n < 5 || k < 3 || k >= n) return false;
      let odd = n;
      while (odd % 2 === 0) odd /= 2;
      return k < totient(n) + (odd > 1 ? 1 : 0);
    }
    case "reflection_pair_five":
      return k === 5 && n >= 11 && gcd(n, 30) === 1 &&
        2 * totient(n) - n >= (n % 7 === 0 ? 11 : 9);
    case "odd_six":
      return k === 6 && n >= 5 && gcd(n, 6) === 1;
    case "k_eq_4":
      return k === 4;
    case "k_eq_4a":
      return k % 4 === 0 && n % (k / 4) === 0;
    case "trisection_impossible":
      return k === 3 && n !== 4 && n % 3 !== 0;
    // Restricted shape or grid results, never unconditional exclusions.
    case "disc_two_three":
      return n !== 4 && (k === 2 || k === 3);
    case "square_odd":
      return n === 4 && k % 2 === 1;
    case "square_odd_prime":
      return n === 4 && k > 2 && isPrime(k);
    case "triangle_grid_parity":
      return n === 3 && k % 4 === 2;
    case "triangle_tile_angles":
      return n >= 5 && n !== 6;
    case "tri_prime_gt3":
      return n === 3 && k > 3 && isPrime(k);
    case "triangle_convex_prime":
      return n === 3 && ((k >= 5 && isPrime(k)) ||
        (k >= 10 && k % 2 === 0 && isPrime(k / 2)));
    case "tri_p_mod24_7": {
      if (n !== 3) return false;
      const sf = squareFreePart(k);
      return isPrime(sf) && sf % 24 === 7;
    }
    case "explicit_pairs":
      return pred.pairs.some(([pn, pk]) => pn === n && pk === k);
    case "asymptotic_only":
      return false;
    default:
      return false;
  }
}

export const TIER_RANK = {
  elementary: 10,
  explicit_verified: 9, // lean_verified, exact_symbolic, published
  peer_reviewed: 8,
  human_preprint: 7,
  "Lv.3": 6,
  "Lv.2": 5,
  "Lv.1": 3,
  "Lv.0": 1,
};

export function isVerifiedTier(tier) {
  return (
    tier === "elementary" ||
    tier === "lean_verified" ||
    tier === "exact_symbolic" ||
    tier === "published" ||
    tier === "peer_reviewed" ||
    tier === "human_preprint" ||
    tier === "Lv.3" ||
    tier === "Lv.2"
  );
}

/**
 * Build an indexed AtlasEngine around all loaded JSON datasets.
 */
export class AtlasEngine {
  constructor(datasets) {
    this.meta = datasets.meta;
    this.contributors = datasets.contributors;
    this.constructions = datasets.constructions;
    this.families = datasets.families;
    this.existence = datasets.existence;
    this.impossibility = datasets.impossibility;
    this.openProblems = datasets.openProblems;
    this.tableAnnotations = datasets.tableAnnotations;

    this.contributorMap = new Map(this.contributors.map((c) => [c.id, c]));
    this.constructionMap = new Map(this.constructions.map((c) => [c.id, c]));
    this.familyMap = new Map(this.families.map((f) => [f.id, f]));

    // Index explicit constructions and open cases by "n,k"
    this.constructionsByCell = new Map();
    for (const c of this.constructions) {
      const key = `${c.n},${c.k}`;
      if (!this.constructionsByCell.has(key)) this.constructionsByCell.set(key, []);
      this.constructionsByCell.get(key).push(c);
    }

    this.openCaseByCell = new Map();

    this.lv0ByCell = new Map();
    for (const rec of this.tableAnnotations.lv0_table_records) {
      for (const [n, k] of rec.pairs) {
        const key = `${n},${k}`;
        if (!this.lv0ByCell.has(key)) this.lv0ByCell.set(key, []);
        this.lv0ByCell.get(key).push(rec);
      }
    }

    // Unified selectable theorem list for the interactive matrix overlay & set comparisons
    this.selectableTheorems = [
      ...this.families.map((f) => ({
        id: f.id,
        kind: "family",
        tier: f.tier,
        name_en: f.name_en,
        name_zh: f.name_zh,
        scope_en: f.scope_en,
        scope_zh: f.scope_zh,
        predicate: f.predicate,
        contributors: f.contributors,
      })),
      ...this.existence
        .filter((e) => e.predicate.matrix !== false && e.predicate.type !== "asymptotic_only" &&
          !this.families.some((f) => f.predicate.type === e.predicate.type && f.predicate.type !== "explicit_pairs"))
        .map((e) => ({
          id: e.id,
          kind: "existence",
          tier: e.level,
          name_en: e.title_en,
          name_zh: e.title_zh,
          scope_en: e.scope_en,
          scope_zh: e.scope_zh,
          predicate: e.predicate,
          contributors: e.contributors,
        })),
      ...this.impossibility.map((imp) => ({
        id: imp.id,
        kind: imp.scope === "unconditional" ? "impossibility" : "impossibility_restricted",
        tier: imp.level,
        name_en: imp.title_en,
        name_zh: imp.title_zh,
        scope_en: imp.scope_en,
        scope_zh: imp.scope_zh,
        predicate: imp.predicate,
        contributors: imp.contributors,
      })),
    ];
    this.theoremMap = new Map(this.selectableTheorems.map((t) => [t.id, t]));
    this._cellCache = new Map();
    // A verified solution retires the open note in both the list and the inspector.
    for (const oc of this.openProblems.landmark_open_cases) {
      if (this.classifyCell(oc.n, oc.k, { verifiedOnly: true }).status === "unknown") {
        this.openCaseByCell.set(`${oc.n},${oc.k}`, oc);
      }
    }
  }

  frontierGroups() {
    const groups = { unknown: [], lv1: [], impossible_provisional: [], lv0: [] };
    const cases = new Map(this.openCaseByCell);
    // Include related draft cases, even without a separate open-problem note.
    for (const p of this.openProblems.general_problems) {
      for (const [n, k] of p.related_cells) {
        const key = `${n},${k}`;
        if (!cases.has(key) && this.classifyCell(n, k).status !== "unknown") cases.set(key, { n, k });
      }
    }
    for (const { n, k } of [...cases.values()].sort((a, b) => a.n - b.n || a.k - b.k)) {
      const status = this.classifyCell(n, k).status;
      groups[status]?.push({ n, k });
    }
    return groups;
  }

  /**
   * Gather every mathematical record touching (n, k) without flattening.
   * Memoized per (n, k) so matrix rebuilds, filtering, and +10 expansions stay instant.
   */
  inspectCell(n, k) {
    const key = `${n},${k}`;
    let cached = this._cellCache.get(key);
    if (!cached) {
      const constructions = this.constructionsByCell.get(key) || [];
      const families = this.families.filter((f) => evalPredicate(f.predicate, n, k));
      const existence = this.existence.filter((e) => evalPredicate(e.predicate, n, k));
      const impossibility = this.impossibility.filter((imp) => evalPredicate(imp.predicate, n, k));
      const lv0Notes = this.lv0ByCell.get(key) || [];
      cached = { n, k, constructions, families, existence, impossibility, lv0Notes };
      this._cellCache.set(key, cached);
    }
    return { ...cached, openCase: this.openCaseByCell.get(key) || null };
  }

  /**
   * Compute display classification of cell (n, k) given active view filters.
   * Returns { status, countNonElem, hasConnected, hasSimplyConnected, matchesFilter, detail }.
   */
  classifyCell(n, k, opts = {}) {
    const {
      verifiedOnly = false,
      contributor = "all",
      topology = "all",
      tier = "all",
    } = opts;

    if (n < 3) {
      const matchesFilter =
        contributor === "all" &&
        (tier === "all" || tier === "elementary" || tier === "proved") &&
        (topology === "all" ||
          topology === "connected" ||
          topology === "simply_connected" ||
          topology === "orientation_preserving");
      return {
        status: "elementary",
        multiCount: 0,
        showMultiPip: false,
        hasExplicit: false,
        hasConnected: true,
        hasSimplyConnected: true,
        hasOpenNote: false,
        matchesFilter,
        info: {
          n,
          k,
          constructions: [],
          families: [],
          existence: [],
          impossibility: [],
          openCase: null,
          lv0Notes: [],
        },
      };
    }

    const info = this.inspectCell(n, k);

    if (verifiedOnly) {
      info.impossibility = info.impossibility.filter((i) => isVerifiedTier(i.level));
      info.families = info.families.filter((f) => isVerifiedTier(f.tier));
      info.constructions = info.constructions.filter((c) => isVerifiedTier(c.verification.status));
      info.existence = info.existence.filter((e) => isVerifiedTier(e.level));
      info.lv0Notes = [];
    }
    // Classify only the evidence shown by the inspector.
    const elemFamilies = info.families.filter((f) => f.category === "elementary");
    const nonElemFamilies = info.families.filter(
      (f) => f.category !== "elementary"
    );
    const activeConstructions = info.constructions;
    const activeExistence = info.existence;
    const uncondImp = info.impossibility.filter(
      (imp) => imp.scope === "unconditional" && isVerifiedTier(imp.level)
    );
    const provImp = info.impossibility.filter(
      (imp) =>
        (imp.scope === "unconditional_provisional" ||
          (imp.scope === "unconditional" && !isVerifiedTier(imp.level))) &&
        !verifiedOnly
    );
    const activeLv0 = verifiedOnly ? [] : info.lv0Notes;

    // Determine primary status (strictly preserving distinctions)
    let status = "unknown";
    if (uncondImp.length > 0) {
      status = "impossible";
    } else if (
      // The reference chart groups hexagon even-part constructions and direct
      // triangle subdivisions with elementary cells. Keep all original sources.
      elemFamilies.length > 0 ||
      nonElemFamilies.some((f) =>
        f.id === "fam-hex-kuyanov-2k" ||
        (f.id === "fam-tri-patrakeev-family" && k !== 5 && k !== 15)
      )
    ) {
      status = "elementary";
    } else if (
      activeConstructions.length > 0 ||
      nonElemFamilies.some((f) => f.category === "constructive" && isVerifiedTier(f.tier))
    ) {
      status = "explicit";
    } else if (
      nonElemFamilies.some((f) => f.tier === "Lv.3") ||
      activeExistence.some((e) => e.level === "Lv.3" || e.level === "peer_reviewed")
    ) {
      status = "lv3";
    } else if (
      nonElemFamilies.some((f) => f.tier === "Lv.2") ||
      activeExistence.some((e) => e.level === "Lv.2")
    ) {
      status = "lv2";
    } else if (
      nonElemFamilies.some((f) => f.tier === "Lv.1") ||
      activeExistence.some((e) => e.level === "Lv.1")
    ) {
      status = "lv1";
    } else if (provImp.length > 0) {
      status = "impossible_provisional";
    } else if (
      nonElemFamilies.some((f) => f.tier === "Lv.0") ||
      activeExistence.some((e) => e.level === "Lv.0") ||
      activeLv0.length > 0
    ) {
      status = "lv0";
    }

    // Count distinct non-elementary entries so multi-result cells show a subtle indicator
    const nonElemIds = new Set();
    for (const c of activeConstructions) nonElemIds.add("c:" + c.id);
    for (const f of nonElemFamilies) nonElemIds.add("f:" + f.id);
    for (const e of activeExistence) {
      if (e.id === "ex-universal-four-dtq" && nonElemIds.has("f:fam-universal-four")) continue;
      if (e.id === "ex-four-a-4454aa" && nonElemIds.has("f:fam-four-a")) continue;
      if (e.id === "ex-yingqi-tri-3m" && nonElemIds.has("f:fam-yingqi-tri-3m")) continue;
      nonElemIds.add("e:" + e.id);
    }
    for (const i of [...uncondImp, ...provImp]) nonElemIds.add("i:" + i.id);
    for (const l of activeLv0) nonElemIds.add("l:" + l.id);

    const hasConnected =
      elemFamilies.some((f) => f.connected) ||
      activeConstructions.some((c) => c.topology.connected || c.topology.path_connected) ||
      nonElemFamilies.some((f) => f.connected);

    const hasSimplyConnected =
      elemFamilies.some((f) => f.simply_connected) ||
      activeConstructions.some((c) => c.topology.simply_connected) ||
      nonElemFamilies.some((f) => f.simply_connected);

    const hasOrientPreserving =
      elemFamilies.some((f) => f.orientation_preserving) ||
      activeConstructions.some((c) => c.topology.orientation_preserving) ||
      nonElemFamilies.some((f) => f.orientation_preserving) ||
      activeExistence.some(
        (e) =>
          e.predicate.type === "direct_divisibility" ||
          (e.predicate.type === "libra_da_36" && [3n, 6n].some(q => {
            const N = BigInt(n), K = BigInt(k);
            if (K % q !== 0n) return false;
            const a = K / q;
            return a > 0n && N % a === 0n && (q === 3n ? a >= 3800n :
              a >= 5400n || (a >= 1900n && (N / a) % 2n === 0n));
          })) ||
          e.orientation_preserving_pairs &&
          e.orientation_preserving_pairs.some(([en, ek]) => en === n && ek === k)
      );

    // Check active facet filters (used to dim non-matching cells)
    let matchesFilter = true;
    if (contributor !== "all") {
      const contribs = new Set();
      for (const c of activeConstructions) c.contributors.forEach((x) => contribs.add(x));
      for (const f of [...elemFamilies, ...nonElemFamilies]) f.contributors.forEach((x) => contribs.add(x));
      for (const e of activeExistence) e.contributors.forEach((x) => contribs.add(x));
      for (const imp of info.impossibility) imp.contributors.forEach((x) => contribs.add(x));
      for (const l of activeLv0) l.contributors.forEach((x) => contribs.add(x));
      if (!contribs.has(contributor)) matchesFilter = false;
    }

    if (matchesFilter && topology !== "all") {
      if (topology === "connected" && !hasConnected) matchesFilter = false;
      if (topology === "simply_connected" && !hasSimplyConnected) matchesFilter = false;
      if (topology === "orientation_preserving" && !hasOrientPreserving) matchesFilter = false;
      if (topology === "multi" && nonElemIds.size < 2) matchesFilter = false;
      if (topology === "open_noted" && !info.openCase) matchesFilter = false;
    }

    if (matchesFilter && tier !== "all") {
      if (tier === "proved" && !["elementary", "explicit", "lv2", "lv3"].includes(status)) matchesFilter = false;
      if (tier === "reported" && !["lv1", "lv0"].includes(status)) matchesFilter = false;
      if (tier === "elementary" && status !== "elementary") matchesFilter = false;
      if (tier === "explicit" && activeConstructions.length === 0 && status !== "explicit") matchesFilter = false;
      if (tier === "lv2" && status !== "lv2" && !activeExistence.some((e) => e.level === "Lv.2") && !nonElemFamilies.some((f) => f.tier === "Lv.2") && !activeConstructions.some((c) => c.verification.status === "lean_verified") && !uncondImp.some((i) => i.level === "Lv.2")) matchesFilter = false;
      if (tier === "lv1" && status !== "lv1" && !uncondImp.some((i) => i.level === "Lv.1") && status !== "impossible_provisional" && !nonElemFamilies.some((f) => f.tier === "Lv.1") && !activeExistence.some((e) => e.level === "Lv.1")) matchesFilter = false;
      if (tier === "lv0" && status !== "lv0" && activeLv0.length === 0) matchesFilter = false;
      if (tier === "impossible" && status !== "impossible" && status !== "impossible_provisional") matchesFilter = false;
      if (tier === "unknown" && status !== "unknown") matchesFilter = false;
    }

    const showMultiPip =
      activeConstructions.length >= 2 ||
      (status !== "elementary" && nonElemIds.size >= 2) ||
      (status === "elementary" && activeConstructions.length >= 1);

    return {
      status,
      multiCount: nonElemIds.size,
      showMultiPip,
      hasExplicit: activeConstructions.length > 0,
      hasConnected,
      hasSimplyConnected,
      hasOpenNote: Boolean(info.openCase),
      matchesFilter,
      info,
    };
  }

  /**
   * Evaluate multi-theorem selection overlay for cell (n, k).
   * Returns { hit: boolean, role: 'none'|'only_a'|'only_b'|'both'|'hit' }.
   */
  evalTheoremOverlay(n, k, selectedIds, mode = "union") {
    if (!selectedIds || selectedIds.length === 0) return { hit: false, role: "none" };
    const hits = selectedIds.map((id) => {
      const th = this.theoremMap.get(id);
      return th ? evalPredicate(th.predicate, n, k) : false;
    });

    if (selectedIds.length === 1) {
      return { hit: hits[0], role: hits[0] ? "only_a" : "none" };
    }

    if (mode === "union") {
      const any = hits.some(Boolean);
      return { hit: any, role: any ? "hit" : "none" };
    }
    if (mode === "intersection") {
      const all = hits.every(Boolean);
      return { hit: all, role: all ? "both" : "none" };
    }
    if (mode === "difference") {
      // A \ (B U C ...)
      const diff = hits[0] && !hits.slice(1).some(Boolean);
      return { hit: diff, role: diff ? "only_a" : "none" };
    }
    if (mode === "venn") {
      // Compare first theorem A vs union of remaining theorems B
      const inA = hits[0];
      const inB = hits.slice(1).some(Boolean);
      if (inA && inB) return { hit: true, role: "both" };
      if (inA) return { hit: true, role: "only_a" };
      if (inB) return { hit: true, role: "only_b" };
      return { hit: false, role: "none" };
    }
    return { hit: false, role: "none" };
  }

  /**
   * Compute summary statistics across the grid n in [3..maxN], k in [1..maxK].
   */
  computeStats(maxN, maxK, opts = {}) {
    const counts = {
      total: 0,
      elementary: 0,
      explicit: 0,
      lv3: 0,
      lv2: 0,
      lv1: 0,
      lv0: 0,
      impossible: 0,
      impossible_provisional: 0,
      unknown: 0,
      multi: 0,
    };
    for (let n = 3; n <= maxN; n++) {
      for (let k = 1; k <= maxK; k++) {
        counts.total++;
        const cell = this.classifyCell(n, k, opts);
        counts[cell.status] = (counts[cell.status] || 0) + 1;
        if (cell.multiCount >= 2) counts.multi++;
      }
    }
    return counts;
  }
}
