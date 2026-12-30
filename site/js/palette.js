/**
 * Perceptual OKLab / OKLCH geometric coloring engine + hand-curated palettes
 * for regular polygon dissections.
 *
 * Design principles:
 *  1. Each congruent part (all its disconnected components) shares one color.
 *  2. Color groupings reveal symmetry orbits, translation bundles, reflection
 *     halves, and petal/ring structures.
 *  3. Shared edges maintain clear perceptual lightness & hue contrast in OKLab.
 *  4. Author-crafted palettes are preserved per construction (with optional
 *     toggle when a historic palette and a structure-highlighted variant coexist).
 *  5. Stroke weight and style adapt to polygon density so thin connected
 *     filaments and tiny mosaic pieces are never swallowed by thick white lines.
 */

export const FAMILY_ORDER = ["warm", "cool", "sage", "plum", "indigo"];

const FAMILY_SPECS = {
  warm:   { h: 36,  drift: 44,  c: 0.135, lMin: 0.44, lMax: 0.84 },
  cool:   { h: 212, drift: -40, c: 0.105, lMin: 0.36, lMax: 0.80 },
  sage:   { h: 146, drift: -26, c: 0.108, lMin: 0.40, lMax: 0.82 },
  plum:   { h: 332, drift: 30,  c: 0.112, lMin: 0.38, lMax: 0.80 },
  indigo: { h: 266, drift: -18, c: 0.115, lMin: 0.38, lMax: 0.81 },
};

export const CURATED_SMALL = [
  "#1B9488",
  "#D34754",
  "#E0A22E",
  "#6E5CC0",
  "#266294",
  "#C45982",
  "#4D8C54",
];

/**
 * Hand-crafted per-construction palettes & visual profiles.
 * Fields:
 *   colors: default color array matching geom.motions order
 *   stroke: "white" | "ink" | "soft-ink" | "self"
 *   strokePx: optional explicit pixel width on standard stage
 *   ghost: "pastel" | "vellum" (preferred unrevealed background style)
 *   alt: optional alternate palette { label_en, label_zh, colors }
 */
export const CURATED_VISUALS = {
  // (1) Classic dodecagon-9-dtq (dodecagon-motion.svg)
  "dodecagon-9-dtq": {
    colors: [
      "#DF3E43", "#2AAAC5", "#F7C62F",
      "#6158BA", "#A2397D", "#13805C",
      "#F18019", "#115475", "#89BB47",
    ],
    stroke: "white",
    strokePx: 1.25,
    ghost: "pastel",
  },

  // (2) gallery-12-18-pair: 6 folding-fan triples (teal, vermilion, indigo, gold, lake, rose)
  "gallery-12-18-pair": {
    colors: [
      "#36A69A", "#075866", "#9BDCC9",
      "#E77855", "#A13B42", "#F8B59A",
      "#8582CE", "#413E81", "#C2BCF0",
      "#EBA436", "#AD5B21", "#F8D580",
      "#4C91BD", "#214671", "#A0CEE0",
      "#CA688E", "#783660", "#F0ADC2",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "pastel",
  },

  // (3) gallery-12-18-three: 12 deep/light cool + 6 glowing warm voids
  "gallery-12-18-three": {
    colors: [
      "#174A70", "#7CC4BC", "#354D94", "#99BEDD",
      "#116564", "#8CD5C4", "#344775", "#90BDDB",
      "#126A85", "#A0D8CB", "#424B85", "#7CB6D0",
      "#962743", "#CC4B24", "#F6AC32", "#F8D27C", "#ED708A", "#933B70",
    ],
    stroke: "white",
    strokePx: 1.0,
    ghost: "vellum",
  },

  // (4a) dodecagon-16-kermanx-compact (kermanx)
  "dodecagon-16-kermanx-compact": {
    colors: [
      "#1E315B", "#ECA42A", "#2D5690", "#FADB79",
      "#508ABE", "#CC611E", "#493E91", "#FFB193",
      "#772455", "#0A514D", "#B33150", "#0A9686",
      "#E4567D", "#8AD6B6", "#A65390", "#50AEBB",
    ],
    stroke: "white",
    strokePx: 0.88,
    ghost: "vellum",
  },

  // (4b) dodecagon-16-kermanx-connected (kermanx — same 16 motions, fine connected bridges)
  "dodecagon-16-kermanx-connected": {
    colors: [
      "#1E315B", "#ECA42A", "#2D5690", "#FADB79",
      "#508ABE", "#CC611E", "#493E91", "#FFB193",
      "#772455", "#0A514D", "#B33150", "#0A9686",
      "#E4567D", "#8AD6B6", "#A65390", "#50AEBB",
    ],
    stroke: "soft-ink",
    strokePx: 0.42,
    ghost: "vellum",
  },

  // (5) gallery-12-20-seven: 12 cool + 8 warm core/reflected
  "gallery-12-20-seven": {
    colors: [
      "#0C4B61", "#94D0B6", "#558BCD",
      "#3B4077", "#9DDADC", "#278BA1",
      "#075358", "#A1D6B6", "#638FBE",
      "#253E65", "#98C8EA", "#2B9097",
      "#E29A25", "#922343", "#F8D66D", "#D04530",
      "#FAD690", "#DD5A73", "#E39346", "#A53C68",
    ],
    stroke: "white",
    strokePx: 0.92,
    ghost: "vellum",
  },

  // (6) pentagon-15-kuyanov (Fedor Kuyanov): 5 glide-reflection triples
  "pentagon-15-kuyanov": {
    colors: [
      "#1B5D6D", "#F0AD48", "#7FC9BD",
      "#38497C", "#DB573B", "#9DB4E2",
      "#0A6764", "#E99636", "#8AD4BE",
      "#3B5892", "#CC4B3D", "#94C6E8",
      "#265366", "#F3BF55", "#79C1C2",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "pastel",
  },

  // (7) pentagon-15-dtq: Exact original pentagon-15/pentagon-15.svg colors + orbit-grouped toggle
  "pentagon-15-dtq": {
    colors: [
      "#0E978F", "#4275AB", "#D76043", "#7A5787", "#164866",
      "#5A5D98", "#0F676B", "#2D3D72", "#E59523", "#B13E54",
      "#F67947", "#F4D678", "#36AFAD", "#8DCAA2", "#F3B444",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "pastel",
    defaultLabel_en: "Original SVG",
    defaultLabel_zh: "原图配色",
    alt: {
      label_en: "Orbit contrast",
      label_zh: "按轨道着色",
      colors: [
        // 0..4 Base C5 orbit: deep marine / indigo jewels
        "#124B6B", "#256699", "#3B4A8B", "#0F6E72", "#2C5882",
        // 5..9 Shifted orbit: luminous mint / seafoam / sky
        "#7AC9B8", "#92C8E4", "#6BB3C9", "#9DD8AC", "#86B8DC",
        // 10..14 Reflected orbit: rich vermilion / ochre / coral / plum
        "#D9533F", "#EFA93B", "#B83B5E", "#F4CE6A", "#E27848",
      ],
    },
  },

  // (8) pentagon-30-dtq: Five-petal flower with 45 micro-components per part (pentagon-30.svg)
  "pentagon-30-dtq": {
    colors: [
      "#C3422D", "#293876", "#95501B", "#145C56", "#164766",
      "#384B8B", "#AF6D21", "#207C6B", "#1A647B", "#9D362A",
      "#D56A48", "#4861A5", "#D28E30", "#439E80", "#257F96",
      "#7389BE", "#E9AD49", "#68B99A", "#389EA6", "#EB8058",
      "#F3A771", "#97B0D5", "#F8D684", "#A3D8A2", "#67BDBE",
      "#BDCFE3", "#F3C46A", "#C9E6BF", "#A2D9CE", "#F8C088",
    ],
    stroke: "ink",
    strokePx: 0.55,
    ghost: "vellum",
  },

  // Classic flagships preserved faithfully
  "pentagon-4-dtq": {
    colors: ["#1B9488", "#E0A22E", "#D34754", "#6E5CC0"],
    stroke: "white",
    strokePx: 1.0,
    ghost: "pastel",
  },
  "octagon-6-dtq": {
    colors: ["#DF3E43", "#6158BA", "#2AAAC5", "#A2397D", "#F7C62F", "#13805C"],
    stroke: "white",
    strokePx: 0.72,
    ghost: "pastel",
  },
  "triangle-5-patrakeev": {
    colors: ["#768CC3", "#D88BAE", "#67B181", "#F0F063", "#E3B165"],
    stroke: "ink",
    strokePx: 0.95,
    ghost: "pastel",
    defaultLabel_en: "Original Kvantik",
    defaultLabel_zh: "Kvantik 原色",
    alt: {
      label_en: "Mineral ink",
      label_zh: "矿物深浅",
      colors: ["#266294", "#D34754", "#1B9488", "#E9B438", "#745CC2"],
    },
  },

  // Classic triangles, hexagons, and connected pentagon-4
  "pentagon-4-kermanx": {
    colors: ["#1B9488", "#E0A22E", "#D34754", "#6E5CC0"],
    stroke: "soft-ink",
    strokePx: 0.42,
    ghost: "vellum",
  },
  "triangle-10-garkavy": {
    colors: [
      "#184E73", "#84C8BE", "#D95F43", "#F2B644", "#55509A",
      "#2C938D", "#B93D64", "#366AA6", "#E88438", "#7CB564",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "pastel",
  },
  "triangle-15-guzenko": {
    colors: [
      "#164A70", "#C9484B", "#E8A236", "#598DC2", "#F4CE6A",
      "#217E7D", "#2E5E94", "#D86A44", "#82C6B8", "#9D426D",
      "#3F5899", "#F0AE5A", "#1C6E63", "#4F4A8E", "#E06D62",
    ],
    stroke: "white",
    strokePx: 0.95,
    ghost: "vellum",
  },
  "hexagon-5-kuyanov": {
    colors: ["#175E73", "#DF5A47", "#EAB038", "#2B9B8E", "#5A4F96"],
    stroke: "white",
    strokePx: 0.95,
    ghost: "pastel",
  },
  "hexagon-7-kuyanov": {
    colors: ["#174F73", "#D84E4E", "#289C92", "#E8A934", "#5B54A0", "#8CC46A", "#C44E82"],
    stroke: "white",
    strokePx: 0.9,
    ghost: "pastel",
  },

  // Gallery cousins of (12, 18), (12, 20), and (6, 10)
  "gallery-8-12-pair": {
    colors: [
      "#36A69A", "#075866", "#9BDCC9",
      "#E77855", "#A13B42", "#F8B59A",
      "#8582CE", "#413E81", "#C2BCF0",
      "#EBA436", "#AD5B21", "#F8D580",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "pastel",
  },
  "gallery-8-12-three": {
    colors: [
      "#174A70", "#7CC4BC", "#354D94", "#99BEDD",
      "#116564", "#8CD5C4", "#3B4A85", "#90BDDB",
      "#9C2B46", "#D95B2B", "#F2AE34", "#D96688",
    ],
    stroke: "white",
    strokePx: 1.05,
    ghost: "vellum",
  },
  "octagon-12-4454aa": {
    // 8 cool rotated parts (0,1, 3,4, 6,7, 9,10) with high intra-cool separation + 4 warm translated parts (2,5,8,11)
    colors: [
      "#153F6B", "#7AD0BE", "#D95738",
      "#4D3E8F", "#9CC2EC", "#F2AE30",
      "#0B6E5C", "#BCE39A", "#B23058",
      "#2977A8", "#C8B8EC", "#E87A44",
    ],
    stroke: "soft-ink",
    strokePx: 0.52,
    ghost: "vellum",
  },
  "gallery-10-15-two": {
    colors: [
      "#174A70", "#7CC4BC", "#354D94", "#99BEDD", "#116564",
      "#8CD5C4", "#344775", "#90BDDB", "#146B84", "#A0D8CB",
      "#A12E48", "#D65529", "#F4AE34", "#E67289", "#8E3E78",
    ],
    stroke: "white",
    strokePx: 1.0,
    ghost: "vellum",
  },
  "gallery-14-21-two": {
    colors: [
      "#174A70", "#7CC4BC", "#354D94", "#99BEDD", "#116564", "#8CD5C4", "#344775",
      "#90BDDB", "#126A85", "#A0D8CB", "#424B85", "#86BBD4", "#1A5D68", "#9AD4BC",
      "#962743", "#CC4B24", "#F2A832", "#F7CE70", "#E56D88", "#943C72", "#D97542",
    ],
    stroke: "white",
    strokePx: 0.92,
    ghost: "vellum",
  },
  "gallery-18-30-seven": {
    // 18 alternating cool spokes + 12 distinctly separated warm core pairs (alternating deep berry/bright gold/vermilion/plum)
    colors: [
      "#0C4B61", "#94D0B6", "#558BCD", "#3B4077", "#9DDADC", "#278BA1",
      "#075358", "#A1D6B6", "#638FBE", "#253E65", "#98C8EA", "#2B9097",
      "#15546E", "#8ACDB8", "#4D7EC2", "#35447C", "#94D2D6", "#237E99",
      "#E59C26", "#8F2242", "#F8D86A", "#D2442D", "#F4B888", "#9D3A7A",
      "#C85B24", "#702958", "#E6C23A", "#DA546B", "#F9E29A", "#B2303B",
    ],
    stroke: "white",
    strokePx: 0.72,
    ghost: "vellum",
  },
  "gallery-24-40-seven": {
    // 24 alternating cool spokes + 16 alternating warm core pairs (no adjacent core repeat)
    colors: [
      "#0C4B61", "#94D0B6", "#558BCD", "#3B4077", "#9DDADC", "#278BA1",
      "#075358", "#A1D6B6", "#638FBE", "#253E65", "#98C8EA", "#2B9097",
      "#15546E", "#8ACDB8", "#4D7EC2", "#35447C", "#94D2D6", "#237E99",
      "#0E575D", "#9AD4BA", "#5B89C4", "#2D426D", "#91C6E4", "#288894",
      "#E69D26", "#8E2142", "#F8DA6E", "#CE412C", "#F6BA86", "#742B5E", "#C45A22", "#E4607C",
      "#B3303C", "#F4CE52", "#9A3778", "#EC8A38", "#7C2644", "#FAD990", "#D94B4E", "#E6B438",
    ],
    stroke: "white",
    strokePx: 0.58,
    ghost: "vellum",
  },
  "gallery-6-10-rectangles": {
    colors: [
      "#A73E42", "#D3533E", "#E67A45", "#F0A952", "#F5CB6B",
      "#2F4165", "#2C6082", "#237E93", "#389F9D", "#78C4AC",
    ],
    stroke: "white",
    strokePx: 1.0,
    ghost: "pastel",
  },

  // Glide-reflection equilateral-polygon star families
  "pentagon-15-analysis-eq7": {
    colors: [
      "#1B5D6D", "#F0AD48", "#7FC9BD",
      "#38497C", "#DB573B", "#9DB4E2",
      "#0A6764", "#E99636", "#8AD4BE",
      "#3B5892", "#CC4B3D", "#94C6E8",
      "#265366", "#F3BF55", "#79C1C2",
    ],
    stroke: "white",
    strokePx: 1.0,
    ghost: "pastel",
  },
  "heptagon-21-equilateral": {
    colors: [
      "#185B6B", "#F0AC46", "#7FC8BC",
      "#384A7E", "#D9563B", "#9AB4E2",
      "#0B6863", "#EA9738", "#8AD3BD",
      "#3B5992", "#CA493E", "#94C6E7",
      "#235268", "#F3BE54", "#77C0C2",
      "#47427A", "#E0694B", "#ACB6E4",
      "#146974", "#E59D3E", "#87D0CA",
    ],
    stroke: "white",
    strokePx: 0.9,
    ghost: "pastel",
  },
  "octagon-24-analysis-eq11": {
    colors: [
      "#185B6B", "#F0AC46", "#7FC8BC",
      "#384A7E", "#D9563B", "#9AB4E2",
      "#0B6863", "#EA9738", "#8AD3BD",
      "#3B5992", "#CA493E", "#94C6E7",
      "#235268", "#F3BE54", "#77C0C2",
      "#47427A", "#E0694B", "#ACB6E4",
      "#146974", "#E59D3E", "#87D0CA",
      "#2F4F84", "#CF5244", "#8EC0E2",
    ],
    stroke: "white",
    strokePx: 0.85,
    ghost: "pastel",
  },
  "gallery-9-27-rhombi": {
    colors: [
      "#164A6A", "#DF583A", "#7EC9BC",
      "#3A4B84", "#F2B63C", "#9CB7E4",
      "#0E6864", "#C23B58", "#8CD4BF",
      "#1F5776", "#E6793E", "#7DC2CE",
      "#444682", "#F5CB54", "#A9B5E2",
      "#11696E", "#D44E46", "#87D2C6",
      "#2A5386", "#EA9A3E", "#93C2E6",
      "#145A62", "#B6396A", "#84CEB6",
      "#354D7D", "#F1B046", "#9ABCE0",
    ],
    stroke: "white",
    strokePx: 0.82,
    ghost: "pastel",
  },
  "nonagon-27-analysis-eq13": {
    colors: [
      "#164A6A", "#DF583A", "#7EC9BC",
      "#3A4B84", "#F2B63C", "#9CB7E4",
      "#0E6864", "#C23B58", "#8CD4BF",
      "#1F5776", "#E6793E", "#7DC2CE",
      "#444682", "#F5CB54", "#A9B5E2",
      "#11696E", "#D44E46", "#87D2C6",
      "#2A5386", "#EA9A3E", "#93C2E6",
      "#145A62", "#B6396A", "#84CEB6",
      "#354D7D", "#F1B046", "#9ABCE0",
    ],
    stroke: "white",
    strokePx: 0.82,
    ghost: "pastel",
  },

  // High-complexity decagons & dodecagon
  "decagon-6-dtq": {
    colors: ["#164A73", "#90BADC", "#1A9B86", "#F4BF47", "#EA7246", "#B74A75"],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
  "decagon-8-4454aa": {
    // 0,1,4,5 direct; 3,2,7,6 reflected across 0°
    colors: ["#174B73", "#E8A234", "#1A9288", "#D9504A", "#3B5998", "#F4CD62", "#4B9FB4", "#AD396A"],
    stroke: "white",
    strokePx: 0.85,
    ghost: "vellum",
  },
  "decagon-8-kermanx-compact": {
    // 0..3 direct; 4..7 reflected across 0°
    colors: ["#1B3F6E", "#ECA12E", "#447EB4", "#F5CE6E", "#B83452", "#13857B", "#E26B46", "#6CC2B0"],
    stroke: "white",
    strokePx: 0.85,
    ghost: "vellum",
  },
  "decagon-8-kermanx-connected": {
    colors: ["#1B3F6E", "#ECA12E", "#447EB4", "#F5CE6E", "#B83452", "#13857B", "#E26B46", "#6CC2B0"],
    stroke: "soft-ink",
    strokePx: 0.4,
    ghost: "vellum",
  },
  "decagon-8-dtq": {
    // 0,2,4,6 direct; 1,3,5,7 reflected across 0°
    colors: ["#174C74", "#DF5544", "#447EB5", "#F0AA36", "#13867C", "#B6396A", "#6BC2B2", "#E9814C"],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
  "decagon-8-knop": {
    colors: ["#174C74", "#DF5544", "#447EB5", "#F0AA36", "#13867C", "#B6396A", "#6BC2B2", "#E9814C"],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
  "decagon-12-dtq": {
    // 0,1,2,3 quad A; 4,5,6,7 quad B (-72°); 8,9,10,11 quad C (off-center)
    colors: [
      "#184770", "#558DC0", "#8AC8BC", "#287686",
      "#B3344A", "#E56B45", "#F2AD3B", "#F6D478",
      "#473F88", "#8B69B5", "#2E8A64", "#98CE8E",
    ],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
  "decagon-14-yingqi": {
    // 0..9 C_10 well-spaced cool/jewel spectrum; 10..13 4 warm core/reflected
    colors: [
      "#143C68", "#74CEBC", "#4B3D8F", "#9CC2EE", "#0C6B5A",
      "#BCE39C", "#2974A6", "#C8B8EE", "#289C8E", "#6CA4D4",
      "#B53048", "#F4B434", "#DC5932", "#E87098",
    ],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
  "dodecagon-14-yingqi": {
    // 0..7 D_4 well-spaced cool spectrum; 8..13 D_3 warm spectrum
    colors: [
      "#143C68", "#72CEBC", "#4B3D8F", "#9CC2EE",
      "#0B6C5B", "#BEE29A", "#2A76A8", "#C8B8EE",
      "#9E2A45", "#F4B636", "#D4512C", "#F8DA82", "#C84E8A", "#E68248",
    ],
    stroke: "self",
    strokePx: 0.35,
    ghost: "vellum",
  },
};

// Match colors for corresponding parts in the synchronized comparisons.
CURATED_VISUALS["libra-sector-10-15"] = CURATED_VISUALS["gallery-10-15-two"];
CURATED_VISUALS["libra-sector-14-21"] = CURATED_VISUALS["gallery-14-21-two"];
CURATED_VISUALS["pentagon-4-latticedefect"] = {
  colors: CURATED_VISUALS["pentagon-4-dtq"].colors,
  stroke: "self", strokePx: 0.35, ghost: "vellum",
};

/**
 * Structured procedural palettes for multi-sector large gallery dissections
 * (k = 25..80) where rhythmic sector contrast reveals the symmetry group cleanly.
 */
function buildStructuredGalleryPalette(id, k) {
  // Glide chains: (5, 25), (7, 35), (9, 45), (7, 49) — m = 5 or 7 tiles per sector
  const glideMap = {
    "gallery-5-25-glide": [5, 5],
    "gallery-7-35-glide": [7, 5],
    "gallery-9-45-glide": [9, 5],
    "gallery-7-49-glide": [7, 7],
  };
  if (glideMap[id]) {
    const [n, m] = glideMap[id];
    const coolSets = [
      ["#154B6A", "#39889B", "#88CFC4", "#BBE5D8"],
      ["#324082", "#5D74B8", "#9DB5E4", "#CBD9F4"],
      ["#0F625E", "#36998C", "#86D2BE", "#BAE8D6"],
      ["#245888", "#5088BC", "#95C4E4", "#C3DFF2"],
      ["#4A3C84", "#786CB6", "#B2A8E0", "#D6D1F2"],
      ["#125B76", "#3E94A8", "#8AD2D0", "#BEE6E4"],
      ["#264874", "#547EB0", "#9ABCE2", "#C6DCF0"],
    ];
    // 7 distinct warm rows with high hue/lightness contrast across adjacent sectors (handles n = 5, 7, 9 cleanly)
    const warmSets = [
      ["#C44236", "#F2AE3C", "#F8D67C"],
      ["#9A2C58", "#E06884", "#F4B0C2"],
      ["#BD5224", "#F4C244", "#F9DF8E"],
      ["#A8303E", "#E47448", "#F6BC84"],
      ["#84326E", "#D65E72", "#F2A8AC"],
      ["#CC5E2A", "#EFA238", "#F7CE70"],
      ["#B23850", "#EC8258", "#F6C49C"],
    ];
    const out = [];
    for (let s = 0; s < n; s++) {
      // Ensure last sector (s = n - 1) never wraps onto row 0 when n > warmSets.length
      const cIdx = (s === n - 1 && s % coolSets.length === 0) ? 2 : s % coolSets.length;
      const wIdx = (s === n - 1 && s % warmSets.length === 0) ? 3 : s % warmSets.length;
      const cRow = coolSets[cIdx];
      const wRow = warmSets[wIdx];
      let ci = 0, wi = 0;
      for (let j = 0; j < m; j++) {
        out.push(j % 2 === 0 ? cRow[ci++ % cRow.length] : wRow[wi++ % wRow.length]);
      }
    }
    return { colors: out, stroke: "white", strokePx: k >= 45 ? 0.62 : 0.78, ghost: "pastel" };
  }

  // Octagon parallel strips: (8, 40) = 8 x 5 alternating cool/warm compass rose
  if (id === "gallery-8-40-strip" && k === 40) {
    const cools = [
      ["#134866", "#236E8E", "#3C96AE", "#72BDC8", "#AEE0DE"],
      ["#273E78", "#3F5FA0", "#6186C2", "#8FB0DC", "#C2D6EE"],
    ];
    const warms = [
      ["#9A333E", "#C8523A", "#E68042", "#F2AE52", "#F8D784"],
      ["#8E3856", "#BE526A", "#DF7A78", "#F0A88A", "#F8D0B4"],
    ];
    const out = [];
    for (let s = 0; s < 8; s++) {
      const ramp = s % 2 === 0 ? cools[(s >> 1) % 2] : warms[(s >> 1) % 2];
      out.push(...ramp);
    }
    return { colors: out, stroke: "white", strokePx: 0.65, ghost: "pastel" };
  }

  // Octagon herringbone strips: (8, 80) = 8 x (5 direct + 5 reflected interleaved)
  if (id === "gallery-8-80-strip" && k === 80) {
    const pairs = [
      [["#124864", "#246F8D", "#3F98AE", "#75C1CA", "#B2E2DE"], ["#9B323E", "#C8523C", "#E68244", "#F2B256", "#F8DA88"]],
      [["#943058", "#C84E68", "#E67676", "#F2A88C", "#FAD2B6"], ["#253E7C", "#3E60A6", "#6088C6", "#8EB4E0", "#C4DAF2"]],
    ];
    const out = [];
    for (let s = 0; s < 8; s++) {
      const [a, b] = pairs[s % 2];
      const flip = (s >> 1) % 2 === 1;
      const rA = flip ? [...a].reverse() : a;
      const rB = flip ? [...b].reverse() : b;
      for (let j = 0; j < 5; j++) out.push(rA[j], rB[j]);
    }
    return { colors: out, stroke: "white", strokePx: 0.45, ghost: "vellum" };
  }

  // gallery-10-25-alternating: 5 sectors x [2 direct cool, 3 reflected warm]
  if (id === "gallery-10-25-alternating" && k === 25) {
    const cools = [
      ["#12485B", "#4F9596"],
      ["#294378", "#688FC4"],
      ["#0F5E5B", "#52A496"],
      ["#224E78", "#5E98BF"],
      ["#354276", "#748EC2"],
    ];
    const warms = [
      ["#A33432", "#DC6F3C", "#F0B64C"],
      ["#96324E", "#D65E58", "#F2AE52"],
      ["#A8412C", "#E47E3C", "#F4C45A"],
      ["#9E3442", "#D86446", "#EDAE48"],
      ["#8F3658", "#D26362", "#F1B75C"],
    ];
    const out = [];
    for (let s = 0; s < 5; s++) out.push(...cools[s], ...warms[s]);
    return { colors: out, stroke: "white", strokePx: 0.82, ghost: "pastel" };
  }

  // gallery-10-60-alternating: inner 15 (5x3) + outer 45 (5x9: 4 warm reflected + 5 cool direct)
  if (id === "gallery-10-60-alternating" && k === 60) {
    const out = [];
    const innerC = ["#12495E", "#28447A", "#0F5E5B", "#23507C", "#36437A"];
    const innerW1 = ["#C44736", "#B63A56", "#CA5230", "#BC3E48", "#AE3B62"];
    const innerW2 = ["#F6C452", "#F4B464", "#F8CE5E", "#F4C056", "#F2B870"];
    for (let s = 0; s < 5; s++) out.push(innerC[s], innerW1[s], innerW2[s]);
    const outerW = ["#962D38", "#C84E38", "#E2803E", "#F4C466"];
    const outerC = ["#144B63", "#246E88", "#4394A8", "#76BAC2", "#ADDAD6"];
    const outerC2 = ["#2A4278", "#4262A2", "#6286C0", "#8EB0D8", "#BED4EC"];
    for (let s = 0; s < 5; s++) {
      const cBand = s % 2 === 0 ? outerC : outerC2;
      out.push(...outerW, ...cBand);
    }
    return { colors: out, stroke: "white", strokePx: 0.52, ghost: "vellum" };
  }

  // Concentric pairs bloom: (10, 45) (m=5) and (14, 63) (m=7)
  if ((id === "gallery-10-90-pairs" && k === 45) || (id === "gallery-14-126-pairs" && k === 63)) {
    const m = k / 9;
    const out = [];
    // Ring 1 (0..m-1): high-contrast jewel center pinwheel (alternating deep navy/bright teal/indigo/sky/emerald)
    const r1 = ["#143C68", "#349A9A", "#4D3E90", "#82C6DE", "#0E6B58", "#6C60B4", "#2876A8"];
    for (let s = 0; s < m; s++) out.push(r1[s % r1.length]);
    // Ring 2 (m..4m-1): warm coral/ochre pairs + plum reflected bridge
    const r2a = ["#D95F3E", "#E67B42", "#C94E48", "#DF6C3E", "#D25552", "#E27640", "#C44854"];
    const r2b = ["#F3B44B", "#F6C862", "#EEAA44", "#F4BE56", "#ECAA50", "#F5C45E", "#EBA648"];
    const r2g = ["#6D4A8C", "#5B5498", "#7E4884", "#645094", "#764A88", "#5E5296", "#7A4882"];
    for (let s = 0; s < m; s++) out.push(r2a[s % r2a.length], r2b[s % r2b.length], r2g[s % r2g.length]);
    // Ring 3 (4m..9m-1): fresh teal/seafoam/sky outer trio + warm apricot/rose reflected pair
    const r3 = [
      ["#247A8C", "#5CB2B6", "#9BD6CA", "#DF7E5A", "#F6BF82"],
      ["#38629E", "#6F98C8", "#A8C6E4", "#CA5C78", "#F0A4B4"],
    ];
    for (let s = 0; s < m; s++) out.push(...r3[s % 2]);
    return { colors: out, stroke: "white", strokePx: k >= 60 ? 0.55 : 0.65, ghost: "vellum" };
  }

  return null;
}

export function getConstructionVisual(geom) {
  if (!geom) return { stroke: "white", strokePx: 0.95, ghost: "pastel" };
  const entry = CURATED_VISUALS[geom.id];
  if (entry) return entry;
  const k = geom.motions ? geom.motions.length : 1;
  const structured = buildStructuredGalleryPalette(geom.id, k);
  if (structured) return structured;
  const protoCount = geom.prototype ? geom.prototype.length : 1;
  if (geom.strokeStyle === "ink") {
    return { stroke: "ink", strokePx: protoCount > 30 ? 0.55 : 0.9, ghost: protoCount > 30 ? "vellum" : "pastel" };
  }
  if (protoCount > 150) {
    return { stroke: "self", strokePx: 0.35, ghost: "vellum" };
  }
  if (protoCount > 55) {
    return { stroke: "soft-ink", strokePx: 0.42, ghost: "vellum" };
  }
  return {
    stroke: "white",
    strokePx: k >= 120 ? 0.38 : k >= 50 ? 0.55 : k >= 24 ? 0.78 : 1.0,
    ghost: "pastel",
  };
}

export function getPaletteOptions(geom) {
  if (!geom) return [];
  const entry = CURATED_VISUALS[geom.id];
  if (!entry || !entry.alt) return [];
  return [
    { key: "default", label_en: entry.defaultLabel_en || "Curated", label_zh: entry.defaultLabel_zh || "默认配色" },
    { key: "alt", label_en: entry.alt.label_en, label_zh: entry.alt.label_zh },
  ];
}

export function hexToRgb(hex) {
  const h = hex.replace("#", "");
  return [
    parseInt(h.slice(0, 2), 16),
    parseInt(h.slice(2, 4), 16),
    parseInt(h.slice(4, 6), 16),
  ];
}

export function rgbToHex([r, g, b]) {
  const clamp = (v) => Math.max(0, Math.min(255, Math.round(v)));
  return (
    "#" +
    [clamp(r), clamp(g), clamp(b)]
      .map((v) => v.toString(16).padStart(2, "0"))
      .join("")
  );
}

function srgbToLinear(c) {
  const v = c / 255;
  return v <= 0.04045 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4);
}

function linearToSrgb(v) {
  const c = v <= 0.0031308 ? 12.92 * v : 1.055 * Math.pow(Math.max(0, Math.min(1, v)), 1 / 2.4) - 0.055;
  return Math.max(0, Math.min(255, Math.round(c * 255)));
}

function linRgbToOklab(r, g, b) {
  const l = Math.cbrt(0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b);
  const m = Math.cbrt(0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b);
  const s = Math.cbrt(0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b);
  return [
    0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s,
    1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s,
    0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s,
  ];
}

function oklabToLinRgb(L, a, b) {
  const l_ = L + 0.3963377774 * a + 0.2158037573 * b;
  const m_ = L - 0.1055613458 * a - 0.0638541728 * b;
  const s_ = L - 0.0894841775 * a - 1.2914855480 * b;
  const l = l_ * l_ * l_;
  const m = m_ * m_ * m_;
  const s = s_ * s_ * s_;
  return [
    +4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s,
  ];
}

function inSrgbGamut(L, C, hRad) {
  const [r, g, b] = oklabToLinRgb(L, C * Math.cos(hRad), C * Math.sin(hRad));
  return r >= -1e-6 && r <= 1 + 1e-6 && g >= -1e-6 && g <= 1 + 1e-6 && b >= -1e-6 && b <= 1 + 1e-6;
}

const CMAX_CACHE = new Map();
function oklchCmax(L, hDeg) {
  const key = `${Math.round(L * 200)}:${Math.round(((hDeg % 360) + 360) % 360)}`;
  let v = CMAX_CACHE.get(key);
  if (v !== undefined) return v;
  const hRad = (hDeg * Math.PI) / 180;
  let lo = 0, hi = 0.38;
  for (let i = 0; i < 18; i++) {
    const mid = 0.5 * (lo + hi);
    if (inSrgbGamut(L, mid, hRad)) lo = mid;
    else hi = mid;
  }
  CMAX_CACHE.set(key, lo);
  return lo;
}

export function oklchToHex(L, C, hDeg) {
  const cClamped = Math.min(C, 0.92 * oklchCmax(L, hDeg));
  const hRad = (hDeg * Math.PI) / 180;
  const [r, g, b] = oklabToLinRgb(L, cClamped * Math.cos(hRad), cClamped * Math.sin(hRad));
  return rgbToHex([linearToSrgb(r), linearToSrgb(g), linearToSrgb(b)]);
}

const OKLAB_CACHE = new Map();
export function cachedOklab(hex) {
  let lab = OKLAB_CACHE.get(hex);
  if (!lab) {
    const [r, g, b] = hexToRgb(hex).map(srgbToLinear);
    lab = linRgbToOklab(r, g, b);
    OKLAB_CACHE.set(hex, lab);
  }
  return lab;
}

export function hexToLab(hex) {
  return cachedOklab(hex);
}

/**
 * Blend a hex color cleanly toward warm ivory / white (w = 0 -> original, w = 1 -> target).
 */
export function mixWithWhite(hex, w, target = [253, 252, 248]) {
  const [r, g, b] = hexToRgb(hex);
  const inv = 1 - w;
  return rgbToHex([r * inv + target[0] * w, g * inv + target[1] * w, b * inv + target[2] * w]);
}

/**
 * Smooth perceptual color interpolation between two hex colors.
 * Uses OKLCH polar arc for neighboring hues (|dh| <= 100 deg) so luminance & chroma stay vivid,
 * and falls back smoothly to direct OKLab for near-opposite hues (|dh| >= 135 deg) so
 * complementary moves (e.g. teal -> vermilion) never swing through an unrelated chartreuse hue.
 */
export function mixOklabHex(hexA, hexB, u) {
  if (u <= 1e-3) return hexA;
  if (u >= 1 - 1e-3) return hexB;
  const a = cachedOklab(hexA);
  const b = cachedOklab(hexB);
  const L = a[0] + (b[0] - a[0]) * u;
  const Ca = Math.hypot(a[1], a[2]);
  const Cb = Math.hypot(b[1], b[2]);
  if (Ca < 0.015 || Cb < 0.015) {
    const ca = a[1] + (b[1] - a[1]) * u;
    const cb = a[2] + (b[2] - a[2]) * u;
    const [lr, lg, lb] = oklabToLinRgb(L, ca, cb);
    return rgbToHex([linearToSrgb(lr), linearToSrgb(lg), linearToSrgb(lb)]);
  }
  const ha = (Math.atan2(a[2], a[1]) * 180) / Math.PI;
  const hb = (Math.atan2(b[2], b[1]) * 180) / Math.PI;
  let dh = hb - ha;
  if (dh > 180) dh -= 360;
  if (dh < -180) dh += 360;
  const absDh = Math.abs(dh);
  if (absDh >= 120) {
    // Crisp crossfade centered at u = 0.5 avoids both hue detours and prolonged muddy mid-tones
    const t = Math.max(0, Math.min(1, (u - 0.25) / 0.5));
    const s = t * t * (3 - 2 * t);
    const Lc = a[0] + (b[0] - a[0]) * s;
    const ca = a[1] + (b[1] - a[1]) * s;
    const cb = a[2] + (b[2] - a[2]) * s;
    const [lr, lg, lb] = oklabToLinRgb(Lc, ca, cb);
    return rgbToHex([linearToSrgb(lr), linearToSrgb(lg), linearToSrgb(lb)]);
  }
  const h = ha + dh * u;
  const C = Ca + (Cb - Ca) * u;
  return oklchToHex(L, C, h);
}

export function deltaE(hex1, hex2) {
  const a = cachedOklab(hex1);
  const b = cachedOklab(hex2);
  const dL = a[0] - b[0];
  const da = a[1] - b[1];
  const db = a[2] - b[2];
  return 100 * Math.sqrt(1.35 * dL * dL + da * da + db * db);
}

const SAMPLE_CACHE = new Map();

export function sampleFamily(familyName, count, opts = {}) {
  const { reverse = false, zigzag = true } = opts;
  if (count <= 0) return [];
  const cKey = `${familyName}|${count}|${reverse ? 1 : 0}|${zigzag ? 1 : 0}`;
  const hit = SAMPLE_CACHE.get(cKey);
  if (hit) return [...hit];

  const spec = FAMILY_SPECS[familyName] || FAMILY_SPECS.warm;
  const out = [];
  if (count === 1) {
    const L = 0.5 * (spec.lMin + spec.lMax);
    out.push(oklchToHex(L, spec.c, spec.h));
  } else {
    for (let i = 0; i < count; i++) {
      const u = i / (count - 1);
      let L = spec.lMin + (spec.lMax - spec.lMin) * u;
      const h = spec.h + spec.drift * (u - 0.5);
      const midBoost = 1 - 0.18 * Math.pow(2 * u - 1, 2);
      if (zigzag && count >= 7) {
        const amp = count >= 12 ? 0.052 : 0.042;
        L += i % 2 === 0 ? -amp : amp;
        L = Math.max(0.32, Math.min(0.88, L));
      }
      out.push(oklchToHex(L, spec.c * midBoost, h));
    }
  }
  const result = reverse ? out.reverse() : out;
  SAMPLE_CACHE.set(cKey, result);
  return [...result];
}

export function familyRingPool(familyName, poolSize = 4) {
  const s = sampleFamily(familyName, poolSize, { zigzag: false });
  if (poolSize === 5) return [s[0], s[3], s[1], s[4], s[2]];
  return [s[0], s[2], s[1], s[3]];
}

export function buildPartAdjacency(renderedParts) {
  const k = renderedParts.length;
  const adj = Array.from({ length: k }, () => new Set());
  if (k <= 1) return adj;

  let totalEdges = 0;
  for (let i = 0; i < k; i++) {
    for (const poly of renderedParts[i]) totalEdges += poly.length;
  }

  if (totalEdges <= 2400) {
    const eps = 2.2e-3;
    const minOverlap = 5e-3;
    const segsByPart = [];
    const partBBox = [];

    for (let i = 0; i < k; i++) {
      const segs = [];
      let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
      for (const poly of renderedParts[i]) {
        const m = poly.length;
        for (let e = 0; e < m; e++) {
          const p = poly[e];
          const q = poly[(e + 1) % m];
          const dx = q[0] - p[0];
          const dy = q[1] - p[1];
          const len = Math.hypot(dx, dy);
          if (len < 1e-6) continue;
          const x0 = Math.min(p[0], q[0]);
          const x1 = Math.max(p[0], q[0]);
          const y0 = Math.min(p[1], q[1]);
          const y1 = Math.max(p[1], q[1]);
          if (x0 < minX) minX = x0;
          if (x1 > maxX) maxX = x1;
          if (y0 < minY) minY = y0;
          if (y1 > maxY) maxY = y1;
          segs.push([p[0], p[1], q[0], q[1], dx / len, dy / len, len, x0, x1, y0, y1]);
        }
      }
      segsByPart.push(segs);
      partBBox.push([minX, maxX, minY, maxY]);
    }

    for (let i = 0; i < k; i++) {
      const bi = partBBox[i];
      const si = segsByPart[i];
      for (let j = i + 1; j < k; j++) {
        const bj = partBBox[j];
        if (bi[1] + eps < bj[0] || bj[1] + eps < bi[0] || bi[3] + eps < bj[2] || bj[3] + eps < bi[2]) {
          continue;
        }
        const sj = segsByPart[j];
        let touches = false;
        for (let a = 0; a < si.length && !touches; a++) {
          const sa = si[a];
          for (let b = 0; b < sj.length; b++) {
            const sb = sj[b];
            if (sa[8] + eps < sb[7] || sb[8] + eps < sa[7] || sa[10] + eps < sb[9] || sb[10] + eps < sa[9]) {
              continue;
            }
            const cross = Math.abs(sa[4] * sb[5] - sa[5] * sb[4]);
            if (cross > 0.025) continue;
            const perp = Math.abs((sb[0] - sa[0]) * sa[5] - (sb[1] - sa[1]) * sa[4]);
            if (perp > eps) continue;
            const t0 = (sb[0] - sa[0]) * sa[4] + (sb[1] - sa[1]) * sa[5];
            const t1 = (sb[2] - sa[0]) * sa[4] + (sb[3] - sa[1]) * sa[5];
            const lo = Math.max(0, Math.min(t0, t1));
            const hi = Math.min(sa[6], Math.max(t0, t1));
            if (hi - lo > minOverlap) {
              touches = true;
              break;
            }
          }
        }
        if (touches) {
          adj[i].add(j);
          adj[j].add(i);
        }
      }
    }
    return adj;
  }

  const vMap = new Map();
  for (let i = 0; i < k; i++) {
    for (const poly of renderedParts[i]) {
      for (const [x, y] of poly) {
        const key = `${Math.round(x * 400)},${Math.round(y * 400)}`;
        let set = vMap.get(key);
        if (!set) {
          set = new Set();
          vMap.set(key, set);
        }
        set.add(i);
      }
    }
  }
  const pairHits = new Map();
  for (const set of vMap.values()) {
    if (set.size < 2 || set.size > 12) continue;
    const arr = [...set];
    for (let a = 0; a < arr.length; a++) {
      for (let b = a + 1; b < arr.length; b++) {
        const u = Math.min(arr[a], arr[b]);
        const v = Math.max(arr[a], arr[b]);
        const pk = u * k + v;
        const cnt = (pairHits.get(pk) || 0) + 1;
        pairHits.set(pk, cnt);
        if (cnt === 2) {
          adj[u].add(v);
          adj[v].add(u);
        }
      }
    }
  }
  return adj;
}

export function dsaturGraphColor(nNodes, adj, numColors, preferIdx = null, distMatrix = null) {
  const color = new Int32Array(nNodes).fill(-1);
  const sat = Array.from({ length: nNodes }, () => new Set());
  const deg = Array.from({ length: nNodes }, (_, i) => adj[i].size);

  for (let step = 0; step < nNodes; step++) {
    let best = -1;
    let bestSat = -1;
    let bestDeg = -1;
    for (let i = 0; i < nNodes; i++) {
      if (color[i] !== -1) continue;
      const s = sat[i].size;
      if (s > bestSat || (s === bestSat && deg[i] > bestDeg)) {
        best = i;
        bestSat = s;
        bestDeg = deg[i];
      }
    }
    if (best === -1) break;

    const used = new Set();
    for (const nb of adj[best]) {
      if (color[nb] !== -1) used.add(color[nb]);
    }
    const pref = preferIdx ? ((preferIdx(best) % numColors) + numColors) % numColors : 0;

    let chosen = -1;
    if (distMatrix) {
      let bestScore = -1;
      for (let off = 0; off < numColors; off++) {
        const c = (pref + off) % numColors;
        if (used.has(c)) continue;
        let minD = 999;
        for (const nb of adj[best]) {
          if (color[nb] !== -1) minD = Math.min(minD, distMatrix[c][color[nb]]);
        }
        const score = minD + (off === 0 ? 1.8 : 0);
        if (score > bestScore) {
          bestScore = score;
          chosen = c;
        }
      }
    } else {
      for (let off = 0; off < numColors; off++) {
        const c = (pref + off) % numColors;
        if (!used.has(c)) {
          chosen = c;
          break;
        }
      }
    }

    if (chosen === -1) {
      let bestC = pref;
      let bestCost = Infinity;
      for (let c = 0; c < numColors; c++) {
        let conflicts = 0;
        for (const nb of adj[best]) {
          if (color[nb] === c) conflicts++;
        }
        if (conflicts < bestCost) {
          bestCost = conflicts;
          bestC = c;
        }
      }
      chosen = bestC;
    }

    color[best] = chosen;
    for (const nb of adj[best]) {
      if (color[nb] === -1) sat[nb].add(chosen);
    }
  }
  return Array.from(color);
}

function sampleSubRamp(hexA, hexB, count) {
  if (count <= 1) return [hexA];
  const a = cachedOklab(hexA);
  const b = cachedOklab(hexB);
  const out = [];
  for (let i = 0; i < count; i++) {
    const u = i / (count - 1);
    const L = a[0] + (b[0] - a[0]) * u;
    const ca = a[1] + (b[1] - a[1]) * u;
    const cb = a[2] + (b[2] - a[2]) * u;
    const C = Math.hypot(ca, cb);
    const h = (Math.atan2(cb, ca) * 180) / Math.PI;
    out.push(oklchToHex(L, C, h));
  }
  return out;
}

function colorGroupWithFamily(indices, familyName, info, adj, outColors) {
  const m = indices.length;
  if (m === 0) return;

  const sorted = [...indices].sort((a, b) => info[a].theta - info[b].theta);

  const tryTwoToneSubsplit = (halfA, halfB) => {
    const s6 = sampleFamily(familyName, 6, { zigzag: false });
    const rampA = sampleSubRamp(s6[0], s6[2], halfA.length);
    const rampB = sampleSubRamp(s6[3], s6[5], halfB.length);
    const ordA = [...halfA].sort((a, b) => info[a].theta - info[b].theta);
    const ordB = [...halfB].sort((a, b) => info[a].theta - info[b].theta);
    ordA.forEach((gIdx, idx) => { outColors[gIdx] = rampA[idx]; });
    ordB.forEach((gIdx, idx) => { outColors[gIdx] = rampB[idx]; });
  };

  if (m >= 8) {
    const direct = sorted.filter((i) => !info[i].reflect);
    const mirror = sorted.filter((i) => info[i].reflect);
    if (direct.length >= 3 && mirror.length >= 3) {
      const ratio = Math.max(direct.length, mirror.length) / Math.min(direct.length, mirror.length);
      if (ratio <= 1.6) {
        tryTwoToneSubsplit(direct, mirror);
        return;
      }
    }
    const byR = [...indices].sort((a, b) => info[a].r - info[b].r);
    let maxGap = 0, splitPos = -1;
    for (let i = 0; i < m - 1; i++) {
      const g = info[byR[i + 1]].r - info[byR[i]].r;
      if (g > maxGap) { maxGap = g; splitPos = i + 1; }
    }
    if (splitPos >= 3 && m - splitPos >= 3 && maxGap >= 0.035) {
      const ratio = Math.max(splitPos, m - splitPos) / Math.min(splitPos, m - splitPos);
      if (ratio <= 1.5) {
        tryTwoToneSubsplit(byR.slice(splitPos), byR.slice(0, splitPos));
        return;
      }
    }
  }

  if (m <= 12) {
    const ramp = sampleFamily(familyName, m, { zigzag: m >= 9 });
    for (let idx = 0; idx < m; idx++) {
      outColors[sorted[idx]] = ramp[idx];
    }
    return;
  }

  const pool = familyRingPool(familyName, 5);
  const P = pool.length;
  const distM = Array.from({ length: P }, (_, a) =>
    Array.from({ length: P }, (_, b) => deltaE(pool[a], pool[b]))
  );
  const localMap = new Map(sorted.map((gIdx, li) => [gIdx, li]));
  const subAdj = sorted.map((gIdx, li) => {
    const s = new Set();
    for (const nb of adj[gIdx]) {
      if (localMap.has(nb)) s.add(localMap.get(nb));
    }
    s.add((li + 1) % m);
    s.add((li - 1 + m) % m);
    return s;
  });
  const chosen = dsaturGraphColor(m, subAdj, P, (li) => li % P, distM);
  for (let li = 0; li < m; li++) {
    outColors[sorted[li]] = pool[chosen[li]];
  }
}

function polyCentroid(poly) {
  let a = 0, px = 0, py = 0;
  const m = poly.length;
  for (let e = 0; e < m; e++) {
    const p = poly[e];
    const q = poly[(e + 1) % m];
    const cr = p[0] * q[1] - q[0] * p[1];
    a += cr;
    px += (p[0] + q[0]) * cr;
    py += (p[1] + q[1]) * cr;
  }
  const absA = Math.abs(0.5 * a);
  if (absA <= 1e-12) return [poly[0][0], poly[0][1], 0];
  return [px / (3 * a), py / (3 * a), absA];
}

function partMetrics(geom, renderedParts) {
  const k = renderedParts.length;
  const info = [];
  for (let i = 0; i < k; i++) {
    let areaSum = 0;
    let cx = 0;
    let cy = 0;
    let p0x = 0, p0y = 0;
    for (let pi = 0; pi < renderedParts[i].length; pi++) {
      const [px, py, absA] = polyCentroid(renderedParts[i][pi]);
      if (pi === 0) { p0x = px; p0y = py; }
      if (absA > 1e-12) {
        cx += px * absA;
        cy += py * absA;
        areaSum += absA;
      }
    }
    if (areaSum > 1e-12) {
      cx /= areaSum;
      cy /= areaSum;
    }
    const r = Math.hypot(cx, cy);
    const mot = geom.motions[i] || {};
    const deg = ((mot.deg || 0) % 360 + 360) % 360;
    let theta;
    if (r >= 0.06) theta = Math.atan2(cy, cx);
    else if (Math.hypot(p0x, p0y) >= 0.05) theta = Math.atan2(p0y, p0x);
    else theta = (deg * Math.PI) / 180;
    info.push({ i, cx, cy, p0x, p0y, r, theta, reflect: Boolean(mot.reflect), deg });
  }
  return info;
}

function detectParallelBundles(info) {
  const k = info.length;
  if (k < 6) return null;
  const map = new Map();
  for (const x of info) {
    const degKey = Math.round(x.deg * 2) % 720;
    const key = `${x.reflect ? 1 : 0}:${degKey}`;
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(x);
  }
  const bundles = [...map.values()];
  if (bundles.length < 2 || bundles.length > 12) return null;
  const sizes = bundles.map((b) => b.length);
  const minS = Math.min(...sizes);
  const maxS = Math.max(...sizes);
  if (minS < 2 || maxS > 24 || maxS > minS * 2) return null;
  bundles.sort((a, b) => (a[0].reflect !== b[0].reflect ? (a[0].reflect ? 1 : -1) : a[0].deg - b[0].deg));
  return bundles;
}

function detectRadialRings(info) {
  const k = info.length;
  if (k < 8) return [info.map((x) => x.i)];
  const byR = [...info].sort((a, b) => a.r - b.r);
  const rSpan = byR[k - 1].r - byR[0].r;
  if (rSpan < 0.16) return [byR.map((x) => x.i)];

  const minGap = Math.max(0.11, rSpan * 0.25);
  const gaps = [];
  for (let i = 0; i < k - 1; i++) {
    const g = byR[i + 1].r - byR[i].r;
    if (g >= minGap) gaps.push({ pos: i + 1, gap: g });
  }
  if (gaps.length === 0) return [byR.map((x) => x.i)];

  gaps.sort((a, b) => b.gap - a.gap);
  const cuts = [];
  for (const g of gaps) {
    const trial = [...cuts, g.pos].sort((a, b) => a - b);
    let ok = true;
    let prev = 0;
    for (const c of [...trial, k]) {
      if (c - prev < 3) { ok = false; break; }
      prev = c;
    }
    if (ok) {
      cuts.push(g.pos);
      if (cuts.length >= 3) break;
    }
  }
  if (cuts.length === 0) return [byR.map((x) => x.i)];
  cuts.sort((a, b) => a - b);

  const rings = [];
  let start = 0;
  for (const c of [...cuts, k]) {
    rings.push(byR.slice(start, c).map((x) => x.i));
    start = c;
  }
  return rings;
}

function sortBundleAlongAxis(bundle) {
  if (bundle.length <= 2) return bundle;
  const pts = bundle.map((x) => [x.p0x, x.p0y]);
  let mx = 0, my = 0;
  for (const [x, y] of pts) { mx += x; my += y; }
  mx /= pts.length; my /= pts.length;
  let sxx = 0, syy = 0, sxy = 0;
  for (const [x, y] of pts) {
    const dx = x - mx, dy = y - my;
    sxx += dx * dx; syy += dy * dy; sxy += dx * dy;
  }
  const ang = 0.5 * Math.atan2(2 * sxy, sxx - syy);
  const ux = Math.cos(ang), uy = Math.sin(ang);
  return [...bundle].sort((a, b) => (a.p0x * ux + a.p0y * uy) - (b.p0x * ux + b.p0y * uy));
}

/**
 * Resolve curated palette (with optional variantKey: "default" | "alt") or
 * fall back to automatic OKLCH structure-aware palette.
 */
export function computeSmartColors(geom, renderedParts, variantKey = "default") {
  const k = renderedParts.length;
  if (k === 0) return [];

  const curated = CURATED_VISUALS[geom.id];
  if (curated) {
    if (variantKey === "alt" && curated.alt && curated.alt.colors.length === k) {
      return curated.alt.colors;
    }
    if (curated.colors && curated.colors.length === k) {
      return curated.colors;
    }
  }
  const structured = buildStructuredGalleryPalette(geom.id, k);
  if (structured && structured.colors.length === k) {
    return structured.colors;
  }

  if (Array.isArray(geom.colors) && geom.colors.length === k) {
    return geom.colors;
  }

  const info = partMetrics(geom, renderedParts);

  if (k <= 7) {
    const out = new Array(k);
    const direct = info.filter((x) => !x.reflect).sort((a, b) => a.theta - b.theta);
    const mirror = info.filter((x) => x.reflect).sort((a, b) => a.theta - b.theta);

    if (k === 4 && direct.length === 2 && mirror.length === 2) {
      out[direct[0].i] = "#1B9488";
      out[direct[1].i] = "#E0A22E";
      out[mirror[0].i] = "#D34754";
      out[mirror[1].i] = "#6E5CC0";
      return out;
    }
    if (direct.length > 0 && mirror.length > 0) {
      const coolSet = ["#1B9488", "#266294", "#6E5CC0", "#4D8C54", "#2C8AA0"];
      const warmSet = ["#D34754", "#E0A22E", "#C45982", "#D87338", "#9E3740"];
      direct.forEach((x, idx) => { out[x.i] = coolSet[idx % coolSet.length]; });
      mirror.forEach((x, idx) => { out[x.i] = warmSet[idx % warmSet.length]; });
      return out;
    }
    const ordered = [...info].sort((a, b) => a.theta - b.theta);
    ordered.forEach((x, idx) => { out[x.i] = CURATED_SMALL[idx % CURATED_SMALL.length]; });
    return out;
  }

  const out = new Array(k);

  const bundles = detectParallelBundles(info);
  if (bundles) {
    const B = bundles.length;
    const cycleFams = B === 2 ? ["warm", "cool"] : B === 3 ? ["warm", "cool", "sage"] : FAMILY_ORDER;
    for (let bi = 0; bi < B; bi++) {
      let fIdx = bi % cycleFams.length;
      if (B > 2 && bi === B - 1 && fIdx === 0) fIdx = Math.min(2, cycleFams.length - 1);
      const fam = cycleFams[fIdx];
      const ordered = sortBundleAlongAxis(bundles[bi]);
      const ramp = sampleFamily(fam, ordered.length, { reverse: bi % 2 === 1 });
      ordered.forEach((x, idx) => { out[x.i] = ramp[idx]; });
    }
    return out;
  }

  const adj = buildPartAdjacency(renderedParts);

  const rings = detectRadialRings(info);
  if (rings.length >= 2) {
    rings.forEach((ringIndices, rIdx) => {
      const fam = FAMILY_ORDER[rIdx % FAMILY_ORDER.length];
      colorGroupWithFamily(ringIndices, fam, info, adj, out);
    });
    return out;
  }

  const direct = info.filter((x) => !x.reflect).map((x) => x.i);
  const mirror = info.filter((x) => x.reflect).map((x) => x.i);
  if (direct.length >= 2 && mirror.length >= 2) {
    const ratio = Math.max(direct.length, mirror.length) / Math.min(direct.length, mirror.length);
    if (ratio <= 2.5) {
      colorGroupWithFamily(direct, "warm", info, adj, out);
      colorGroupWithFamily(mirror, "cool", info, adj, out);
      return out;
    }
  }

  const sorted = [...info].sort((a, b) => a.theta - b.theta).map((x) => x.i);
  const numSectors = k >= 15 ? 3 : 2;
  const chunk = Math.ceil(k / numSectors);
  for (let s = 0; s < numSectors; s++) {
    const slice = sorted.slice(s * chunk, (s + 1) * chunk);
    if (slice.length > 0) {
      colorGroupWithFamily(slice, FAMILY_ORDER[s % FAMILY_ORDER.length], info, adj, out);
    }
  }
  return out;
}
