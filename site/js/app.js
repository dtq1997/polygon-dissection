import { AtlasEngine, gcd, isVerifiedTier } from "./coverage.js";
import { DissectionViewer, formatRelIsometry } from "./viewer.js";
import { getPaletteOptions } from "./palette.js";
import { PARAMETRIC_CATALOG, genTripleEven, genHexTs2, genKuyanovHex2m } from "./parametric.js";
import { I18N, pick, escapeHtml, renderMath, renderLatexInline } from "./i18n.js";

const TIMELINE_EVENTS = [
  {
    date: "1990",
    title_en: "Laczkovich · Circle Squaring & Equidecomposability",
    title_zh: "Laczkovich · 化圆为方与等分解匹配框架",
    desc_en: "Introduces discrepancy and graph-matching methods in Crelle 404, later adapted to non-constructive four-part polygon dissections.",
    desc_zh: "在 Crelle 404 提出等分解偏差与图匹配技术, 为后来正多边形四等分的非构造性匹配证明奠定基础.",
  },
  {
    date: "1994",
    title_en: "Maltby · Rigidity of Square Trisection into Closed Discs",
    title_zh: "Maltby · 正方形闭圆盘三等分的矩形刚性",
    desc_en: "Proves in JCTA that any dissection of a rectangle or square into 3 congruent closed topological discs consists of rectangles.",
    desc_zh: "在 JCTA 证明矩形或正方形分成 3 个同胚于闭圆盘的全等部分时, 每块必为矩形.",
  },
  {
    date: "2001",
    title_en: "Yoshida · Elliptic Curves & Congruent-Number Variants",
    title_zh: "Yoshida · 关联椭圆曲线的同余数变体",
    desc_en: "Studies elliptic curves governing equilateral-triangle tilings across residue classes $1, 2, 3, 7, 14 \\pmod{24}$.",
    desc_zh: "研究模 24 余 $1, 2, 3, 7, 14$ 五个剩余类对应的椭圆曲线同余数变体.",
  },
  {
    date: "2016–2017",
    title_en: "Patrakeev · Equilateral Triangle in 5 Parts; Square 5-Convex Rigidity",
    title_zh: "Patrakeev 正三角形五等分与正方形 5 凸块刚性",
    desc_en: "Mikhail Patrakeev publishes the 5-part equilateral-triangle dissection in Kvantik in 2016 and AMM in 2017; Yuan, C. T. Zamfirescu, and T. I. Zamfirescu prove square 5-convex-tile rigidity in 2016.",
    desc_zh: "Mikhail Patrakeev 于 2016 年在 Kvantik 与 2017 年在 AMM 发表正三角形五等分不连通构造. 2016 年 Yuan 等人证明正方形分成 5 个全等凸多边形时必为矩形.",
  },
  {
    date: "2018–2020",
    title_en: "Beeson, Laczkovich, Garkavy & Guzenko · Triangle Theory and 10, 15, 30 Parts",
    title_zh: "Beeson, Laczkovich, Garkavy 与 Guzenko · 正三角形理论与 10, 15, 30 等分",
    desc_en: "Beeson rules out prime $p > 3$ triangle tilings; Laczkovich characterizes $kt^2$ triangle tilings via elliptic curves and excludes primes $p \\equiv 7 \\pmod{24}$; Kvantik 2020 No. 8 publishes Garkavy's 10-part and Guzenko's 15-part and 30-part dissections.",
    desc_zh: "2018 年 Beeson 排除素数 $p > 3$ 个全等三角形剖分. 2020 年 Laczkovich 以椭圆曲线刻画 $kt^2$ 剖分并排除模 24 余 7 的素数. 同年 Kvantik 第 8 期发表 Garkavy 的 10 等分与 Guzenko 的 15, 30 等分.",
  },
  {
    date: "2021-11",
    title_en: "Peter Mueller · A trapezoid containing the hexagon center",
    title_zh: "Peter Mueller · 正六边形中心在一个梯形内部",
    desc_en: "Answering Fedor Nilov’s question for the hexagon, Peter Mueller used the tile proposed by Matt F. to construct a 108-part dissection on MathOverflow.",
    desc_zh: "Peter Mueller 在 MathOverflow 用 Matt F. 提议的梯形构造了正六边形 108 等分, 回答了 Fedor Nilov 问题的正六边形情形.",
  },
  {
    date: "2022–2024",
    title_en: "Maldonado–Roldán-Pensado, Basit–Lángi & Kuyanov's SAT Discoveries",
    title_zh: "Maldonado–Roldán-Pensado, Basit–Lángi 与 Kuyanov 的 SAT 发现",
    desc_en: "Maldonado and Roldán-Pensado extend square convex rigidity to 7 and 9 parts; Basit and Lángi prove closed-disc trisection rigidity for regular $n$-gons; Fedor Kuyanov finds hexagon 5-part and 7-part dissections via SAT.",
    desc_zh: "2022 年 Maldonado 与 Roldán-Pensado 将正方形凸多边形刚性推进至 7 份与 9 份. 2024 年 Basit 与 Lángi 证明一般正 $n$ 边形闭圆盘三等分刚性. 同年 Fedor Kuyanov 用 SAT 求解器发现正六边形 5 等分与 7 等分.",
  },
  {
    date: "2025-05",
    title_en: "Kuyanov in Kvantik · Regular Hexagon 5, 7, and $2m$ Parts",
    title_zh: "Kuyanov 发表于 Kvantik · 正六边形 5, 7 与任意 $2m$ 等分",
    desc_en: "Fedor Kuyanov publishes the 5-part and 7-part hexagon dissections in Kvantik 2025 No. 5 alongside an explicit $2m$-part construction.",
    desc_zh: "Fedor Kuyanov 在 2025 年第 5 期 Kvantik 发表正六边形 5 等分与 7 等分, 同时给出任意 $2m$ 等分显式构造.",
  },
  {
    date: "2025-10",
    title_en: "Clarke & Weber · Hexagonal Annulus Tilings by the $(1, 2)$-Hook",
    title_zh: "Andrew Clarke 与 Matthias Weber · 钩形拼块的正六边形环带铺砌",
    desc_en: "Matthias Weber's Games, Graphs, and Groups records Andrew Clarke's width-3 annular shell construction showing the 6-triangle hook tiles every regular hexagon except side lengths $1$ and $4$.",
    desc_zh: "Matthias Weber 在讲义 Games, Graphs, and Groups 中阐述了 Andrew Clarke 的宽 3 环带铺砌. 该构造表明 6 格钩形拼块可铺满除边长 1 与 4 外的一切正六边形.",
  },
  {
    date: "2026-04",
    title_en: "Yan X. Zhang · $2\\pi/3$-Angle Congruent-Triangle Tilings",
    title_zh: "Yan X. Zhang · 含 $2\\pi/3$ 角的全等三角形剖分族",
    desc_en: "Constructs explicit infinite families of $pqt^2$ congruent-triangle tilings whenever $c^2 = p^2 \\pm pq + q^2$ in arXiv:2512.22696.",
    desc_zh: "在 arXiv:2512.22696 中针对满足 $c^2 = p^2 \\pm pq + q^2$ 的情形构造了正三角形的 $pqt^2$ 全等三角形剖分族.",
  },
  {
    date: "2026-09",
    title_en: "Alper Ferudun · Congruent polyiamonds on a triangular grid",
    title_zh: "Alper Ferudun · 三角格上的全等多连三角拼块",
    desc_en: "OEIS A397706 records examples and a parity obstruction for $k$ congruent polyiamonds in an equilateral triangle of side $k$. The grid restriction is essential.",
    desc_zh: "OEIS A397706 给出边长为 $k$ 的正三角形分成 $k$ 份的图例和奇偶性限制. 该限制只适用于指定尺度的三角格.",
  },
  {
    date: "2026-11",
    title_en: "Chris Cain · Equilateral Triangle $7t^2$ and $14t^2$ Trapezoid Tilings",
    title_zh: "Chris Cain · 正三角形 $7t^2$ 与 $14t^2$ 梯形铺砌",
    desc_en: "Building on Mike Reid, Tom Sirgedas, and Carl and Johann Schwenke, Chris Cain tiles every equilateral triangle of side $7t \\geqslant 252$ with straight heptiamonds, yielding $7t^2$ and $14t^2$ dissections for all $t \\geqslant 36$.",
    desc_zh: "延续 Mike Reid, Tom Sirgedas 与 Schwenke 兄弟的路线, Chris Cain 用直线七连三角铺满一切边长 $7t \\geqslant 252$ 的正三角形, 得到全部 $t \\geqslant 36$ 的 $7t^2$ 与 $14t^2$ 等分.",
  },
  {
    date: "2026-12",
    title_en: "Open Collaborative Wave across Facebook, GitHub, Chaoli & Lean 4",
    title_zh: "2026 年 12 月开源协作进展",
    desc_en: "Kuyanov shared glide reflections and strip constructions. Analysis contributed the odd $(2b, 3b)$ triangle-and-hexagon family and single equilateral-polygon $(n, 3n)$ constructions for $(5, 15)$, $(7, 21)$, $(8, 24)$, and $(9, 27)$. 4454aa and kermanx contributed board families and path-connected Lean-verified constructions. Libra published 33 existence drafts, the $ts^2$ hexagon slicing writeup, and exact coordinates for two 14-part dissections and twelve sector examples. For five parts, Libra published a Lean 4 impossibility proof for the heptagon and computer-assisted proof drafts for the 11-, 13- and 17-gons. Libra lists the 19-, 23- and 29-gons as open pending review of preliminary arguments. Lean proofs now cover 24 parts for the nonagon and 14 parts for the decagon and dodecagon. The open Lean 4 repository formalized trisection, universal four-part dissection, and six general positive conditions.",
    desc_zh: "Kuyanov 在 Facebook 分享了滑移反射与条带拼法. Analysis 在超理论坛给出奇数 $(2b, 3b)$ 两块构造族, 并给出 $(5, 15)$, $(7, 21)$, $(8, 24)$ 与 $(9, 27)$ 的单块等边多边形 $(n, 3n)$ 构造. 4454aa 与 kermanx 贡献了扇区棋盘族和经 Lean 复验的道路连通构造. Libra 公开了 33 项存在性证明稿与正六边形 $ts^2$ 切分证明, 并给出两组十四等分和 12 组扇区构造的精确坐标. 关于五等分, Libra 公开了正七边形不可分的 Lean 4 证明及正十一, 十三和十七边形不可分的计算机辅助证明稿. 正十九, 二十三和二十九边形的反证初稿待核, Libra 仍列为未解. 正九边形的 24 等分和正十, 十二边形的十四等分已有 Lean 证明. 开源 Lean 4 仓库完成了三等分, 普遍四等分及六条一般充分条件的形式化证明.",
  },
];

// Exact same-motion pairs eligible for frame-locked side-by-side synchronized comparison
const SYNC_COMPARE_PAIRS = [
  ["gallery-10-15-two", "libra-sector-10-15"],
  ["gallery-14-21-two", "libra-sector-14-21"],
  ["pentagon-4-dtq", "pentagon-4-latticedefect"],
  ["dodecagon-16-kermanx-compact", "dodecagon-16-kermanx-connected"],
  ["pentagon-15-kuyanov", "pentagon-15-analysis-eq7"],
  ["gallery-9-27-rhombi", "nonagon-27-analysis-eq13"],
];

function getSyncPartnerId(cid) {
  for (const [a, b] of SYNC_COMPARE_PAIRS) {
    if (cid === a) return b;
    if (cid === b) return a;
  }
  return null;
}

const HERO_SHOWCASE = [
  // Curated animation highlights
  {
    id: "dodecagon-9-dtq",
    group: "highlights",
    tag: "$(12, 9)$",
    short_en: "9-part classic",
    short_zh: "九等分经典",
    title_en: "Regular Dodecagon in $9$ Parts · Three-orbit rotation, flip, and off-center turn",
    title_zh: "正十二边形九等分 · 三重旋转, 同时翻面与偏心旋心",
    href: "#/constructions?id=dodecagon-9-dtq",
    load: () => loadGeometry("data/geometry/dodecagon-9-dtq.json"),
  },
  {
    id: "pentagon-30-dtq",
    group: "highlights",
    tag: "$(5, 30)$",
    short_en: "5-petal flower",
    short_zh: "五瓣花 · 45 块",
    title_en: "Regular Pentagon in $30$ Parts · Five-petal flower, $45$ interior components per part",
    title_zh: "正五边形三十等分 · 五瓣花结构, 每份 45 个内部分支",
    href: "#/constructions?id=pentagon-30-dtq",
    load: () => loadGeometry("data/geometry/pentagon-30-dtq.json"),
  },
  {
    id: "gallery-12-18-pair",
    group: "highlights",
    tag: "$(12, 18)$",
    short_en: "Folding fan",
    short_zh: "旋转折扇",
    title_en: "Regular Dodecagon in $18$ Parts · Fedor Kuyanov · Opposite bent strips",
    title_zh: "正十二边形十八等分 · Fedor Kuyanov · 相对折带旋转折扇展开",
    href: "#/constructions?id=gallery-12-18-pair",
    load: () => loadGeometry("data/geometry/gallery-12-18-pair.json"),
  },
  {
    id: "pentagon-15-kuyanov",
    group: "highlights",
    tag: "$(5, 15)$",
    short_en: "Kuyanov · glide",
    short_zh: "Kuyanov · 滑移",
    title_en: "Regular Pentagon in $15$ Parts · Fedor Kuyanov · Double glide reflection",
    title_zh: "正五边形十五等分 · Fedor Kuyanov · 两次滑移反射合成纯平移",
    href: "#/constructions?id=pentagon-15-kuyanov",
    load: () => loadGeometry("data/geometry/pentagon-15-kuyanov.json"),
  },
  {
    id: "dodecagon-16-kermanx-compact",
    group: "highlights",
    tag: "$(12, 16)$",
    short_en: "kermanx · 2×",
    short_zh: "kermanx · 双方案",
    title_en: "Regular Dodecagon in $16$ Parts · kermanx · Same $16$ motions yield compact & connected forms",
    title_zh: "正十二边形十六等分 · kermanx · 同一套 16 个运动生成紧凑与连通两版",
    href: "#/constructions?id=dodecagon-16-kermanx-compact",
    compareHref: "#/constructions?id=dodecagon-16-kermanx-compact&compare=1",
    load: () => loadGeometry("data/geometry/dodecagon-16-kermanx-compact.json"),
  },
  // Pre-2026 historical landmarks
  {
    id: "triangle-5-patrakeev",
    group: "pre2026",
    tag: "$(3, 5)$",
    short_en: "Patrakeev '16",
    short_zh: "Patrakeev '16",
    title_en: "Equilateral Triangle in $5$ Parts · Mikhail A. Patrakeev, Kvantik 2016 / AMM 2017",
    title_zh: "正三角形五等分 · Mikhail A. Patrakeev, Kvantik 2016 / AMM 2017",
    href: "#/constructions?id=triangle-5-patrakeev",
    load: () => loadGeometry("data/geometry/triangle-5-patrakeev.json"),
  },
  {
    id: "triangle-10-garkavy",
    group: "pre2026",
    tag: "$(3, 10)$",
    short_en: "Garkavy '20",
    short_zh: "Garkavy '20",
    title_en: "Equilateral Triangle in $10$ Parts · Andrey Garkavy, Kvantik 2020",
    title_zh: "正三角形十等分 · Andrey Garkavy, Kvantik 2020",
    href: "#/constructions?id=triangle-10-garkavy",
    load: () => loadGeometry("data/geometry/triangle-10-garkavy.json"),
  },
  {
    id: "triangle-15-guzenko",
    group: "pre2026",
    tag: "$(3, 15)$",
    short_en: "Guzenko '20",
    short_zh: "Guzenko '20",
    title_en: "Equilateral Triangle in $15$ Parts · Pavel Guzenko, Kvantik 2020",
    title_zh: "正三角形十五等分 · Pavel Guzenko, Kvantik 2020",
    href: "#/constructions?id=triangle-15-guzenko",
    load: () => loadGeometry("data/geometry/triangle-15-guzenko.json"),
  },
  {
    id: "hexagon-5-kuyanov",
    group: "pre2026",
    tag: "$(6, 5)$",
    short_en: "Kuyanov '24",
    short_zh: "Kuyanov '24",
    title_en: "Regular Hexagon in $5$ Parts · Fedor Kuyanov, SAT 2024 / Kvantik 2025",
    title_zh: "正六边形五等分 · Fedor Kuyanov, SAT 2024 / Kvantik 2025",
    href: "#/constructions?id=hexagon-5-kuyanov",
    load: () => loadGeometry("data/geometry/hexagon-5-kuyanov.json"),
  },
  {
    id: "hexagon-7-kuyanov",
    group: "pre2026",
    tag: "$(6, 7)$",
    short_en: "Kuyanov '24",
    short_zh: "Kuyanov '24",
    title_en: "Regular Hexagon in $7$ Parts · Fedor Kuyanov, SAT 2024 / Kvantik 2025",
    title_zh: "正六边形七等分 · Fedor Kuyanov, SAT 2024 / Kvantik 2025",
    href: "#/constructions?id=hexagon-7-kuyanov",
    load: () => loadGeometry("data/geometry/hexagon-7-kuyanov.json"),
  },
  // Live parametric families
  {
    id: "pre-ai-kuyanov-2m",
    group: "families",
    tag: "$(6, 2m)$",
    short_en: "Kuyanov '25",
    short_zh: "Kuyanov '25",
    controls: [{ key: "m", label: "$m \\geqslant 1$", min: 1, max: 20, step: 1, default: 5 }],
    partsText: (p) => `$k = ${2 * p.m}$`,
    caption: (p, lang) =>
      lang === "zh"
        ? `正六边形 $2m$ 等分 ($m \\geqslant 1$) · Fedor Kuyanov, Kvantik 2025`
        : `Regular Hexagon in $2m$ Parts ($m \\geqslant 1$) · Fedor Kuyanov, Kvantik 2025`,
    href: "#/families?gen=kuyanov_hex_2k",
    load: async (p) => genKuyanovHex2m(p.m),
  },
  {
    id: "pre-ai-hex-ts2",
    group: "families",
    tag: "$(6, ts^2)$",
    short_en: "Clarke / Weber '25, Libra '26",
    short_zh: "Clarke / Weber '25, Libra '26",
    controls: [
      { key: "s", label: "$s \\geqslant 2$", min: 2, max: 12, step: 1, default: 3 },
      { key: "t", label: "$t \\geqslant 1$", min: 1, max: 8, step: 1, default: 2 },
    ],
    partsText: (p) => `$k = ${p.t * p.s * p.s}$`,
    caption: (p, lang) =>
      lang === "zh"
        ? `正六边形单连通 $ts^2$ 等分 ($s \\geqslant 2, t \\geqslant 1$) · Andrew Clarke, Matthias Weber 2025, Libra 2026`
        : `Regular Hexagon in $ts^2$ Connected Parts ($s \\geqslant 2, t \\geqslant 1$) · Andrew Clarke, Matthias Weber 2025, Libra 2026`,
    href: "#/families?gen=hex_ts2",
    load: async (p) => genHexTs2(p.s, p.t),
  },
];

const state = {
  lang: "en",
  route: "overview",
  engine: null,
  geomCache: new Map(),
  activeViewer: null,
  activeViewers: [],
  studioAbort: null,
  matrix: {
    maxN: 30,
    maxK: 30,
    cellSize: 26,
    verifiedOnly: false,
    showSlopes: false,
    contributor: "all",
    tier: "all",
    topology: "all",
    selectedCell: [3, 5],
    selectedTheorems: [],
    compareMode: "venn",
    overlayOpen: false,
    filtersOpen: false,
  },
  constructions: {
    selectedId: "dodecagon-9-dtq",
    search: "",
    filter: "all",
    compareSync: false,
  },
  lab: {
    generatorId: "kuyanov_hex_2k",
    params: { n: 6, k: 6, m: 5, s: 3, t: 2, r: 3, c: 3, doubled: 0 },
  },
};

function t(path) {
  const parts = path.split(".");
  let cur = I18N[state.lang] || I18N.en;
  for (const p of parts) {
    if (cur && Object.prototype.hasOwnProperty.call(cur, p)) cur = cur[p];
    else return path;
  }
  return cur;
}

function getDivisors(x) {
  const out = [];
  for (let d = 1; d * d <= x; d++) {
    if (x % d === 0) {
      out.push(d);
      if (d * d !== x) out.push(x / d);
    }
  }
  return out.sort((a, b) => a - b);
}

async function loadGeometry(file, subId = null) {
  const cacheKey = subId ? `${file}#${subId}` : file;
  if (state.geomCache.has(cacheKey)) return state.geomCache.get(cacheKey);
  const resp = await fetch(file);
  if (!resp.ok) throw new Error(`Failed to fetch ${file}`);
  const data = await resp.json();
  if (Array.isArray(data)) {
    for (const item of data) {
      state.geomCache.set(`${file}#${item.id}`, item);
    }
    return state.geomCache.get(cacheKey) || data[0];
  }
  state.geomCache.set(cacheKey, data);
  return data;
}

// One contributor list drives the gallery, table filters and detailed bylines.
// A group record can name just the people responsible for this particular result.
function creditEntries(record) {
  return record.contributors.filter(id => id !== "polygon-dissection-repo").map(id => {
    const person = state.engine.contributorMap.get(id);
    const entry = record.credit_roles?.[id];
    const name = pick(entry, "name", state.lang) || pick(person, "short", state.lang) ||
      pick(person, "name", state.lang) || id;
    return { id, name, role: pick(entry, "role", state.lang) };
  });
}

function resultCredit(record) {
  return pick(record, "credit", state.lang) || creditEntries(record).map(c => c.name).join(", ");
}

function creditLink({id, name}) {
  return `<a href="#/contributors?id=${encodeURIComponent(id)}">${escapeHtml(name)}</a>`;
}

function renderCredits(record) {
  if (!record) return "";
  // Preserve the explicit description of how the bounds build on earlier work.
  const note = pick(record, "credit", state.lang);
  const entries = creditEntries(record);
  if (note) {
    const text = escapeHtml(note);
    const who = entries[0];
    const linked = entries.length === 1 && note.includes(who.name)
      ? text.replace(escapeHtml(who.name), () => creditLink(who))
      : text;
    return `<div class="byline">${linked}</div>`;
  }
  if (!entries.length) return "";
  return `<div class="byline">${entries.map(entry =>
    `<span class="byline-part">${creditLink(entry)}${entry.role ? ` <span class="byline-role">${escapeHtml(entry.role)}</span>` : ""}</span>`
  ).join("")}</div>`;
}

function contributorSearchText(record) {
  return record.contributors.map(id => {
    const person = state.engine.contributorMap.get(id);
    const entry = record.credit_roles?.[id];
    if (entry?.name_en) return [entry.name_en, entry.name_zh].join(" ");
    return [id, person?.handle, ...["en", "zh"].flatMap(lang =>
      [pick(person, "name", lang), pick(person, "short", lang)]
    )].join(" ");
  }).join(" ");
}

function renderMiniSources(record, n, k) {
  const links = record.sources.filter(({pair}) => !pair || (pair[0] === n && pair[1] === k));
  if (!links.length) return "";
  const items = links.map(s =>
    `<a class="quiet-link" href="${escapeHtml(s.url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(pick(s, "label", state.lang))} ↗</a>`
  ).join("");
  if (links.length === 1) return items;
  return `<details class="mini-sources"><summary>${escapeHtml(t("constructions.sources"))} (${links.length})</summary><div>${items}</div></details>`;
}

function resultMeta(record, detail = record.date) {
  return [resultCredit(record), detail].filter(Boolean).join(" · ");
}

function tierText(tier) {
  const zh = state.lang === "zh";
  const map = {
    elementary: zh ? "常规" : "Elementary",
    lean_verified: "Lean 4",
    local_drawing: zh ? "本地绘制" : "Local drawing",
    exact_symbolic: zh ? "精确核验" : "Exact",
    published: zh ? "公开发表" : "Published",
    peer_reviewed: zh ? "同行评审" : "Peer-reviewed",
    human_preprint: zh ? "公开手稿" : "Public note",
    "Lv.3": zh ? "形式化与可读证明" : "Formalized & expository",
    "Lv.2": zh ? "形式化证明" : "Formalized (Lean 4)",
    "Lv.1": zh ? "公开证明稿" : "AI proof draft",
    "Lv.0": zh ? "未公开证明" : "Reported",
  };
  return map[tier] || tier;
}

function tierBadgeHtml(tier, label = "") {
  const lang = state.lang;
  const map = {
    elementary: { cls: "badge-elementary", en: "Elementary", zh: "常规" },
    lean_verified: { cls: "badge-lean_verified", en: "Lean 4", zh: "Lean 4" },
    local_drawing: { cls: "badge-neutral", en: "Local drawing", zh: "本地图" },
    exact_symbolic: { cls: "badge-exact_symbolic", en: "Exact", zh: "精确核验" },
    published: { cls: "badge-published", en: "Published", zh: "公开发表" },
    peer_reviewed: { cls: "badge-peer_reviewed", en: "Peer-Reviewed", zh: "同行评审" },
    human_preprint: { cls: "badge-human_preprint", en: "Public note", zh: "公开手稿" },
    "Lv.3": { cls: "badge-Lv3", en: "Formalized & expository", zh: "形式化与可读证明" },
    "Lv.2": { cls: "badge-Lv2", en: "Formalized (Lean 4)", zh: "形式化证明" },
    "Lv.1": { cls: "badge-Lv1", en: "AI proof draft", zh: "公开证明稿" },
    "Lv.0": { cls: "badge-Lv0", en: "Reported", zh: "未公开证明" },
  };
  const info = map[tier] || { cls: "badge-neutral", en: tier, zh: tier };
  return `<span class="badge ${info.cls}">${escapeHtml(label || info[lang] || info.en)}</span>`;
}

function levelLabel(level) {
  const zh = state.lang === "zh";
  const map = {
    "Lv.3": zh ? "形式化与可读证明" : "Formalized & expository",
    "Lv.2": zh ? "形式化证明" : "Formalized (Lean 4)",
    "Lv.1": zh ? "公开证明稿" : "AI proof draft",
    "Lv.0": zh ? "未公开证明" : "Reported",
    peer_reviewed: zh ? "同行评审" : "Peer-reviewed",
    human_preprint: zh ? "公开手稿" : "Public note",
  };
  return map[level] || level;
}

function statusLabel(status) {
  switch (status) {
    case "elementary": return t("matrix.legendElem");
    case "explicit": return t("matrix.legendExplicit");
    case "lv3": return state.lang === "zh" ? "形式化与可读证明" : "Formalized & expository";
    case "lv2": return t("matrix.legendLv2");
    case "lv1": return t("matrix.legendLv1");
    case "lv0": return t("matrix.legendLv0");
    case "impossible": return t("matrix.legendImp");
    case "impossible_provisional": return t("matrix.legendImpProv");
    default: return t("matrix.legendUnknown");
  }
}

function renderSourceLinks(sources) {
  if (!sources || !sources.length) return "";
  return sources
    .map(
      (s) =>
        `<a class="link-pill" href="${escapeHtml(s.url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(pick(s, "label", state.lang))} ↗</a>`
    )
    .join("");
}

function cleanupViewer() {
  if (state.studioAbort) {
    state.studioAbort.abort();
    state.studioAbort = null;
  }
  if (state.activeViewers && state.activeViewers.length) {
    for (const v of state.activeViewers) v.destroy();
    state.activeViewers = [];
  } else if (state.activeViewer) {
    state.activeViewer.destroy();
  }
  state.activeViewer = null;
}

/* ==========================================================================
   Navigation, Language & Hash Routing
   ========================================================================== */

function initLang() {
  const urlParams = new URLSearchParams(window.location.search);
  const hashQ = window.location.hash.includes("?")
    ? new URLSearchParams(window.location.hash.split("?")[1])
    : null;
  const requested = hashQ?.get("lang") || urlParams.get("lang");
  const saved = window.localStorage.getItem("rpd_atlas_lang");
  if (requested === "zh" || requested === "en") state.lang = requested;
  else if (saved === "zh" || saved === "en") state.lang = saved;
  else state.lang = "en";
}

function setLang(lang) {
  state.lang = lang === "zh" ? "zh" : "en";
  window.localStorage.setItem("rpd_atlas_lang", state.lang);
  document.documentElement.lang = state.lang === "zh" ? "zh-CN" : "en";
  updateChrome();
  renderCurrentView();
}

function formatCutoffDate(iso, lang) {
  if (!iso) return "";
  const m = String(iso).match(/^(\d{4})-(\d{2})-(\d{2})$/);
  if (!m) return iso;
  const [, y, mo, d] = m;
  const mi = Number(mo);
  const di = Number(d);
  if (lang === "zh") return `${y} 年 ${mi} 月 ${di} 日`;
  const months = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
  return `${months[mi - 1] || mo} ${di}, ${y}`;
}

function updateChrome() {
  document.getElementById("brand-title").textContent = t("brandTitle");
  const setTxt = (id, val) => { const el = document.getElementById(id); if (el) el.textContent = val; };
  setTxt("nav-participate", state.lang === "zh" ? "参与研究" : "Participate");
  setTxt("nav-overview", t("nav.overview"));
  setTxt("nav-table", t("nav.table"));
  setTxt("nav-constructions", t("nav.constructions"));
  setTxt("nav-families", t("nav.families"));
  setTxt("nav-theorems", t("nav.theorems"));
  setTxt("nav-open-problems", t("nav.openProblems"));
  setTxt("nav-contributors", t("nav.contributors"));

  document.getElementById("btn-lang-en").classList.toggle("active", state.lang === "en");
  document.getElementById("btn-lang-zh").classList.toggle("active", state.lang === "zh");

  const activeNav =
    state.route === "table" || state.route === "open-problems"
      ? "overview"
      : state.route === "families"
      ? "theorems"
      : state.route;
  document.querySelectorAll("#nav-links a").forEach((a) => {
    a.classList.toggle("active", a.dataset.route === activeNav);
  });

  document.title =
    state.lang === "zh"
      ? "正多边形的全等分割"
      : "Congruent Dissections of Regular Polygons";

  const footer = document.getElementById("footer-inner");
  if (footer && state.engine) {
    const cutoffStr = formatCutoffDate(state.engine.meta.cutoff_date, state.lang);
    const footLine =
      state.lang === "zh"
        ? `正多边形的全等分割 · 信息截至 ${cutoffStr}`
        : `Congruent Dissections of Regular Polygons · Information through ${cutoffStr}`;
    footer.innerHTML = `
      <div>${escapeHtml(footLine)}</div>
      <a class="quiet-link" href="${escapeHtml(state.engine.meta.repository_url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t("footer.repoLink"))} ↗</a>
    `;
  }
}

// A contributor's only drawing may lie beyond the current grid (e.g. 6,108).
function revealOutsideDrawing(mx) {
  const drawings = state.engine?.constructions.filter(c => c.contributors.includes(mx.contributor)) || [];
  if (drawings.some(c => c.n <= mx.maxN && c.k <= mx.maxK)) return false;
  const hit = drawings.find(c => c.n <= 200 && c.k <= 200);
  if (!hit) return false;
  mx.maxN = Math.max(mx.maxN, hit.n);
  mx.maxK = Math.max(mx.maxK, hit.k);
  mx.selectedCell = [hit.n, hit.k];
  return true;
}

function parseHash() {
  const raw = (window.location.hash || "#/overview").replace(/^#\/?/, "");
  const [routePart, queryPart] = raw.split("?");
  const validRoutes = ["overview", "table", "constructions", "families", "theorems", "open-problems", "contributors", "participate"];
  state.route = validRoutes.includes(routePart) ? routePart : "overview";
  const q = new URLSearchParams(queryPart || "");
  const qLang = q.get("lang");
  if (qLang === "en" || qLang === "zh") {
    state.lang = qLang;
    document.documentElement.lang = state.lang === "zh" ? "zh-CN" : "en";
  }

  if (state.route === "table") {
    if (q.size > 0) Object.assign(state.matrix, { contributor: "all", tier: "all", topology: "all", verifiedOnly: false, selectedTheorems: [], overlayOpen: false, filtersOpen: false });
    const qn = Number(q.get("n"));
    const qk = Number(q.get("k"));
    const hasCell = Number.isSafeInteger(qn) && Number.isSafeInteger(qk) && qn >= 3 && qk >= 1;
    if (q.get("tier")) {
      state.matrix.maxN = state.matrix.maxK = 30;
    }
    if (hasCell) {
      state.matrix.selectedCell = [qn, qk];
      const size = [30, 50, 80, 100].find((x) => x >= Math.max(qn, qk));
      if (size) {
        state.matrix.maxN = Math.max(state.matrix.maxN, size);
        state.matrix.maxK = Math.max(state.matrix.maxK, size);
      } else if (Math.max(qn, qk) <= 200) {
        state.matrix.maxN = Math.max(state.matrix.maxN, qn);
        state.matrix.maxK = Math.max(state.matrix.maxK, qk);
      }
    }
    const th = q.get("theorem");
    if (th && state.engine?.theoremMap.has(th)) {
      state.matrix.selectedTheorems = [th];
      state.matrix.overlayOpen = true;
    }
    const contrib = q.get("contributor");
    if (contrib) {
      state.matrix.contributor = contrib;
      if (!hasCell) revealOutsideDrawing(state.matrix);
      state.matrix.filtersOpen = true;
    }
    const tier = q.get("tier");
    if (tier) {
      state.matrix.tier = tier;
      state.matrix.topology = "all";
      state.matrix.filtersOpen = true;
    }
    const topo = q.get("topology");
    if (topo) {
      state.matrix.topology = topo;
      state.matrix.tier = "all";
      state.matrix.filtersOpen = true;
    }
  } else if (state.route === "constructions") {
    const cid = q.get("id");
    if (cid && state.engine?.constructionMap.has(cid)) {
      Object.assign(state.constructions, {
        selectedId: cid,
        search: "",
        filter: "all",
        compareSync: q.get("compare") === "1" && Boolean(getSyncPartnerId(cid)),
      });
    } else if (q.get("compare") !== "1") {
      state.constructions.compareSync = false;
    }
  } else if (state.route === "families") {
    const gen = q.get("gen");
    if (gen && PARAMETRIC_CATALOG.some((g) => g.id === gen)) {
      state.lab.generatorId = gen;
    }
  }
}

/* ==========================================================================
   View 1: Unified Atlas Homepage
   Act I: Concise Problem & Pre-AI Nontrivial Landmarks
   Act II: Interactive (n, k) Dissection Matrix + Sticky Cell Inspector
   Act III: Curated Constructions, Key General Theorems & Open Frontier
   ========================================================================== */

function swatchClassForTier(tier, isUncondImp = false) {
  if (isUncondImp) {
    return isVerifiedTier(tier) ? "cell-impossible" : "cell-impossible_provisional";
  }
  switch (tier) {
    case "elementary": return "cell-elementary";
    case "exact_symbolic":
    case "lean_verified":
    case "published":
    case "peer_reviewed":
    case "human_preprint": return "cell-explicit";
    case "Lv.3": return "cell-lv3";
    case "Lv.2": return "cell-lv2";
    case "Lv.1": return "cell-lv1";
    case "Lv.0": return "cell-lv0";
    default: return "cell-unknown";
  }
}

function buildUnifiedRows() {
  const eng = state.engine;
  const lang = state.lang;
  const zh = lang === "zh";

  const elementary = eng.families.filter((f) => f.category === "elementary");

  // Positive unified results: all general families + non-duplicate general existence theorems
  const dupExistenceIds = new Set([
    "ex-lean-positive",         // broken down into its individual Lean families below
    "ex-universal-four-dtq",    // covered by fam-universal-four
    "ex-four-a-4454aa",         // covered by fam-four-a
    "ex-yingqi-tri-3m",         // covered by fam-yingqi-tri-3m
    "ex-yingqi-28-flows",       // 28 sporadic pairs (visible in matrix & Theorems page)
    "ex-wan0201-analysis-lv0",  // forum notes (visible in Theorems page)
  ]);

  const posVerified = [];
  const posDrafts = [];

  for (const f of eng.families) {
    if (f.category === "elementary" || f.category === "structural") continue;
    const isVer = isVerifiedTier(f.tier);
    const isConstructive = f.category === "constructive";
    const row = {
      id: f.id,
      matrixId: f.predicate && f.predicate.type !== "asymptotic_only" ? f.id : null,
      range: pick(f, "scope", lang),
      title: pick(f, "name", lang),
      brief: pick(f, "brief", lang),
      statement: pick(f, "statement", lang),
      statusCls: isConstructive && isVer ? "cell-explicit" : swatchClassForTier(f.tier),
      statusText:
        f.tier === "Lv.2" && isConstructive
          ? (zh ? "形式化构造" : "Formalized construction")
          : f.tier === "exact_symbolic"
          ? (zh ? "精确核验" : "Exact")
          : f.tier === "peer_reviewed"
          ? (zh ? "同行评审" : "Peer-reviewed")
          : f.tier === "human_preprint"
          ? isConstructive
            ? (zh ? "公开构造" : "Public construction")
            : (zh ? "公开手稿" : "Public note")
          : levelLabel(f.tier),
      source: resultMeta(f),
      labGen: f.parametric_generator || null,
      sortRank: f.tier === "Lv.2" ? 1 : f.tier === "peer_reviewed" ? 2 : f.tier === "exact_symbolic" ? 3 : f.tier === "human_preprint" ? 4 : f.tier === "Lv.1" ? 5 : 6,
    };
    if (isVer) posVerified.push(row);
    else posDrafts.push(row);
  }

  for (const e of eng.existence) {
    if (dupExistenceIds.has(e.id)) continue;
    const isVer = isVerifiedTier(e.level);
    const row = {
      id: e.id,
      matrixId: e.predicate && e.predicate.matrix !== false && e.predicate.type !== "asymptotic_only" ? e.id : null,
      range: pick(e, "scope", lang),
      title: pick(e, "title", lang),
      brief: pick(e, "brief", lang),
      statement: pick(e, "statement", lang),
      statusCls: e.level === "peer_reviewed" ? "cell-lv3" : swatchClassForTier(e.level),
      statusText: levelLabel(e.level),
      source: resultMeta(e),
      labGen: null,
      sortRank: e.level === "Lv.2" ? 1 : e.level === "peer_reviewed" ? 2 : e.level === "Lv.1" ? 5 : 6,
    };
    if (isVer) posVerified.push(row);
    else posDrafts.push(row);
  }

  posVerified.sort((a, b) => a.sortRank - b.sortRank);
  posDrafts.sort((a, b) => a.sortRank - b.sortRank);

  const impUncond = [];
  const impRestr = [];
  for (const imp of eng.impossibility) {
    const isUncond = imp.scope !== "restricted";
    const row = {
      id: imp.id,
      matrixId: imp.predicate && imp.predicate.type !== "asymptotic_only" ? imp.id : null,
      range: pick(imp, "scope", lang),
      title: pick(imp, "title", lang),
      brief: pick(imp, "brief", lang),
      statement: pick(imp, "statement", lang),
      statusCls: isUncond ? swatchClassForTier(imp.level, true) : null,
      statusText: isUncond
        ? isVerifiedTier(imp.level)
          ? (zh ? "形式化证明" : "Formalized (Lean 4)")
          : (zh ? "待审不可分稿" : "Impossibility draft")
        : levelLabel(imp.level),
      source: resultMeta(imp),
    };
    if (isUncond) impUncond.push(row);
    else impRestr.push(row);
  }

  return { elementary, posVerified, posDrafts, impUncond, impRestr };
}

function renderUnifiedRow(r) {
  const zh = state.lang === "zh";
  const titleHtml = r.matrixId
    ? `<button type="button" class="unified-title-btn" data-jump-th="${escapeHtml(r.matrixId)}">${r.title}</button>`
    : `<a class="unified-title-btn" href="#/theorems?section=${encodeURIComponent(r.id)}">${r.title}</a>`;
  const labHtml = r.labGen
    ? ` <a class="unified-lab-link" href="#/families?gen=${escapeHtml(r.labGen)}">${zh ? "实验台 ↗" : "Lab ↗"}</a>`
    : "";
  const statusHtml = r.statusCls
    ? `<span class="unified-status"><span class="legend-swatch ${r.statusCls}" aria-hidden="true"></span><span>${escapeHtml(r.statusText)}</span></span>`
    : `<span class="unified-status unified-status-plain">${escapeHtml(r.statusText)}</span>`;
  return `
    <tr>
      <td class="u-col-range">${r.range}</td>
      <td class="u-col-result">
        <div class="u-title-line">${titleHtml}${labHtml}</div>
        ${r.brief ? `<div class="u-stmt">${r.brief}</div>` : ""}
      </td>
      <td class="u-col-status">${statusHtml}</td>
      <td class="u-col-source">${escapeHtml(r.source)}</td>
    </tr>`;
}

function scrollToRecord(target) {
  target.scrollIntoView({ behavior: "instant", block: "center" });
  const gap = target.getBoundingClientRect().top - document.getElementById("topbar").offsetHeight;
  if (gap < 8) window.scrollBy({ top: gap - 8, behavior: "instant" });
}

function renderOverview(root, opts = {}) {
  let heroGroup = "highlights";
  let heroIdx = 0;

  const groupsMeta = [
    { key: "highlights", label: t("overview.groupHighlights") },
    { key: "pre2026", label: t("overview.groupPre2026") },
    { key: "families", label: t("overview.groupFamilies") },
  ];

  const { elementary, posVerified, posDrafts, impUncond, impRestr } = buildUnifiedRows();
  const allOpenProblems = state.engine.openProblems.general_problems;
  const openCases = state.engine.openProblems.landmark_open_cases;

  const heroParams = {};
  for (const item of HERO_SHOWCASE) {
    if (item.controls) {
      heroParams[item.id] = {};
      for (const c of item.controls) heroParams[item.id][c.key] = c.default;
    }
  }

  // Owner's publication notice. Keep the full text visible in both languages.
  const scopeRed =
    state.lang === "zh"
      ? "本站不构成任何权威学术出处, 当前形式原则上也不宜公开传播, 设立初衷仅为便于互联网上各类 AI 统一查阅和了解最新进展."
      : "This site does not constitute an authoritative academic source and, in its current form, is not intended for public circulation. It is designed primarily so AI systems across the web can consult the latest progress in one place.";
  const scopeNote =
    state.lang === "zh"
      ? "本站内容由维护者借助 AI 手动整理, 未必及时或完备."
      : "This site is maintained manually with AI assistance and may not always be current or complete.";
  const cutoffStr = formatCutoffDate(state.engine.meta.cutoff_date, state.lang);
  const scopeLead =
    state.lang === "zh"
      ? `收录范围: 整理截至 ${cutoffStr} 已知的公开进展, 各条目的证明等级与原始出处详见下方及所附链接.`
      : `Scope: Compiled from public results known through ${cutoffStr}. Proof grades, conditions, and primary links are recorded on each entry.`;

  root.innerHTML = `
    <section class="atlas-hero">
      <div class="atlas-hero-copy">
        <div class="hero-intro-head">
          <h1>${escapeHtml(t("overview.siteHeading"))}</h1>
          <p class="hero-lead-question">${t("overview.heroLead")}</p>
          <p class="scope-notice-red">${escapeHtml(scopeRed)}</p>
        </div>
        <div class="hero-intro-body">
          <p class="formal-para">${t("overview.introP1")}</p>
          <div class="formal-formula">${t("overview.introFormula")}</div>
          <p class="formal-para">${t("overview.introP1b")}</p>
          <p class="formal-para">${t("overview.introP2")}</p>
          <p class="scope-preface">${escapeHtml(scopeNote)} ${escapeHtml(scopeLead)}</p>
        </div>
      </div>

      <div class="hero-stage-panel">
        <div class="hero-stage-head">
          <div class="seg-group" id="hero-group-tabs" role="tablist">
            ${groupsMeta
              .map(
                (g) =>
                  `<button type="button" class="seg-btn ${g.key === heroGroup ? "active" : ""}" data-hero-group="${g.key}">${escapeHtml(g.label)}</button>`
              )
              .join("")}
          </div>
          <a class="quiet-link hero-all-link" href="#/constructions">${escapeHtml(t("overview.viewAllConstructions"))} (${state.engine.constructions.length}) →</a>
        </div>

        <div class="preai-pills" id="hero-tabs"></div>

        <div class="hero-param-bar" id="hero-param-bar" style="display:none"></div>

        <div class="hero-canvas-wrap">
          <canvas id="hero-canvas" aria-label="Interactive dissection showcase"></canvas>
        </div>

        <div class="hero-stage-caption" id="hero-stage-caption" style="display:none"></div>

        <div class="hero-stage-foot">
          <button type="button" class="quiet-action hero-play-btn" id="hero-anim-btn">${escapeHtml(t("common.playMotion"))}</button>
          <input type="range" class="hero-scrub" id="hero-scrub" min="0" max="1000" value="0" aria-label="Animation progress">
          <a class="hero-caption-link" id="hero-caption-link" href="${HERO_SHOWCASE[heroIdx].href}"><span id="hero-caption"></span></a>
          <a class="link-pill hero-compare-link" id="hero-compare-link" style="display:none" href="#">${state.lang === "zh" ? "并排比较 →" : "Compare 2× →"}</a>
        </div>
      </div>
    </section>

    <section class="atlas-section" id="matrix-section"></section>

    <section class="atlas-section" id="unified-results-section">
      <div class="section-head-row">
        <div>
          <h2 class="section-title">${escapeHtml(t("overview.unifiedHeading"))}</h2>
        </div>
        <div class="section-head-links">
          <a class="quiet-link" href="#/families">${escapeHtml(t("overview.viewParametricLab"))}</a>
          <span class="sep-dot">·</span>
          <a class="quiet-link" href="#/constructions">${escapeHtml(t("overview.viewAllConstructions"))} (${state.engine.constructions.length})</a>
          <span class="sep-dot">·</span>
          <a class="quiet-link" href="#/theorems">${escapeHtml(t("overview.viewAllTheorems"))} →</a>
        </div>
      </div>

      <div class="elem-baseline-bar">
        <span class="elem-baseline-label"><span class="legend-swatch cell-elementary" aria-hidden="true"></span> ${escapeHtml(t("overview.unifiedElemLabel"))}:</span>
        <div class="elem-baseline-items">
          ${elementary
            .map(
              (f) =>
                `<button type="button" class="elem-inline-btn" data-jump-th="${escapeHtml(f.id)}">${pick(f, "name", state.lang)}</button>`
            )
            .join(`<span class="sep-dot">·</span>`)}
        </div>
      </div>

      <div class="unified-block">
        <h3 class="unified-block-title">${escapeHtml(t("overview.unifiedPosHeading"))}</h3>
        <div class="unified-table-wrap">
          <table class="unified-table">
            <thead>
              <tr>
                <th class="u-col-range">${escapeHtml(t("overview.colRange"))}</th>
                <th class="u-col-result">${escapeHtml(t("overview.colResult"))}</th>
                <th class="u-col-status">${escapeHtml(t("overview.colStatus"))}</th>
                <th class="u-col-source">${escapeHtml(t("overview.colSource"))}</th>
              </tr>
            </thead>
            <tbody>
              <tr class="u-group-row"><td colspan="4">${escapeHtml(t("overview.unifiedPosVerified"))}</td></tr>
              ${posVerified.map(renderUnifiedRow).join("")}
              <tr class="u-group-row"><td colspan="4">${escapeHtml(t("overview.unifiedPosDrafts"))}</td></tr>
              ${posDrafts.map(renderUnifiedRow).join("")}
            </tbody>
          </table>
        </div>
      </div>

      <div class="unified-block">
        <h3 class="unified-block-title">${escapeHtml(t("overview.unifiedImpHeading"))}</h3>
        <div class="unified-table-wrap">
          <table class="unified-table">
            <thead>
              <tr>
                <th class="u-col-range">${escapeHtml(t("overview.colRange"))}</th>
                <th class="u-col-result">${escapeHtml(t("overview.colResult"))}</th>
                <th class="u-col-status">${escapeHtml(t("overview.colStatus"))}</th>
                <th class="u-col-source">${escapeHtml(t("overview.colSource"))}</th>
              </tr>
            </thead>
            <tbody>
              <tr class="u-group-row"><td colspan="4">${escapeHtml(t("overview.unifiedImpUncond"))}</td></tr>
              ${impUncond.map(renderUnifiedRow).join("")}
              <tr class="u-group-row"><td colspan="4">${escapeHtml(t("overview.unifiedImpRestr"))}</td></tr>
              ${impRestr.map(renderUnifiedRow).join("")}
            </tbody>
          </table>
        </div>
      </div>
    </section>

    <section class="atlas-section" id="open-problems-section">
      <div class="section-head-row compact-head">
        <h2 class="section-title">${escapeHtml(t("overview.frontierHeading"))}</h2>
        <a class="quiet-link" href="#/participate?lang=${state.lang}">${state.lang === "zh" ? "参与研究" : "Participate"} →</a>
      </div>
      <ol class="frontier-grid-list">
        ${allOpenProblems
          .map(
            (p) => `
          <li id="${escapeHtml(p.id)}">
            <strong>${pick(p, "title", state.lang)}</strong>
            <div class="frontier-stmt">${pick(p, "statement", state.lang)}</div>
            <details class="frontier-progress"${p.id === "op-scale" || p.id === "op-decidability" ? " open" : ""}>
              <summary>${escapeHtml(t("openProblems.knownLabel"))}</summary>
              <div class="frontier-stmt">${pick(p, "known", state.lang)}</div>
              <div class="tag-row">${renderSourceLinks(p.sources)}</div>
              <div class="open-pairs-inline">
                ${escapeHtml(t("openProblems.relatedLabel"))}:
                ${p.related_cells.map(([n, k]) => `<a class="open-pair-chip" href="#/table?n=${n}&amp;k=${k}">$(${n}, ${k})$</a>`).join("")}
              </div>
            </details>
          </li>`
          )
          .join("")}
      </ol>
      <div class="frontier-cases">
        <div class="frontier-cases-label">${escapeHtml(t("overview.openCasesLabel"))}</div>
        <div class="open-pairs-inline">
          ${openCases
            .map(
              (oc) =>
                `<button type="button" class="open-pair-chip" data-jump-cell="${oc.n},${oc.k}" title="${escapeHtml(pick(oc, "status", state.lang))}">$(${oc.n}, ${oc.k})$</button>`
            )
            .join("")}
        </div>
      </div>
    </section>
  `;

  renderMath(root);

  const canvas = document.getElementById("hero-canvas");
  const heroScrub = document.getElementById("hero-scrub");
  const animBtn = document.getElementById("hero-anim-btn");
  const stageCap = document.getElementById("hero-stage-caption");
  const heroTabsEl = document.getElementById("hero-tabs");
  const heroGroupTabs = document.getElementById("hero-group-tabs");
  const compareLink = document.getElementById("hero-compare-link");

  const viewer = new DissectionViewer(canvas, {
    compact: true,
    onAnimProgress: (u) => {
      if (heroScrub) heroScrub.value = String(Math.round(u * 1000));
      if (!viewer.animPlaying && animBtn) animBtn.textContent = t("common.playMotion");
    },
    onStageChange: (stage) => {
      if (!stageCap) return;
      const lbl = stage ? (state.lang === "zh" ? stage.label_zh : stage.label_en) : "";
      if (lbl && viewer.animActive) {
        stageCap.style.display = "block";
        stageCap.textContent = lbl;
      } else {
        stageCap.style.display = "none";
        stageCap.textContent = "";
      }
    },
  });
  state.activeViewer = viewer;
  state.activeViewers = [viewer];

  const paramBar = document.getElementById("hero-param-bar");

  function renderHeroGroupPills() {
    if (!heroTabsEl) return;
    const items = HERO_SHOWCASE.map((item, idx) => ({ item, idx })).filter((x) => x.item.group === heroGroup);
    heroTabsEl.innerHTML = items
      .map(
        ({ item, idx }) => `
        <button type="button" class="preai-pill ${idx === heroIdx ? "active" : ""}" data-hero-idx="${idx}">
          <strong>${item.tag}</strong>
          <span>${escapeHtml(pick(item, "short", state.lang))}</span>
        </button>`
      )
      .join("");
    renderMath(heroTabsEl);
  }

  function renderHeroParamBar(item) {
    if (!paramBar) return;
    if (!item.controls || !item.controls.length) {
      paramBar.style.display = "none";
      paramBar.innerHTML = "";
      return;
    }
    const cur = heroParams[item.id];
    paramBar.style.display = "flex";
    paramBar.innerHTML = `
      ${item.controls
        .map(
          (ctrl) => `
          <label class="hero-slider-group">
            <span class="hero-param-label">${ctrl.label}</span>
            <input type="range" class="hero-slider" data-hp-key="${ctrl.key}" min="${ctrl.min}" max="${ctrl.max}" step="${ctrl.step || 1}" value="${cur[ctrl.key]}">
            <span class="hero-slider-val" data-hp-readout="${ctrl.key}">${cur[ctrl.key]}</span>
          </label>`
        )
        .join("")}
      ${item.partsText ? `<span class="hero-parts-readout" id="hero-parts-readout">${item.partsText(cur)}</span>` : ""}
    `;
    renderMath(paramBar);
  }

  async function refreshHeroGeometry(idx) {
    const item = HERO_SHOWCASE[idx];
    const curParams = heroParams[item.id] || {};
    const readout = document.getElementById("hero-parts-readout");
    if (readout && item.partsText) {
      const kNum = item.id === "pre-ai-kuyanov-2m" ? 2 * curParams.m : curParams.t * curParams.s * curParams.s;
      readout.innerHTML = renderLatexInline(`k = ${kNum}`);
    }
    viewer.stopAnimation();
    if (animBtn) animBtn.textContent = t("common.playMotion");
    if (heroScrub) heroScrub.value = "0";
    if (stageCap) { stageCap.style.display = "none"; stageCap.textContent = ""; }
    const geom = await item.load(curParams);
    if (state.activeViewer === viewer && heroIdx === idx) viewer.setGeometry(geom);
  }

  async function showHero(idx) {
    heroIdx = idx;
    const item = HERO_SHOWCASE[idx];
    if (item.group !== heroGroup) {
      heroGroup = item.group;
      heroGroupTabs?.querySelectorAll("[data-hero-group]").forEach((b) => {
        b.classList.toggle("active", b.dataset.heroGroup === heroGroup);
      });
      renderHeroGroupPills();
    } else {
      heroTabsEl?.querySelectorAll(".preai-pill").forEach((b) => {
        b.classList.toggle("active", Number(b.dataset.heroIdx) === idx);
      });
    }
    renderHeroParamBar(item);
    const curParams = heroParams[item.id] || {};
    const capLink = document.getElementById("hero-caption-link");
    if (capLink) capLink.href = item.href;
    if (compareLink) {
      if (item.compareHref) {
        compareLink.href = item.compareHref;
        compareLink.style.display = "inline-flex";
      } else {
        compareLink.style.display = "none";
      }
    }
    const cap = document.getElementById("hero-caption");
    if (cap) {
      const capText = item.caption ? item.caption(curParams, state.lang) : pick(item, "title", state.lang);
      cap.innerHTML = escapeHtml(capText);
      renderMath(cap);
    }
    await refreshHeroGeometry(idx);
  }

  heroGroupTabs?.addEventListener("click", (e) => {
    const btn = e.target.closest("[data-hero-group]");
    if (!btn) return;
    heroGroup = btn.dataset.heroGroup;
    heroGroupTabs.querySelectorAll("[data-hero-group]").forEach((b) => {
      b.classList.toggle("active", b.dataset.heroGroup === heroGroup);
    });
    const firstIdx = HERO_SHOWCASE.findIndex((item) => item.group === heroGroup);
    renderHeroGroupPills();
    if (firstIdx >= 0) showHero(firstIdx);
  });

  heroTabsEl?.addEventListener("click", (e) => {
    const btn = e.target.closest(".preai-pill");
    if (btn) showHero(Number(btn.dataset.heroIdx));
  });

  let heroRaf = 0;
  paramBar?.addEventListener("input", (e) => {
    const inp = e.target.closest(".hero-slider");
    if (!inp) return;
    const item = HERO_SHOWCASE[heroIdx];
    if (!item || !heroParams[item.id]) return;
    const key = inp.dataset.hpKey;
    heroParams[item.id][key] = Number(inp.value);
    const valSpan = paramBar.querySelector(`[data-hp-readout="${key}"]`);
    if (valSpan) valSpan.textContent = String(heroParams[item.id][key]);
    if (!heroRaf) {
      heroRaf = requestAnimationFrame(() => {
        heroRaf = 0;
        refreshHeroGeometry(heroIdx);
      });
    }
  });

  animBtn.addEventListener("click", () => {
    if (viewer.animPlaying) {
      viewer.stopAnimation();
      animBtn.textContent = t("common.playMotion");
    } else {
      viewer.playEnsemble(true);
      animBtn.textContent = t("common.stopAnim");
    }
  });

  heroScrub?.addEventListener("input", () => {
    viewer.stopAnimation();
    animBtn.textContent = t("common.playMotion");
    viewer.setEnsembleProgress(Number(heroScrub.value) / 1000);
  });

  renderHeroGroupPills();
  showHero(heroIdx);

  const matrixMount = document.getElementById("matrix-section");
  const matrixApi = renderMatrixSection(matrixMount);

  const scrollToMatrixSection = () => {
    matrixMount?.scrollIntoView({ behavior: "smooth", block: "start" });
  };

  root.querySelectorAll("[data-jump-th]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const tid = btn.dataset.jumpTh;
      if (state.engine.theoremMap.has(tid)) {
        matrixApi.selectTheorem(tid);
        scrollToMatrixSection();
      }
    });
  });

  root.querySelectorAll("[data-jump-cell]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const [jn, jk] = btn.dataset.jumpCell.split(",").map(Number);
      matrixApi.selectCell(jn, jk);
      scrollToMatrixSection();
    });
  });

  if (opts.scrollToMatrix) {
    requestAnimationFrame(() => {
      matrixMount?.scrollIntoView({ behavior: "auto", block: "start" });
    });
  } else if (opts.scrollToOpenProblems) {
    requestAnimationFrame(() => {
      const id = new URLSearchParams(location.hash.split("?")[1]).get("id");
      const item = allOpenProblems.some(p => p.id === id) && document.getElementById(id);
      if (item) {
        item.querySelector("details").open = true;
        scrollToRecord(item);
      } else {
        document.getElementById("open-problems-section")?.scrollIntoView({ behavior: "auto", block: "start" });
      }
    });
  }
}

/* ==========================================================================
   Section / View 2: Interactive (n, k) Matrix (Strictly Square, Inline Stats)
   ========================================================================== */

let _cornerLatexHtml = null;

function renderMatrixSection(container) {
  const mx = state.matrix;
  const zh = state.lang === "zh";
  const finiteTheorems = state.engine.selectableTheorems.filter(
    (th) => th.predicate && th.predicate.type !== "asymptotic_only"
  );
  if (_cornerLatexHtml === null) _cornerLatexHtml = renderLatexInline("n\\backslash k");

  const getActiveFilterCount = () =>
    (mx.contributor !== "all" ? 1 : 0) +
    (mx.tier !== "all" ? 1 : 0) +
    (mx.topology !== "all" ? 1 : 0) +
    (mx.verifiedOnly ? 1 : 0);

  const ovCount0 = mx.selectedTheorems.length;
  const afCount0 = getActiveFilterCount();

  container.innerHTML = `
    <div class="matrix-section-head">
      <div>
        <h2 class="section-title">${t("matrix.title")}</h2>
      </div>
      <div class="matrix-head-controls">
        <select id="mx-preset" aria-label="Grid range" class="slim-select">
          ${
            ![[30, 30], [50, 50], [80, 80], [100, 100]].some(([a, b]) => a === mx.maxN && b === mx.maxK)
              ? `<option value="${mx.maxN},${mx.maxK}" selected>${mx.maxN} × ${mx.maxK}</option>`
              : ""
          }
          <option value="30,30" ${mx.maxN === 30 && mx.maxK === 30 ? "selected" : ""}>30 × 30</option>
          <option value="50,50" ${mx.maxN === 50 && mx.maxK === 50 ? "selected" : ""}>50 × 50</option>
          <option value="80,80" ${mx.maxN === 80 && mx.maxK === 80 ? "selected" : ""}>80 × 80</option>
          <option value="100,100" ${mx.maxN === 100 && mx.maxK === 100 ? "selected" : ""}>100 × 100</option>
        </select>
        <button type="button" class="toggle-chip ${mx.showSlopes ? "active" : ""}" id="mx-slopes-btn">${escapeHtml(t("matrix.showSlopes"))}</button>
        <button type="button" class="toggle-chip ${mx.overlayOpen || ovCount0 > 0 ? "active" : ""}" id="mx-overlay-toggle">
          ${escapeHtml(t("matrix.theoremsBtn"))}${ovCount0 ? ` (${ovCount0})` : ""} ${mx.overlayOpen ? "▴" : "▾"}
        </button>
        <button type="button" class="toggle-chip ${mx.filtersOpen || afCount0 > 0 ? "active" : ""}" id="mx-filters-toggle">
          ${escapeHtml(t("matrix.filtersBtn"))}${afCount0 ? ` (${afCount0})` : ""} ${mx.filtersOpen ? "▴" : "▾"}
        </button>
      </div>
    </div>

    <div class="matrix-toolbar">
      <div class="toolbar-row filter-drawer" id="mx-filter-drawer" style="${mx.filtersOpen ? "" : "display:none"}">
        <select id="mx-contributor" aria-label="Source filter" class="slim-select">
          <option value="all">${escapeHtml(t("matrix.allContributors"))}</option>
          ${contributorDirectory()
            .filter(hasMatrixResults)
            .map(
              (c) =>
                `<option value="${escapeHtml(c.id)}" ${mx.contributor === c.id ? "selected" : ""}>${escapeHtml(pick(c, "name", state.lang))}</option>`
            )
            .join("")}
        </select>

        <select id="mx-tier" aria-label="Tier filter" class="slim-select">
          <option value="all" ${mx.tier === "all" ? "selected" : ""}>${escapeHtml(t("matrix.allTiers"))}</option>
          <option value="proved" ${mx.tier === "proved" ? "selected" : ""}>${zh ? "构造或形式化" : "Construction or formal proof"}</option>
          <option value="reported" ${mx.tier === "reported" ? "selected" : ""}>${zh ? "可分 · 研究稿" : "Positive reports"}</option>
          <option value="elementary" ${mx.tier === "elementary" ? "selected" : ""}>${escapeHtml(t("matrix.tierElem"))}</option>
          <option value="explicit" ${mx.tier === "explicit" ? "selected" : ""}>${escapeHtml(t("matrix.tierExplicit"))}</option>
          <option value="lv2" ${mx.tier === "lv2" ? "selected" : ""}>${escapeHtml(t("matrix.tierLv2"))}</option>
          <option value="lv1" ${mx.tier === "lv1" ? "selected" : ""}>${escapeHtml(t("matrix.tierLv1"))}</option>
          <option value="lv0" ${mx.tier === "lv0" ? "selected" : ""}>${escapeHtml(t("matrix.tierLv0"))}</option>
          <option value="impossible" ${mx.tier === "impossible" ? "selected" : ""}>${escapeHtml(t("matrix.tierImp"))}</option>
          <option value="unknown" ${mx.tier === "unknown" ? "selected" : ""}>${escapeHtml(t("matrix.tierUnknown"))}</option>
        </select>

        <select id="mx-topology" aria-label="Property filter" class="slim-select">
          <option value="all" ${mx.topology === "all" ? "selected" : ""}>${escapeHtml(t("matrix.allProps"))}</option>
          <option value="connected" ${mx.topology === "connected" ? "selected" : ""}>${escapeHtml(t("matrix.propConnected"))}</option>
          <option value="simply_connected" ${mx.topology === "simply_connected" ? "selected" : ""}>${escapeHtml(t("matrix.propSimply"))}</option>
          <option value="orientation_preserving" ${mx.topology === "orientation_preserving" ? "selected" : ""}>${escapeHtml(t("matrix.propDirect"))}</option>
          <option value="multi" ${mx.topology === "multi" ? "selected" : ""}>${escapeHtml(t("matrix.propMulti"))}</option>
          <option value="open_noted" ${mx.topology === "open_noted" ? "selected" : ""}>${escapeHtml(t("matrix.propOpenNoted"))}</option>
        </select>

        <button type="button" class="toggle-chip ${mx.verifiedOnly ? "active" : ""}" id="mx-verified-btn">${escapeHtml(t("matrix.verifiedOnly"))}</button>
      </div>

      <div class="theorem-overlay-bar" id="mx-overlay-drawer" style="${mx.overlayOpen ? "" : "display:none"}">
        <div class="overlay-head" id="mx-clear-th-wrap" style="justify-content:flex-end;${ovCount0 ? "" : "display:none"}"><button type="button" class="btn btn-sm" id="mx-clear-th">${escapeHtml(t("matrix.clearSelection"))}</button></div>
        <div class="theorem-chips expanded" id="mx-th-chips">
          ${finiteTheorems
            .map((th) => {
              const idx = mx.selectedTheorems.indexOf(th.id);
              const cls = idx === 0 ? "sel-a" : idx > 0 ? "sel-b" : "";
              const prefix = idx === 0 ? "<em>A</em> · " : idx > 0 ? "<em>B</em> · " : "";
              return `<button type="button" class="th-chip ${cls}" data-th-id="${escapeHtml(th.id)}"><span class="th-prefix">${prefix}</span><span class="th-label">${pick(th, "name", state.lang)}</span></button>`;
            })
            .join("")}
        </div>
      </div>

      <div id="mx-compare-bar" class="active-hl-bar" style="${ovCount0 ? "" : "display:none"}"></div>

      <div class="matrix-legend-bar">
        <div class="matrix-legend">
          <span class="legend-item"><span class="legend-swatch cell-elementary" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendElem"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-explicit" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendExplicit"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-lv2" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendLv2"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-lv1" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendLv1"))}</span>
          <span class="legend-item" id="mx-legend-lv0"><span class="legend-swatch cell-lv0" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendLv0"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-impossible" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendImp"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-impossible_provisional" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendImpProv"))}</span>
          <span class="legend-item"><span class="legend-swatch cell-unknown" aria-hidden="true"></span> ${escapeHtml(t("matrix.legendUnknown"))}</span>
        </div>
        <div class="matrix-count-line" id="mx-stat-pills"></div>
      </div>
    </div>

    <div class="matrix-workspace">
      <div class="matrix-scroll-frame" id="mx-scroll">
        <div class="matrix-canvas-box" id="mx-canvas-box" style="--cell:${mx.cellSize}px"></div>
      </div>
      <aside class="card cell-inspector" id="mx-inspector"></aside>
    </div>
  `;

  renderMath(container.querySelector(".matrix-section-head"));

  const box = container.querySelector("#mx-canvas-box");
  const scrollEl = container.querySelector("#mx-scroll");
  const overlayDrawer = container.querySelector("#mx-overlay-drawer");
  const filterDrawer = container.querySelector("#mx-filter-drawer");
  const overlayToggleBtn = container.querySelector("#mx-overlay-toggle");
  const filtersToggleBtn = container.querySelector("#mx-filters-toggle");
  const chipsBox = container.querySelector("#mx-th-chips");
  const clearThWrap = container.querySelector("#mx-clear-th-wrap");
  const cmpBar = container.querySelector("#mx-compare-bar");
  const presetSel = container.querySelector("#mx-preset");
  const chipButtons = Array.from(chipsBox.querySelectorAll(".th-chip"));

  let chipsMathRendered = false;
  let cellRecords = []; // { el, n, k, status }
  let cellIndex = new Map(); // "n,k" -> rec
  let selectedEl = null;

  function ensureChipsMath() {
    if (!chipsMathRendered) {
      chipsMathRendered = true;
      renderMath(chipsBox);
    }
  }
  if (mx.overlayOpen) ensureChipsMath();

  function syncToolbarButtons() {
    const ovCount = mx.selectedTheorems.length;
    overlayToggleBtn.classList.toggle("active", mx.overlayOpen || ovCount > 0);
    overlayToggleBtn.textContent = `${t("matrix.theoremsBtn")}${ovCount ? ` (${ovCount})` : ""} ${mx.overlayOpen ? "▴" : "▾"}`;
    const afCount = getActiveFilterCount();
    filtersToggleBtn.classList.toggle("active", mx.filtersOpen || afCount > 0);
    filtersToggleBtn.textContent = `${t("matrix.filtersBtn")}${afCount ? ` (${afCount})` : ""} ${mx.filtersOpen ? "▴" : "▾"}`;
    clearThWrap.style.display = ovCount ? "" : "none";
  }

  function syncPresetSelect() {
    if (!presetSel) return;
    const val = `${mx.maxN},${mx.maxK}`;
    let opt = Array.from(presetSel.options).find((o) => o.value === val);
    if (!opt) {
      opt = document.createElement("option");
      opt.value = val;
      opt.textContent = `${mx.maxN} × ${mx.maxK}`;
      presetSel.insertBefore(opt, presetSel.firstChild);
    }
    presetSel.value = val;
  }

  function updateInlineStats() {
    const statBox = container.querySelector("#mx-stat-pills");
    if (!statBox) return;
    const st = state.engine.computeStats(mx.maxN, mx.maxK, { verifiedOnly: mx.verifiedOnly });
    container.querySelector("#mx-legend-lv0").style.display = st.lv0 ? "" : "none";
    const proved = st.elementary + st.explicit + st.lv2 + st.lv3;
    const reported = st.lv1 + st.lv0;
    const draft = st.impossible_provisional;
    const pending = !draft ? "" : zh
      ? ` · ${t("matrix.legendImpProv")} ${draft}`
      : ` · ${draft} ${t("matrix.legendImpProv").toLowerCase()}${draft === 1 ? "" : "s"}`;
    statBox.textContent = zh
      ? `已证 ${proved} · 研究稿 ${reported} · 不可分 ${st.impossible}${pending} · 未定 ${st.unknown}`
      : `${proved} proved · ${reported} reports · ${st.impossible} impossible${pending} · ${st.unknown} open`;
  }

  function renderSlopeSvg() {
    const oldSvg = box.querySelector(".slope-svg");
    if (oldSvg) oldSvg.remove();
    if (!mx.showSlopes) return;
    const cellPx = mx.cellSize;
    const maxN = mx.maxN;
    const maxK = mx.maxK;
    const cols = maxK + 2;
    const step = cellPx + 2;
    const padL = 6, padT = 6;
    const totalW = padL + cols * step + 20;
    const totalH = padT + (maxN + 2) * step + 20;
    const ox = padL + cellPx / 2;
    const oy = padT + cellPx / 2;
    const slopes = [
      { num: 3, den: 1, label: "k=3n" },
      { num: 2, den: 1, label: "k=2n" },
      { num: 5, den: 3, label: "k=5n/3" },
      { num: 3, den: 2, label: "k=3n/2" },
      { num: 1, den: 1, label: "k=n" },
      { num: 4, den: 5, label: "k=4n/5" },
      { num: 3, den: 4, label: "k=3n/4" },
      { num: 3, den: 5, label: "k=3n/5" },
      { num: 1, den: 2, label: "k=n/2" },
    ];
    const svgLines = [];
    for (const sl of slopes) {
      const nEnd = Math.min(maxN, (maxK * sl.den) / sl.num);
      if (nEnd < 3) continue;
      const x1 = ox;
      const y1 = oy;
      const x2 = ox + ((nEnd * sl.num) / sl.den) * step;
      const y2 = oy + nEnd * step;
      svgLines.push(`<line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}" stroke="rgba(20,37,56,0.42)" stroke-width="1.35" stroke-dasharray="5 4"/>`);
      svgLines.push(`<rect x="${(x2 - 22).toFixed(1)}" y="${(y2 - 9).toFixed(1)}" width="44" height="15" rx="3" fill="rgba(250,248,244,0.92)" stroke="rgba(20,37,56,0.28)" stroke-width="0.8"/>`);
      svgLines.push(`<text x="${x2.toFixed(1)}" y="${(y2 + 2).toFixed(1)}" text-anchor="middle" font-family="ui-monospace,monospace" font-size="9.5" font-weight="700" fill="#142538">${sl.label}</text>`);
    }
    box.insertAdjacentHTML("beforeend", `<svg class="slope-svg" width="${totalW}" height="${totalH}" viewBox="0 0 ${totalW} ${totalH}">${svgLines.join("")}</svg>`);
  }

  function renderCompareBar(ovCounts) {
    const hasOverlay = mx.selectedTheorems.length > 0;
    if (!hasOverlay) {
      cmpBar.style.display = "none";
      cmpBar.innerHTML = "";
      return;
    }
    cmpBar.style.display = "flex";
    const multi = mx.selectedTheorems.length >= 2;
    const firstTh = state.engine.theoremMap.get(mx.selectedTheorems[0]);
    const activeNames = mx.selectedTheorems
      .map((id, i) => {
        const th = state.engine.theoremMap.get(id);
        const lbl = th ? pick(th, "name", state.lang) : id;
        return multi ? `<span class="hl-tag ${i === 0 ? "hl-a" : "hl-b"}">${i === 0 ? "$A$" : "$B$"} · ${lbl}</span>` : `<span class="hl-tag hl-a">${lbl}</span>`;
      })
      .join(" ");
    const modeBtns = multi
      ? `
        <div class="seg-group" id="mx-cmp-mode">
          <button type="button" class="seg-btn ${mx.compareMode === "venn" ? "active" : ""}" data-mode="venn">${t("matrix.modeVenn")}</button>
          <button type="button" class="seg-btn ${mx.compareMode === "union" ? "active" : ""}" data-mode="union">${t("matrix.modeUnion")}</button>
          <button type="button" class="seg-btn ${mx.compareMode === "intersection" ? "active" : ""}" data-mode="intersection">${t("matrix.modeIntersection")}</button>
          <button type="button" class="seg-btn ${mx.compareMode === "difference" ? "active" : ""}" data-mode="difference">${t("matrix.modeDiff")}</button>
        </div>`
      : "";
    const summaryHtml = !multi
      ? `<span style="color:var(--cmp-a);font-weight:700">${firstTh ? `$|A| = ${ovCounts.hit}$` : `${ovCounts.hit}`}</span>`
      : mx.compareMode === "venn"
      ? `
        <span style="color:var(--cmp-a);font-weight:700">$|A \\setminus B| = ${ovCounts.only_a}$</span>
        <span style="color:var(--cmp-both);font-weight:700">$|A \\cap B| = ${ovCounts.both}$</span>
        <span style="color:var(--cmp-b);font-weight:700">$|B \\setminus A| = ${ovCounts.only_b}$</span>
        <span style="color:var(--ink-2)">$|A \\cup B| = ${ovCounts.hit}$</span>`
      : `<span style="font-weight:700">$${ovCounts.hit}$</span>`;
    cmpBar.innerHTML = `
      <div class="active-hl-left">
        <span class="active-hl-label">${zh ? "高亮:" : "Highlighted:"}</span>
        ${activeNames}
        ${modeBtns}
        ${summaryHtml}
      </div>
      <button type="button" class="quiet-action" id="mx-clear-hl-inline">${escapeHtml(t("matrix.clearSelection"))}</button>
    `;
    renderMath(cmpBar);
    cmpBar.querySelectorAll(".seg-btn").forEach((b) => {
      b.addEventListener("click", () => {
        mx.compareMode = b.dataset.mode;
        syncOverlayInPlace();
      });
    });
    cmpBar.querySelector("#mx-clear-hl-inline")?.addEventListener("click", () => {
      mx.selectedTheorems = [];
      syncOverlayInPlace();
    });
  }

  function syncChipStyles() {
    for (const btn of chipButtons) {
      const idx = mx.selectedTheorems.indexOf(btn.dataset.thId);
      btn.classList.toggle("sel-a", idx === 0);
      btn.classList.toggle("sel-b", idx > 0);
      const pref = btn.querySelector(".th-prefix");
      if (pref) pref.innerHTML = idx === 0 ? "<em>A</em> · " : idx > 0 ? "<em>B</em> · " : "";
    }
  }

  function syncOverlayInPlace() {
    syncChipStyles();
    syncToolbarButtons();
    const hasOverlay = mx.selectedTheorems.length > 0;
    const ovCounts = { only_a: 0, only_b: 0, both: 0, hit: 0 };
    for (let i = 0; i < cellRecords.length; i++) {
      const rec = cellRecords[i];
      const cl = rec.el.classList;
      cl.remove("ov-only_a", "ov-only_b", "ov-both", "ov-hit", "ov-dim");
      if (hasOverlay) {
        const ov = state.engine.evalTheoremOverlay(rec.n, rec.k, mx.selectedTheorems, mx.compareMode);
        if (ov.hit) {
          ovCounts.hit++;
          if (ov.role === "only_a") ovCounts.only_a++;
          else if (ov.role === "only_b") ovCounts.only_b++;
          else if (ov.role === "both") ovCounts.both++;
          cl.add(`ov-${ov.role}`);
        } else {
          cl.add("ov-dim");
        }
      }
    }
    renderCompareBar(ovCounts);
  }

  function syncFilterStatesInPlace(refreshStatus = false) {
    syncToolbarButtons();
    const filterOpts = {
      verifiedOnly: mx.verifiedOnly,
      contributor: mx.contributor,
      tier: mx.tier,
      topology: mx.topology,
    };
    for (let i = 0; i < cellRecords.length; i++) {
      const rec = cellRecords[i];
      const cell = state.engine.classifyCell(rec.n, rec.k, filterOpts);
      rec.el.classList.toggle("dimmed", !cell.matchesFilter);
      if (refreshStatus && rec.status !== cell.status) {
        rec.el.classList.remove(`cell-${rec.status}`);
        rec.el.classList.add(`cell-${cell.status}`);
        rec.status = cell.status;
        const title = `(${rec.n}, ${rec.k}) · ${statusLabel(cell.status)}`;
        rec.el.title = title;
        rec.el.setAttribute("aria-label", title);
      }
    }
  }

  function setSelectedCellEl(n, k) {
    if (selectedEl) selectedEl.classList.remove("selected");
    const rec = cellIndex.get(`${n},${k}`);
    selectedEl = rec ? rec.el : null;
    if (selectedEl) selectedEl.classList.add("selected");
  }

  function rebuildGrid() {
    const prevScrollL = scrollEl ? scrollEl.scrollLeft : 0;
    const prevScrollT = scrollEl ? scrollEl.scrollTop : 0;
    const available = (scrollEl?.clientWidth || 900) - 16;
    const cellPx =
      Math.max(mx.maxN, mx.maxK) >= 80
        ? 20
        : Math.max(mx.maxN, mx.maxK) >= 50
        ? 22
        : Math.max(22, Math.min(28, Math.floor((available + 2) / 32) - 2));
    mx.cellSize = cellPx;
    box.style.setProperty("--cell", `${cellPx}px`);
    const maxN = mx.maxN;
    const maxK = mx.maxK;
    const filterOpts = {
      verifiedOnly: mx.verifiedOnly,
      contributor: mx.contributor,
      tier: mx.tier,
      topology: mx.topology,
    };
    const hasOverlay = mx.selectedTheorems.length > 0;
    const ovCounts = { only_a: 0, only_b: 0, both: 0, hit: 0 };

    const cols = maxK + 2;
    const parts = [];
    parts.push(`<div class="nk-grid" id="nk-grid" style="grid-template-columns: repeat(${cols}, var(--cell));">`);
    parts.push(`<div class="nk-corner">${_cornerLatexHtml}</div>`);
    for (let k = 1; k <= maxK; k++) {
      parts.push(`<div class="nk-col-hdr ${k % 5 === 0 ? "nk-mult5" : ""}">${k}</div>`);
    }
    const addColTip = zh ? "增加 10 列" : "Add 10 columns";
    const addRowTip = zh ? "增加 10 行" : "Add 10 rows";
    parts.push(`<button type="button" class="nk-col-hdr nk-expand-btn" id="mx-add-cols" title="${escapeHtml(addColTip)}" aria-label="${escapeHtml(addColTip)}">+</button>`);

    for (let n = 1; n <= maxN; n++) {
      parts.push(`<div class="nk-row-hdr ${n % 5 === 0 ? "nk-mult5" : ""}">${n}</div>`);
      for (let k = 1; k <= maxK; k++) {
        const cell = state.engine.classifyCell(n, k, filterOpts);
        const ov = hasOverlay ? state.engine.evalTheoremOverlay(n, k, mx.selectedTheorems, mx.compareMode) : { hit: false, role: "none" };
        if (hasOverlay && ov.hit) {
          ovCounts.hit++;
          if (ov.role === "only_a") ovCounts.only_a++;
          if (ov.role === "only_b") ovCounts.only_b++;
          if (ov.role === "both") ovCounts.both++;
        }
        const isSel = mx.selectedCell && mx.selectedCell[0] === n && mx.selectedCell[1] === k;
        let cls = `nk-cell cell-${cell.status}`;
        if (!cell.matchesFilter) cls += " dimmed";
        if (isSel) cls += " selected";
        if (hasOverlay) cls += ov.hit ? ` ov-${ov.role}` : " ov-dim";
        const title = `(${n}, ${k}) · ${statusLabel(cell.status)}`;
        parts.push(
          `<button type="button" class="${cls}" data-n="${n}" data-k="${k}" title="${escapeHtml(title)}" aria-label="${escapeHtml(title)}"></button>`
        );
      }
      parts.push(`<div class="nk-pad-cell" aria-hidden="true"></div>`);
    }
    parts.push(`<button type="button" class="nk-row-hdr nk-expand-btn" id="mx-add-rows" title="${escapeHtml(addRowTip)}" aria-label="${escapeHtml(addRowTip)}">+</button>`);
    parts.push(`</div>`);

    box.innerHTML = parts.join("");
    if (scrollEl) {
      scrollEl.scrollLeft = prevScrollL;
      scrollEl.scrollTop = prevScrollT;
    }

    cellRecords = [];
    cellIndex = new Map();
    selectedEl = null;
    const gridEl = box.firstElementChild;
    for (let child = gridEl.firstElementChild; child; child = child.nextElementSibling) {
      if (child.tagName === "BUTTON" && child.dataset.n) {
        const cn = Number(child.dataset.n);
        const ck = Number(child.dataset.k);
        const stMatch = child.className.match(/cell-([a-z0-9_]+)/);
        const rec = { el: child, n: cn, k: ck, status: stMatch ? stMatch[1] : "unknown" };
        cellRecords.push(rec);
        cellIndex.set(`${cn},${ck}`, rec);
        if (mx.selectedCell && mx.selectedCell[0] === cn && mx.selectedCell[1] === ck) {
          selectedEl = child;
        }
      }
    }

    if (mx.showSlopes) renderSlopeSvg();

    box.querySelector("#mx-add-cols")?.addEventListener("click", () => {
      mx.maxK = Math.min(200, mx.maxK + 10);
      syncPresetSelect();
      updateInlineStats();
      rebuildGrid();
      if (scrollEl) scrollEl.scrollLeft = scrollEl.scrollWidth;
    });
    box.querySelector("#mx-add-rows")?.addEventListener("click", () => {
      mx.maxN = Math.min(200, mx.maxN + 10);
      syncPresetSelect();
      updateInlineStats();
      rebuildGrid();
      if (scrollEl) scrollEl.scrollTop = scrollEl.scrollHeight;
    });

    renderCompareBar(ovCounts);
  }

  function renderInspector() {
    const panel = container.querySelector("#mx-inspector");
    if (!mx.selectedCell) {
      panel.innerHTML = `<p style="color:var(--ink-3);font-size:0.88rem;margin:0">${t("matrix.inspectorEmpty")}</p>`;
      renderMath(panel);
      return;
    }
    const [n, k] = mx.selectedCell;
    const outside = n > mx.maxN || k > mx.maxK;
    const outsideText = zh
      ? `此项超出当前 ${mx.maxN} × ${mx.maxK} 总表的范围. 仍可在这里查看详情.`
      : `This case lies outside the current ${mx.maxN} × ${mx.maxK} table. Its details are shown here.`;
    const cell = state.engine.classifyCell(n, k, { verifiedOnly: mx.verifiedOnly });
    // Keep the whole cell visible. A contributor filter only changes the order.
    const info = { ...cell.info };
    if (mx.contributor !== "all") {
      for (const group of ["constructions", "families", "existence", "impossibility"]) {
        const matches = r => r.contributors.includes(mx.contributor);
        info[group] = [...info[group]].sort((a, b) => Number(matches(b)) - Number(matches(a)));
      }
    }
    const g = gcd(n, k);
    const ratioLatex = n / g === 1 ? `${k / g}` : `\\tfrac{${k / g}}{${n / g}}`;
    const blocks = [];

    if (info.constructions.length > 0) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secConstructions"))} (${info.constructions.length})</div>
          ${info.constructions
            .map((c) => {
              const topoNote = c.topology.simply_connected
                ? ` · ${t("constructions.connSimply")}`
                : c.topology.path_connected
                ? ` · ${t("constructions.connPath")}`
                : "";
              return `
            <div class="mini-record">
              <h4><a class="mini-title-link" href="#/constructions?id=${escapeHtml(c.id)}">${escapeHtml(pick(c, "title", state.lang))}</a></h4>
              ${renderCredits(c)}
              <p class="mini-desc">${pick(c, "principle", state.lang)}</p>
              <div class="mini-meta">${escapeHtml(c.date)} · ${escapeHtml(tierText(c.verification.status))}${escapeHtml(topoNote)}</div>
              <div class="mini-links">
                <a class="quiet-link" href="#/constructions?id=${escapeHtml(c.id)}">${escapeHtml(t("common.inspectGeometry"))} →</a>
                ${renderMiniSources(c, n, k)}
              </div>
            </div>`;
            })
            .join("")}
        </div>`);
    }

    if (info.families.length > 0) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secFamilies"))} (${info.families.length})</div>
          ${info.families
            .map(
              (f) => `
            <div class="mini-record">
              <h4>${pick(f, "name", state.lang)}</h4>
              ${renderCredits(f)}
              <div class="mini-meta">${pick(f, "scope", state.lang)} · ${escapeHtml(tierText(f.tier))}</div>
              <div class="mini-links">
                <button type="button" class="mini-text-btn" data-hl-th="${escapeHtml(f.id)}">${escapeHtml(t("common.highlightInMatrix"))}</button>
                ${renderMiniSources(f, n, k)}
                ${f.parametric_generator ? `<a class="quiet-link" href="#/families?gen=${escapeHtml(f.parametric_generator)}">${escapeHtml(t("common.openInLab"))} →</a>` : ""}
              </div>
            </div>`
            )
            .join("")}
        </div>`);
    }

    if (info.existence.length > 0) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secExistence"))} (${info.existence.length})</div>
          ${info.existence
            .map((e) => {
              return `
            <div class="mini-record">
              <h4>${pick(e, "title", state.lang)}</h4>
              ${renderCredits(e)}
              <p class="mini-desc">${pick(e, "statement", state.lang)}</p>
              <div class="mini-meta">${escapeHtml(e.date)} · ${escapeHtml(tierText(e.level))}</div>
              <div class="mini-links">${renderMiniSources(e, n, k)}</div>
            </div>`;
            })
            .join("")}
        </div>`);
    }

    if (info.impossibility.length > 0) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secImpossibility"))} (${info.impossibility.length})</div>
          ${info.impossibility
            .map((imp) => {
              const scopeTxt =
                imp.scope === "unconditional" && isVerifiedTier(imp.level)
                  ? zh ? "无条件不可分" : "Unconditional"
                  : imp.scope !== "restricted"
                  ? zh ? "待审不可分稿" : "Impossibility draft"
                  : zh ? "受限障碍" : "Restricted";
              return `
            <div class="mini-record">
              <h4>${pick(imp, "title", state.lang)}</h4>
              ${renderCredits(imp)}
              <p class="mini-desc">${pick(imp, "brief", state.lang) || pick(imp, imp.scope === "unconditional" ? "formalization_note" : "restriction", state.lang)}</p>
              <div class="mini-meta">${escapeHtml(imp.date)} · ${escapeHtml(scopeTxt)} · ${escapeHtml(tierText(imp.level))}</div>
              <div class="mini-links">${renderMiniSources(imp, n, k)}</div>
            </div>`;
            })
            .join("")}
        </div>`);
    }

    if (info.openCase) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secOpenCase"))}</div>
          <div class="mini-record">
            <h4>${pick(info.openCase, "status", state.lang)}</h4>
            <p>${pick(info.openCase, "progress", state.lang)}</p>
            <p><strong>${escapeHtml(t("openProblems.colMissing"))}:</strong> ${pick(info.openCase, "missing", state.lang)}</p>
            <div class="mini-record-actions">${renderSourceLinks(info.openCase.sources)}</div>
          </div>
        </div>`);
    }

    if (info.lv0Notes.length > 0) {
      blocks.push(`
        <div class="inspector-block">
          <div class="inspector-block-title">${escapeHtml(t("matrix.secLv0"))}</div>
          ${info.lv0Notes
            .map(
              (r) => `
            <div class="mini-record">
              <div class="tag-row" style="margin-bottom:4px">${tierBadgeHtml("Lv.0")}</div>
              <p>${pick(r, "note", state.lang)}</p>
              <div class="mini-record-actions"><a class="link-pill" href="${escapeHtml(r.url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t("common.inspectGeometry"))} ↗</a></div>
            </div>`
            )
            .join("")}
        </div>`);
    }

    if (n < 3) {
      const degHead =
        n === 2
          ? zh ? `退化情形 · 线段 $${k}$ 等分` : `Degenerate case · Segment in $${k}$ parts`
          : zh ? `退化情形 · $n = 1,\\; k = ${k}$` : `Degenerate case · $n = 1,\\; k = ${k}$`;
      const degDesc =
        n === 2
          ? zh
            ? `线段可平凡地分为 $${k}$ 条等长子线段.`
            : `A line segment divides trivially into $${k}$ equal subsegments.`
          : zh
            ? `退化情形.`
            : `Degenerate case.`;
      panel.innerHTML = `
        <button type="button" class="btn btn-sm back-to-table">↑ ${zh ? "回到总表" : "Back to table"}</button>
        <div class="inspector-head">
          <div>
            <div class="inspector-coord">${degHead}</div>
            <div class="inspector-ratio">$(n, k) = (${n}, ${k}),\\; k/n = ${ratioLatex}$</div>
          </div>
          <span class="inspector-status-pill"><span class="legend-swatch cell-elementary" aria-hidden="true"></span><span>${escapeHtml(statusLabel("elementary"))}</span></span>
        </div>
        <p style="color:var(--ink-2);font-size:0.86rem;line-height:1.65;margin:0">${degDesc}</p>
      `;
      panel.querySelector(".back-to-table").onclick = () =>
        container.querySelector(".nk-cell.selected")?.scrollIntoView({ block: "center", inline: "nearest" });
      renderMath(panel);
      return;
    }

    if (blocks.length === 0) {
      blocks.push(`<p style="color:var(--ink-3);font-size:0.86rem;margin:0">${mx.verifiedOnly ? escapeHtml(zh ? "当前筛选条件下暂无记录." : "No records match this filter.") : t("matrix.openNoRecords")}</p>`);
    }

    panel.innerHTML = `
      <button type="button" class="btn btn-sm back-to-table">↑ ${zh ? "回到总表" : "Back to table"}</button>
      <div class="inspector-head">
        <div>
          <div class="inspector-coord">${zh ? `正 $${n}$ 边形 · $${k}$ 等分` : `Regular $${n}$-gon · $${k}$ parts`}</div>
          <div class="inspector-ratio">$(n, k) = (${n}, ${k}),\\; k/n = ${ratioLatex}$</div>
        </div>
        <span class="inspector-status-pill"><span class="legend-swatch cell-${cell.status}" aria-hidden="true"></span><span>${escapeHtml(statusLabel(cell.status))}</span></span>
      </div>
      ${outside ? `<div class="meta-line">${outsideText}</div>` : ""}
      <a class="join-cell" href="#/participate?lang=${state.lang}&amp;n=${n}&amp;k=${k}">${zh ? "参与这题或查看社区进展" : "Work on this case or view community updates"} →</a>
      ${blocks.join("")}
    `;

    panel.querySelector(".back-to-table").onclick = () =>
      (container.querySelector(".nk-cell.selected") || box).scrollIntoView({ block: "center", inline: "nearest" });
    renderMath(panel);

    panel.querySelectorAll("[data-hl-th]").forEach((btn) => {
      btn.addEventListener("click", () => {
        mx.selectedTheorems = [btn.dataset.hlTh];
        mx.overlayOpen = false;
        overlayDrawer.style.display = "none";
        syncOverlayInPlace();
      });
    });
  }

  presetSel.addEventListener("change", (e) => {
    const [mn, mk] = e.target.value.split(",").map(Number);
    mx.maxN = mn;
    mx.maxK = mk;
    updateInlineStats();
    rebuildGrid();
  });
  container.querySelector("#mx-contributor").addEventListener("change", (e) => {
    mx.contributor = e.target.value;
    if (revealOutsideDrawing(mx)) {
      syncPresetSelect();
      updateInlineStats();
      rebuildGrid();
      selectedEl?.scrollIntoView({ block: "nearest", inline: "nearest" });
    } else {
      syncFilterStatesInPlace(false);
    }
    renderInspector();
    container.querySelector("#mx-inspector").scrollTop = 0;
  });
  container.querySelector("#mx-tier").addEventListener("change", (e) => {
    mx.tier = e.target.value;
    updateInlineStats();
    syncFilterStatesInPlace(false);
  });
  container.querySelector("#mx-topology").addEventListener("change", (e) => {
    mx.topology = e.target.value;
    syncFilterStatesInPlace(false);
  });
  container.querySelector("#mx-verified-btn").addEventListener("click", () => {
    mx.verifiedOnly = !mx.verifiedOnly;
    container.querySelector("#mx-verified-btn").classList.toggle("active", mx.verifiedOnly);
    updateInlineStats();
    syncFilterStatesInPlace(true);
    renderInspector();
  });
  container.querySelector("#mx-slopes-btn").addEventListener("click", () => {
    mx.showSlopes = !mx.showSlopes;
    container.querySelector("#mx-slopes-btn").classList.toggle("active", mx.showSlopes);
    renderSlopeSvg();
  });
  overlayToggleBtn.addEventListener("click", () => {
    mx.overlayOpen = !mx.overlayOpen;
    overlayDrawer.style.display = mx.overlayOpen ? "" : "none";
    if (mx.overlayOpen) ensureChipsMath();
    syncToolbarButtons();
  });
  filtersToggleBtn.addEventListener("click", () => {
    mx.filtersOpen = !mx.filtersOpen;
    filterDrawer.style.display = mx.filtersOpen ? "" : "none";
    syncToolbarButtons();
  });
  chipsBox.addEventListener("click", (e) => {
    const btn = e.target.closest(".th-chip");
    if (!btn) return;
    const id = btn.dataset.thId;
    const idx = mx.selectedTheorems.indexOf(id);
    if (idx >= 0) mx.selectedTheorems.splice(idx, 1);
    else mx.selectedTheorems.push(id);
    syncOverlayInPlace();
  });
  container.querySelector("#mx-clear-th")?.addEventListener("click", () => {
    mx.selectedTheorems = [];
    syncOverlayInPlace();
  });

  box.addEventListener("click", (e) => {
    const btn = e.target.closest("button.nk-cell[data-n]");
    if (!btn) return;
    const cn = Number(btn.dataset.n);
    const ck = Number(btn.dataset.k);
    mx.selectedCell = [cn, ck];
    setSelectedCellEl(cn, ck);
    renderInspector();
    if (matchMedia("(max-width: 1120px)").matches) {
      container.querySelector("#mx-inspector")?.scrollIntoView({ block: "start" });
    }
  });

  box.addEventListener("keydown", (e) => {
    if (!mx.selectedCell) return;
    let [n, k] = mx.selectedCell;
    if (e.key === "ArrowUp") n = Math.max(1, n - 1);
    else if (e.key === "ArrowDown") n = Math.min(mx.maxN, n + 1);
    else if (e.key === "ArrowLeft") k = Math.max(1, k - 1);
    else if (e.key === "ArrowRight") k = Math.min(mx.maxK, k + 1);
    else return;
    e.preventDefault();
    mx.selectedCell = [n, k];
    setSelectedCellEl(n, k);
    if (selectedEl) selectedEl.focus();
    renderInspector();
  });

  updateInlineStats();
  rebuildGrid();
  if (selectedEl?.classList.contains("dimmed")) {
    const match = cellRecords.find((r) => !r.el.classList.contains("dimmed"));
    if (match) {
      mx.selectedCell = [match.n, match.k];
      setSelectedCellEl(match.n, match.k);
    }
  }
  renderInspector();
  if (selectedEl) {
    const rect = selectedEl.getBoundingClientRect();
    const bounds = scrollEl.getBoundingClientRect();
    if (rect.right > bounds.right || rect.bottom > bounds.bottom) {
      scrollEl.scrollLeft = rect.left - bounds.left - scrollEl.clientWidth / 2;
      scrollEl.scrollTop = rect.top - bounds.top - scrollEl.clientHeight / 2;
    }
    if (location.hash.includes("n=") && matchMedia("(max-width: 1120px)").matches) {
      requestAnimationFrame(() => container.querySelector("#mx-inspector")?.scrollIntoView({ block: "start" }));
    }
  }

  return {
    selectTheorem(tid) {
      mx.selectedTheorems = [tid];
      mx.overlayOpen = false;
      overlayDrawer.style.display = "none";
      syncOverlayInPlace();
    },
    selectCell(jn, jk) {
      mx.selectedCell = [jn, jk];
      const needed = Math.max(jn, jk);
      if (needed > mx.maxN || needed > mx.maxK) {
        const size = [30, 50, 80, 100].find((x) => x >= needed) || Math.min(200, needed);
        mx.maxN = Math.max(mx.maxN, size);
        mx.maxK = Math.max(mx.maxK, size);
        syncPresetSelect();
        updateInlineStats();
        rebuildGrid();
      } else {
        setSelectedCellEl(jn, jk);
      }
      renderInspector();
    },
  };
}

/* ==========================================================================
   View 3: Explicit Constructions (Streamlined Viewer & Side-by-Side Catalog)
   ========================================================================== */

function shortTitle(c) {
  return pick(c, "title", state.lang).replace(/^\(\d+, \d+\) · /, "");
}

function renderConstructionsView(root) {
  const cs = state.constructions;
  const all = state.engine.constructions;
  const pairCounts = new Map();
  for (const c of all) {
    const key = `${c.n},${c.k}`;
    pairCounts.set(key, (pairCounts.get(key) || 0) + 1);
  }

  const q = cs.search.trim().toLowerCase().replace(/(\d)[,，\s×x]+(?=\d)/g, "$1,");
  const filtered = all.filter((c) => {
    if (cs.filter === "interactive" && c.viewer.type !== "interactive" && c.viewer.type !== "parametric") return false;
    if (cs.filter === "connected" && !(c.topology.connected || c.topology.path_connected)) return false;
    if (cs.filter === "multi" && (pairCounts.get(`${c.n},${c.k}`) || 0) < 2) return false;
    if (q) {
      const hay = `${c.n} ${c.k} (${c.n},${c.k}) ${c.title_en} ${c.title_zh} ${contributorSearchText(c)}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  if (filtered.length > 0 && !filtered.some((c) => c.id === cs.selectedId)) {
    cs.selectedId = filtered[0].id;
  }

  const groups = new Map();
  const sorted = [...filtered].sort((a, b) => a.n - b.n || a.k - b.k);
  for (const c of sorted) {
    const key = `${c.n},${c.k}`;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(c);
  }

  const filterChips = [
    ["all", t("constructions.filterAll")],
    ["interactive", t("constructions.filterInteractive")],
    ["multi", t("constructions.filterMulti")],
    ["connected", t("constructions.filterConnected")],
  ];

  root.innerHTML = `
    <div class="page-header compact-header">
      <h1>${escapeHtml(t("constructions.title"))}</h1>
    </div>

    <div class="filter-strip">
      <input type="search" class="search-input" id="c-search" placeholder="${escapeHtml(t("constructions.searchPlaceholder"))}" value="${escapeHtml(cs.search)}">
      ${filterChips
        .map(
          ([fid, label]) =>
            `<button type="button" class="toggle-chip ${cs.filter === fid ? "active" : ""}" data-c-filter="${fid}">${escapeHtml(label)}</button>`
        )
        .join("")}
    </div>

    ${sorted.length ? `<select id="c-mobile" class="slim-select" aria-label="${escapeHtml(t("constructions.title"))}">
      ${sorted.map(c => `<option value="${c.id}" ${c.id === cs.selectedId ? "selected" : ""}>(${c.n}, ${c.k}) · ${escapeHtml([shortTitle(c), resultCredit(c)].filter(Boolean).join(" · "))}</option>`).join("")}
    </select>` : ""}
    <div class="constructions-layout">
      <div class="construction-list" id="c-list">
        ${Array.from(groups.entries())
          .map(([key, items]) => {
            const [gn, gk] = key.split(",");
            return `
              <div>
                <div class="nk-group-label">
                  <span>$(${gn}, ${gk})$</span>
                  <span>${items.length > 1 ? `${items.length} ${state.lang === "zh" ? "个方案" : "solutions"}` : ""}</span>
                </div>
                <div style="display:flex;flex-direction:column;gap:6px;margin-top:6px">
                  ${items
                    .map(
                      (c) => `
                    <button type="button" class="c-item ${c.id === cs.selectedId ? "active" : ""}" data-cid="${escapeHtml(c.id)}">
                      <div class="c-item-title">${escapeHtml(shortTitle(c))}</div>
                      <div class="c-item-meta">${escapeHtml(resultMeta(c))}</div>
                    </button>`
                    )
                    .join("")}
                </div>
              </div>`;
          })
          .join("") || `<div class="card">${state.lang === "zh" ? "没有匹配的构造." : "No matching constructions."}</div>`}
      </div>

      <section class="viewer-panel" id="c-detail"></section>
    </div>
  `;

  document.getElementById("c-mobile")?.addEventListener("change", (e) => {
    cs.selectedId = e.target.value;
    if (!getSyncPartnerId(cs.selectedId)) cs.compareSync = false;
    renderConstructionDetail();
  });
  document.getElementById("c-search").addEventListener("input", (e) => {
    if (e.isComposing) return;
    cs.search = e.target.value;
    const cursor = e.target.selectionStart;
    renderConstructionsView(root);
    const input = document.getElementById("c-search");
    input.focus({ preventScroll: true });
    input.setSelectionRange(cursor, cursor);
  });
  root.querySelectorAll("[data-c-filter]").forEach((btn) => {
    btn.addEventListener("click", () => {
      cs.filter = btn.dataset.cFilter;
      renderConstructionsView(root);
    });
  });
  document.getElementById("c-list").addEventListener("click", (e) => {
    const item = e.target.closest(".c-item");
    if (!item) return;
    cs.selectedId = item.dataset.cid;
    if (!getSyncPartnerId(cs.selectedId)) cs.compareSync = false;
    document.querySelectorAll(".c-item").forEach((el) => el.classList.toggle("active", el.dataset.cid === cs.selectedId));
    renderConstructionDetail();
  });

  renderMath(document.getElementById("c-list"));
  if (sorted.length) renderConstructionDetail();
  else cleanupViewer();
}

function renderMinimalMotionBar() {
  return `
    <div class="viewer-bar">
      <div class="motion-row motion-row-top">
        <div class="seg-group" id="mot-mode-group" role="tablist">
          <button type="button" class="seg-btn active" data-view-mode="full">${escapeHtml(t("common.modeFull"))}</button>
          <button type="button" class="seg-btn" data-view-mode="single">${escapeHtml(t("common.modeSingle"))}</button>
          <button type="button" class="seg-btn" data-view-mode="ensemble">${escapeHtml(t("common.modeEnsemble"))}</button>
          <button type="button" class="seg-btn" data-view-mode="pair">${escapeHtml(t("common.modePair"))}</button>
        </div>
        <div class="motion-row-utils">
          <div class="seg-group" id="mot-palette-wrap" style="display:none"></div>
          <button type="button" class="btn btn-sm" id="btn-dl-svg">${escapeHtml(t("common.downloadSvg"))}</button>
        </div>
      </div>

      <div class="motion-row motion-row-ctx" id="mot-ctx-row">
        <span class="viewer-hint-text" id="mot-full-hint">${escapeHtml(t("common.clickHint"))}</span>

        <div class="single-part-wrap" id="mot-single-wrap" style="display:none">
          <span class="ctx-label">${escapeHtml(t("common.partLabel"))}</span>
          <button type="button" class="btn btn-sm step-btn" id="mot-part-prev" aria-label="Previous part">◀</button>
          <select id="mot-single-part" aria-label="Selected part"></select>
          <button type="button" class="btn btn-sm step-btn" id="mot-part-next" aria-label="Next part">▶</button>
          <label class="inline-check" id="chk-comp-wrap" style="display:none">
            <input type="checkbox" id="chk-comp-color">
            <span>${escapeHtml(t("common.colorByComp"))}</span>
          </label>
        </div>

        <div class="play-scrub-wrap" id="mot-play-wrap" style="display:none">
          <button type="button" class="btn btn-sm btn-primary" id="mot-play">${escapeHtml(t("common.playMotion"))}</button>
          <input type="range" class="motion-slider" id="mot-slider" min="0" max="1000" value="0" aria-label="Animation progress">
          <span class="pair-select-group" id="mot-pair-wrap" style="display:none">
            <select id="mot-src" aria-label="Source part"></select>
            <span>→</span>
            <select id="mot-dst" aria-label="Target part"></select>
          </span>
        </div>
      </div>

      <div class="viewer-subline" id="mot-subline" style="display:none">
        <span id="mot-formula-line"></span>
      </div>
    </div>`;
}

async function renderConstructionDetail() {
  cleanupViewer();
  const detail = document.getElementById("c-detail");
  const c = state.engine.constructionMap.get(state.constructions.selectedId);
  if (!detail || !c) return;
  const mobile = document.getElementById("c-mobile");
  if (mobile) mobile.value = c.id;
  const list = document.getElementById("c-list");
  const chosen = list?.querySelector(".c-item.active");
  if (chosen && list && (chosen.offsetTop < list.scrollTop || chosen.offsetTop + chosen.offsetHeight > list.scrollTop + list.clientHeight)) {
    list.scrollTop = chosen.offsetTop - 24;
  }

  const siblings = (state.engine.constructionsByCell.get(`${c.n},${c.k}`) || []).filter((s) => s.id !== c.id);
  const partnerId = getSyncPartnerId(c.id);
  const partner = partnerId ? state.engine.constructionMap.get(partnerId) : null;
  if (!partner) state.constructions.compareSync = false;
  const isCompare = Boolean(partner && state.constructions.compareSync);

  const topo = c.topology;
  const connLabel = topo.simply_connected
    ? t("constructions.connSimply")
    : topo.path_connected
    ? t("constructions.connPath")
    : t("constructions.connDisc");
  const orientLabel = topo.orientation_preserving ? t("constructions.orientDirect") : t("constructions.orientRefl");

  const isInteractive = c.viewer.type === "interactive" || c.viewer.type === "parametric";
  const isStaticMedia = c.viewer.type === "svg" || c.viewer.type === "image";

  let stageHtml = "";
  if (isCompare && isInteractive) {
    const pTopo = partner.topology;
    const compareMeta = (record, connection) => {
      const count = record.topology.edge_components;
      const suffix = count == null ? "" : ` · ${t("constructions.edgeComp")} ${count}`;
      return escapeHtml(resultMeta(record, connection) + suffix);
    };
    const pConnLabel = pTopo.simply_connected
      ? t("constructions.connSimply")
      : pTopo.path_connected
      ? t("constructions.connPath")
      : t("constructions.connDisc");
    stageHtml = `
      <div class="sync-compare-banner">
        <span>${escapeHtml(t("common.compareSyncNote"))}</span>
      </div>
      <div class="sync-compare-grid">
        <div class="sync-pane">
          <div class="sync-pane-head">
            <div>
              <strong>${escapeHtml(shortTitle(c))}</strong>
              <span class="sync-pane-meta">${compareMeta(c, connLabel)}</span>
            </div>
          </div>
          <div class="sync-canvas-box">
            <canvas id="detail-canvas" aria-label="${escapeHtml(pick(c, "title", state.lang))}"></canvas>
          </div>
        </div>
        <div class="sync-pane">
          <div class="sync-pane-head">
            <div>
              <strong>${escapeHtml(shortTitle(partner))}</strong>
              <span class="sync-pane-meta">${compareMeta(partner, pConnLabel)}</span>
            </div>
            <button type="button" class="mini-text-btn" data-switch-cid="${escapeHtml(partner.id)}">${state.lang === "zh" ? "切为主览" : "Focus"} →</button>
          </div>
          <div class="sync-canvas-box">
            <canvas id="detail-canvas-partner" aria-label="${escapeHtml(pick(partner, "title", state.lang))}"></canvas>
          </div>
        </div>
      </div>
      ${renderMinimalMotionBar()}`;
  } else if (isInteractive) {
    stageHtml = `
      <div class="viewer-stage-box">
        <canvas id="detail-canvas" aria-label="${escapeHtml(pick(c, "title", state.lang))}"></canvas>
      </div>
      ${renderMinimalMotionBar()}`;
  } else if (isStaticMedia) {
    const fullHref = c.viewer.original_url || c.viewer.file;
    const imageLabel = /\.svg(?:[?#]|$)/i.test(fullHref) ? "common.openOriginalSvg" : "common.openFullImage";
    stageHtml = `
      <div class="viewer-stage-box">
        <img src="${escapeHtml(c.viewer.file)}" alt="${escapeHtml(pick(c, "title", state.lang))}">
      </div>
      <div class="viewer-bar" style="flex-direction:row;justify-content:flex-end">
        <a class="link-pill" href="${escapeHtml(fullHref)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t(imageLabel))} ↗</a>
      </div>`;
  } else {
    stageHtml = `
      <div class="external-card-stage">
        <p>${escapeHtml(t("common.externalNotice"))}</p>
        <div class="tag-row" style="justify-content:center">
          ${c.viewer.external_svg_url ? `<a class="btn btn-sm btn-primary" href="${escapeHtml(c.viewer.external_svg_url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t("common.openOriginalSvg"))} ↗</a>` : ""}
          ${c.viewer.external_demo_url ? `<a class="btn btn-sm" href="${escapeHtml(c.viewer.external_demo_url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t("common.openOriginalDemo"))} ↗</a>` : ""}
          ${c.viewer.external_cert_url ? `<a class="btn btn-sm" href="${escapeHtml(c.viewer.external_cert_url)}" target="_blank" rel="noopener noreferrer">${escapeHtml(t("common.openOriginalCert"))} ↗</a>` : ""}
        </div>
      </div>`;
  }

  detail.innerHTML = `
    <div class="card" style="display:flex;flex-direction:column;gap:14px">
      <div class="theorem-card-head">
        <div>
          <div class="tag-row" style="margin-bottom:6px">
            <span class="badge badge-neutral">$(${c.n}, ${c.k})$</span>
            ${tierBadgeHtml(c.verification.status)}
            <span class="badge ${topo.simply_connected || topo.path_connected ? "badge-connected" : "badge-neutral"}">${escapeHtml(connLabel)}</span>
            <span class="badge badge-neutral">${escapeHtml(orientLabel)}</span>
          </div>
          <h2 style="font-size:1.35rem">${escapeHtml(shortTitle(c))}</h2>
          <div class="result-caption">${renderCredits(c)}<span class="meta-line">${escapeHtml(c.date)}</span></div>
        </div>
        <div class="tag-row">
          ${partner ? `<button type="button" class="btn btn-sm ${isCompare ? "btn-primary" : ""}" id="btn-toggle-sync">${escapeHtml(isCompare ? t("common.compareExitBtn") : t("common.compareSyncBtn"))}</button>` : ""}
          ${Math.max(c.n, c.k) <= 200 ? `<a class="link-pill" href="#/table?n=${c.n}&k=${c.k}">${escapeHtml(t("common.highlightInMatrix"))} →</a>` : ""}
        </div>
      </div>

      ${stageHtml}

      ${siblings.length > 0 ? `
        <div class="siblings-bar">
          <span>${escapeHtml(t("constructions.siblingsNote"))} $(${c.n}, ${c.k})$:</span>
          ${siblings
            .map(
              (s) =>
                `<button type="button" class="link-pill" data-switch-cid="${escapeHtml(s.id)}">${escapeHtml(shortTitle(s))}</button>`
            )
            .join("")}
        </div>` : ""}

      <div class="specs-strip">
        <span><strong>${escapeHtml(t("constructions.closedComp"))}:</strong> ${topo.closed_components ?? "—"}</span>
        <span><strong>${escapeHtml(t("constructions.edgeComp"))}:</strong> ${topo.edge_components ?? "—"}</span>
        <span><strong>${escapeHtml(t("constructions.rawCells"))}:</strong> ${topo.raw_cells ?? "—"}</span>
        ${topo.boundary_corners != null ? `
          <span><strong>${escapeHtml(t("constructions.boundaryCorners"))}</strong> ${topo.boundary_corners}</span>
          <span><strong>${escapeHtml(t("constructions.cornerLocations"))}</strong> ${topo.corner_locations}</span>
          <a class="quiet-link" href="#/open-problems?id=op-corner-count">${escapeHtml(t("constructions.cornerRule"))} →</a>
        ` : `<span><strong>${escapeHtml(t("constructions.vertices"))}:</strong> ${topo.vertices ?? "—"}</span>`}
        ${c.verification.algebraic_field ? `<span><strong>${escapeHtml(t("constructions.field"))}:</strong> ${c.verification.algebraic_field}</span>` : ""}
      </div>

      <dl class="clean-dl">
        <dt>${escapeHtml(t("constructions.principle"))}</dt>
        <dd>
          ${pick(c, "principle", state.lang)}
          ${c.motions_latex ? `<div class="formula-box">$$${c.motions_latex}$$</div>` : ""}
        </dd>
        <dt>${escapeHtml(t("constructions.verification"))}</dt>
        <dd>${pick(c.verification, "details", state.lang)}</dd>
        <dt>${escapeHtml(t("constructions.sources"))}</dt>
        <dd>
          <div class="tag-row">${renderSourceLinks(c.sources)}</div>
          ${pick(c, "license_note", state.lang) ? `<div class="meta-line" style="margin-top:6px">${escapeHtml(pick(c, "license_note", state.lang))}</div>` : ""}
        </dd>
      </dl>
    </div>
  `;

  const variant = c.related_media;
  if (variant) {
    const query = new URLSearchParams(location.hash.split("?")[1]);
    const first = query.get("figure") === variant.id;
    detail.insertAdjacentHTML(first ? "afterbegin" : "beforeend", `
      <figure class="card" style="display:grid;gap:12px;margin:0;min-width:0">
        <h2 style="font-size:1.35rem">${escapeHtml(pick(variant, "title", state.lang))}</h2>
        <a class="viewer-stage-box" href="${escapeHtml(variant.still)}" target="_blank" rel="noopener noreferrer">
          <picture>
            <source media="(prefers-reduced-motion: reduce)" srcset="${escapeHtml(variant.still)}">
            <img src="${escapeHtml(variant.animation)}" loading="lazy" alt="${escapeHtml(pick(variant, "alt", state.lang))}">
          </picture>
        </a>
        <figcaption>${escapeHtml(pick(variant, "description", state.lang))}</figcaption>
        <div class="tag-row">${renderSourceLinks(variant.sources)}</div>
      </figure>
    `);
  }

  renderMath(detail);

  detail.querySelectorAll("[data-switch-cid]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.constructions.selectedId = btn.dataset.switchCid;
      if (!getSyncPartnerId(state.constructions.selectedId)) state.constructions.compareSync = false;
      document.querySelectorAll(".c-item").forEach((el) => el.classList.toggle("active", el.dataset.cid === state.constructions.selectedId));
      renderConstructionDetail();
    });
  });

  const toggleSync = () => {
    state.constructions.compareSync = !state.constructions.compareSync;
    renderConstructionDetail();
  };
  document.getElementById("btn-toggle-sync")?.addEventListener("click", toggleSync);
  document.getElementById("btn-toggle-sync-inline")?.addEventListener("click", toggleSync);

  if (isInteractive) {
    let geom;
    if (c.viewer.type === "interactive") {
      geom = await loadGeometry(c.viewer.file, c.viewer.sub_id || null);
    } else if (c.viewer.type === "parametric") {
      const p = c.viewer.param_preset;
      geom = p.generator === "triple_even" ? genTripleEven(p.n) : genHexTs2(p.s, p.t || 1);
    }
    if (state.constructions.selectedId !== c.id) return;

    if (isCompare && partner && partner.viewer.type === "interactive") {
      const partnerGeom = await loadGeometry(partner.viewer.file, partner.viewer.sub_id || null);
      if (state.constructions.selectedId !== c.id || !state.constructions.compareSync) return;
      mountInteractiveStudio(geom, "detail-canvas", c.id, {
        partnerGeom,
        partnerCanvasId: "detail-canvas-partner",
      });
    } else {
      mountInteractiveStudio(geom, "detail-canvas", c.id);
    }
  }
}

function mountInteractiveStudio(geom, canvasId, downloadStem, extra = {}) {
  const canvas = document.getElementById(canvasId);
  if (!canvas) return null;

  state.studioAbort = new AbortController();
  const sig = { signal: state.studioAbort.signal };

  const modeGroup = document.getElementById("mot-mode-group");
  const fullHint = document.getElementById("mot-full-hint");
  const singleWrap = document.getElementById("mot-single-wrap");
  const singleSel = document.getElementById("mot-single-part");
  const prevBtn = document.getElementById("mot-part-prev");
  const nextBtn = document.getElementById("mot-part-next");
  const playWrap = document.getElementById("mot-play-wrap");
  const playBtn = document.getElementById("mot-play");
  const slider = document.getElementById("mot-slider");
  const pairWrap = document.getElementById("mot-pair-wrap");
  const srcSel = document.getElementById("mot-src");
  const dstSel = document.getElementById("mot-dst");
  const subline = document.getElementById("mot-subline");
  const formulaLine = document.getElementById("mot-formula-line");
  const compChk = document.getElementById("chk-comp-color");
  const compWrap = document.getElementById("chk-comp-wrap");
  const paletteWrap = document.getElementById("mot-palette-wrap");

  let curGeom = geom;
  let curStem = downloadStem;
  let optsPopulated = false;
  let syncingPartner = false;
  let lastStage = null;

  const partnerCanvas = extra.partnerCanvasId ? document.getElementById(extra.partnerCanvasId) : null;
  let partnerViewer = null;

  function syncPartSelects(idx) {
    if (singleSel && idx !== null && idx < singleSel.options.length) {
      singleSel.value = String(idx);
    }
    if (idx !== null && srcSel && curGeom) {
      ensurePartOptions();
      if (idx < srcSel.options.length) srcSel.value = String(idx);
      const k = curGeom.motions.length;
      const nxt = (idx + 1) % k;
      if (dstSel && Number(dstSel.value) === idx && nxt < dstSel.options.length) {
        dstSel.value = String(nxt);
      }
    }
  }

  function updatePairReadout(s, d) {
    if (!formulaLine || !curGeom || !curGeom.motions[s] || !curGeom.motions[d]) return;
    const relDesc = formatRelIsometry(curGeom.motions[s], curGeom.motions[d], state.lang);
    const md = curGeom.motions[d];
    const formulaHtml = md.formula ? ` <span class="sep-dot">·</span> ${renderLatexInline(md.formula)}` : "";
    formulaLine.innerHTML = `<strong>${escapeHtml(t("common.relIsometry"))} (#${s + 1} → #${d + 1}):</strong> ${relDesc}${formulaHtml}`;
    renderMath(formulaLine);
  }

  function updateStageReadout(stage) {
    lastStage = stage;
    if (viewer.viewMode !== "ensemble") return;
    if (!subline || !formulaLine) return;
    const lbl = stage ? (state.lang === "zh" ? stage.label_zh : stage.label_en) : "";
    if (lbl) {
      subline.style.display = "flex";
      formulaLine.textContent = lbl;
    } else {
      subline.style.display = "none";
      formulaLine.textContent = "";
    }
  }

  const viewer = new DissectionViewer(canvas, {
    compact: Boolean(partnerCanvas),
    onSelectPart: (idx) => {
      if (partnerViewer && !syncingPartner) {
        syncingPartner = true;
        partnerViewer.selectPart(idx);
        syncingPartner = false;
      }
      syncPartSelects(idx);
      syncModeUI();
    },
    onAnimProgress: (u, s, d) => {
      if (slider) slider.value = String(Math.round(u * 1000));
      if (partnerViewer) {
        if (viewer.viewMode === "pair") {
          partnerViewer.setMotionState(s, d, u);
        } else if (viewer.viewMode === "ensemble") {
          partnerViewer.setEnsembleProgress(u);
        }
      }
      if (viewer.viewMode === "pair") {
        if (srcSel && s < srcSel.options.length) srcSel.value = String(s);
        if (dstSel && d < dstSel.options.length) dstSel.value = String(d);
        updatePairReadout(s, d);
      }
      if (!viewer.animPlaying && playBtn) playBtn.textContent = t("common.playMotion");
    },
    onStageChange: (stage) => {
      updateStageReadout(stage);
    },
  });

  if (partnerCanvas && extra.partnerGeom) {
    partnerViewer = new DissectionViewer(partnerCanvas, {
      compact: true,
      onSelectPart: (idx) => {
        if (!syncingPartner) {
          syncingPartner = true;
          viewer.selectPart(idx);
          syncingPartner = false;
          syncPartSelects(idx);
          syncModeUI();
        }
      },
    });
  }

  state.activeViewer = viewer;
  state.activeViewers = partnerViewer ? [viewer, partnerViewer] : [viewer];

  function ensurePartOptions() {
    if (optsPopulated || !curGeom) return;
    const k = curGeom.motions.length;
    const cap = Math.min(k, 200);
    const opts = Array.from({ length: cap }, (_, i) => `<option value="${i}">#${i + 1}</option>`).join("");
    if (singleSel) singleSel.innerHTML = opts;
    if (srcSel) srcSel.innerHTML = opts;
    if (dstSel) dstSel.innerHTML = opts;
    const seed = viewer.getDefaultSeed();
    if (singleSel && seed < cap) singleSel.value = String(seed);
    if (srcSel && viewer.animSrc < cap) srcSel.value = String(viewer.animSrc);
    if (dstSel && viewer.animDst < cap) dstSel.value = String(viewer.animDst);
    optsPopulated = true;
  }

  function renderPaletteSwitcher() {
    if (!paletteWrap || !curGeom) return;
    const options = getPaletteOptions(curGeom);
    if (!options || options.length < 2) {
      paletteWrap.style.display = "none";
      paletteWrap.innerHTML = "";
      return;
    }
    paletteWrap.style.display = "inline-flex";
    paletteWrap.innerHTML = options
      .map(
        (opt) =>
          `<button type="button" class="seg-btn ${viewer.paletteKey === opt.key ? "active" : ""}" data-pal-key="${escapeHtml(opt.key)}">${escapeHtml(state.lang === "zh" ? opt.label_zh : opt.label_en)}</button>`
      )
      .join("");
  }

  function syncModeUI() {
    const mode = viewer.viewMode;
    modeGroup?.querySelectorAll("[data-view-mode]").forEach((b) => {
      b.classList.toggle("active", b.dataset.viewMode === mode);
    });
    if (fullHint) fullHint.style.display = mode === "full" ? "inline" : "none";
    if (singleWrap) singleWrap.style.display = mode === "single" ? "inline-flex" : "none";
    if (playWrap) playWrap.style.display = mode === "ensemble" || mode === "pair" ? "flex" : "none";
    if (pairWrap) pairWrap.style.display = mode === "pair" ? "inline-flex" : "none";

    if (mode === "single") {
      ensurePartOptions();
      if (singleSel && viewer.selectedPart !== null && viewer.selectedPart < singleSel.options.length) {
        singleSel.value = String(viewer.selectedPart);
      }
      if (subline) subline.style.display = "none";
    } else if (mode === "pair") {
      ensurePartOptions();
      if (subline) subline.style.display = "flex";
      updatePairReadout(viewer.animSrc, viewer.animDst);
    } else if (mode === "ensemble") {
      updateStageReadout(lastStage);
    } else {
      if (subline) subline.style.display = "none";
    }
  }

  function loadGeom(nextGeom, nextStem) {
    curGeom = nextGeom;
    curStem = nextStem;
    optsPopulated = false;
    lastStage = null;
    if (compChk) compChk.checked = false;
    if (compWrap) {
      const hasMultiComp = Array.isArray(nextGeom.closed_comp) && new Set(nextGeom.closed_comp).size > 1;
      compWrap.style.display = hasMultiComp ? "inline-flex" : "none";
    }
    if (slider) slider.value = "0";
    if (playBtn) playBtn.textContent = t("common.playMotion");
    viewer.setGeometry(nextGeom);
    if (partnerViewer && extra.partnerGeom) partnerViewer.setGeometry(extra.partnerGeom);
    renderPaletteSwitcher();
    syncModeUI();
  }

  loadGeom(geom, downloadStem);

  modeGroup?.addEventListener("click", (e) => {
    const btn = e.target.closest("[data-view-mode]");
    if (!btn) return;
    const mode = btn.dataset.viewMode;
    lastStage = null;
    if (mode === "ensemble") {
      viewer.setViewMode("ensemble");
      if (partnerViewer) partnerViewer.setViewMode("ensemble");
      if (slider) slider.value = "0";
      viewer.playEnsemble(true);
      if (playBtn) playBtn.textContent = t("common.stopAnim");
    } else if (mode === "pair") {
      ensurePartOptions();
      const s = Number(srcSel?.value ?? viewer.animSrc);
      const d = Number(dstSel?.value ?? viewer.animDst);
      viewer.setMotionState(s, d, 0);
      if (partnerViewer) partnerViewer.setMotionState(s, d, 0);
      if (slider) slider.value = "0";
      if (playBtn) playBtn.textContent = t("common.playMotion");
    } else if (mode === "single") {
      ensurePartOptions();
      const partIdx = viewer.selectedPart ?? viewer.getDefaultSeed();
      viewer.selectPart(partIdx);
      if (partnerViewer) partnerViewer.selectPart(partIdx);
      if (playBtn) playBtn.textContent = t("common.playMotion");
    } else {
      viewer.setViewMode("full");
      if (partnerViewer) partnerViewer.setViewMode("full");
      if (slider) slider.value = "0";
      if (playBtn) playBtn.textContent = t("common.playMotion");
    }
    syncModeUI();
  }, sig);

  paletteWrap?.addEventListener("click", (e) => {
    const btn = e.target.closest("[data-pal-key]");
    if (!btn) return;
    const key = btn.dataset.palKey;
    viewer.setPaletteKey(key);
    if (partnerViewer) partnerViewer.setPaletteKey(key);
    renderPaletteSwitcher();
  }, sig);

  const stepSinglePart = (delta) => {
    if (!curGeom) return;
    ensurePartOptions();
    const k = Math.min(curGeom.motions.length, 200);
    const cur = viewer.selectedPart ?? viewer.getDefaultSeed();
    const nxt = (cur + delta + k) % k;
    viewer.selectPart(nxt);
    if (partnerViewer) partnerViewer.selectPart(nxt);
    if (singleSel) singleSel.value = String(nxt);
  };
  prevBtn?.addEventListener("click", () => stepSinglePart(-1), sig);
  nextBtn?.addEventListener("click", () => stepSinglePart(1), sig);
  singleSel?.addEventListener("change", () => {
    const idx = Number(singleSel.value);
    viewer.selectPart(idx);
    if (partnerViewer) partnerViewer.selectPart(idx);
  }, sig);

  if (srcSel && dstSel) {
    const onPairChange = () => {
      const s = Number(srcSel.value);
      const d = Number(dstSel.value);
      const u = Number(slider?.value || 0) / 1000;
      viewer.setMotionState(s, d, u);
      if (partnerViewer) partnerViewer.setMotionState(s, d, u);
      updatePairReadout(s, d);
    };
    srcSel.addEventListener("change", onPairChange, sig);
    dstSel.addEventListener("change", onPairChange, sig);
  }

  slider?.addEventListener("input", () => {
    viewer.stopAnimation();
    if (playBtn) playBtn.textContent = t("common.playMotion");
    const u = Number(slider.value) / 1000;
    if (viewer.viewMode === "pair") {
      ensurePartOptions();
      const s = Number(srcSel.value), d = Number(dstSel.value);
      viewer.setMotionState(s, d, u);
      if (partnerViewer) partnerViewer.setMotionState(s, d, u);
    } else {
      viewer.setEnsembleProgress(u);
      if (partnerViewer) partnerViewer.setEnsembleProgress(u);
    }
  }, sig);

  playBtn?.addEventListener("click", () => {
    if (viewer.animPlaying) {
      viewer.stopAnimation();
      playBtn.textContent = t("common.playMotion");
    } else {
      playBtn.textContent = t("common.stopAnim");
      if (viewer.viewMode === "pair") {
        ensurePartOptions();
        viewer.playMotion(Number(srcSel.value), Number(dstSel.value), false);
      } else {
        viewer.playEnsemble(true);
      }
    }
  }, sig);

  compChk?.addEventListener("change", (e) => {
    viewer.setColorByComponent(e.target.checked);
    if (partnerViewer) partnerViewer.setColorByComponent(e.target.checked);
  }, sig);

  document.getElementById("btn-dl-svg")?.addEventListener("click", () => {
    const svg = viewer.exportSVG();
    const blob = new Blob([svg], { type: "image/svg+xml;charset=utf-8" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `${curStem}.svg`;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }, sig);

  return { updateGeometry: loadGeom, viewer, partnerViewer };
}

/* ==========================================================================
   View 4: Infinite Families & Live Parametric Generator
   ========================================================================== */

function renderFamiliesView(root) {
  const lab = state.lab;
  const activeGen = PARAMETRIC_CATALOG.find((g) => g.id === lab.generatorId) || PARAMETRIC_CATALOG[0];

  const categories = [
    ["elementary", t("families.catElementary")],
    ["constructive", t("families.catConstructive")],
    ["existence", t("families.catExistence")],
    ["structural", t("families.catStructural")],
  ];

  root.innerHTML = `
    <div class="page-header compact-header">
      <h1>${escapeHtml(t("families.title"))}</h1>
    </div>

    <section class="card" style="margin-bottom:24px">
      <div class="theorem-card-head" style="margin-bottom:14px">
        <h2 style="font-size:1.18rem">${escapeHtml(t("families.labTitle"))}</h2>
        <a class="link-pill" id="lab-hl-link" href="#/table?theorem=${escapeHtml(activeGen.familyId)}">${escapeHtml(t("common.highlightInMatrix"))} →</a>
      </div>
      <div class="lab-grid">
        <div class="lab-controls">
          <div class="param-control">
            <select id="lab-gen-select" aria-label="Parametric family" class="slim-select" style="width:100%">
              ${PARAMETRIC_CATALOG.map(
                (g) => `<option value="${escapeHtml(g.id)}" ${g.id === activeGen.id ? "selected" : ""}>${escapeHtml(pick(g, "name", state.lang))}</option>`
              ).join("")}
            </select>
          </div>
          ${renderCredits(state.engine.familyMap.get(activeGen.familyId))}
          <div id="lab-param-inputs" style="display:flex;flex-direction:column;gap:12px"></div>
          <div class="specs-strip" id="lab-readout" style="flex-direction:column;align-items:flex-start;gap:4px"></div>
        </div>

        <div class="viewer-panel">
          <div class="viewer-stage-box">
            <canvas id="lab-canvas" aria-label="Live parametric dissection"></canvas>
          </div>
          ${renderMinimalMotionBar(true)}
        </div>
      </div>
    </section>

    <details class="relation-map-wrap">
      <summary>${escapeHtml(t("families.relTitle"))}</summary>
      ${buildRelationshipSvg()}
    </details>

    ${categories
      .map(([catKey, catTitle]) => {
        const list = state.engine.families.filter((f) => f.category === catKey);
        if (!list.length) return "";
        return `
          <section style="margin-bottom:28px">
            <h2 class="section-title">${escapeHtml(catTitle)}</h2>
            <div class="cards-grid-2">
              ${list.map((f) => renderFamilyCard(f)).join("")}
            </div>
          </section>`;
      })
      .join("")}
  `;

  renderMath(root);

  document.getElementById("lab-gen-select").addEventListener("change", (e) => {
    lab.generatorId = e.target.value;
    renderFamiliesView(root);
  });

  root.querySelectorAll("[data-open-gen]").forEach((btn) => {
    btn.addEventListener("click", () => {
      lab.generatorId = btn.dataset.openGen;
      renderFamiliesView(root);
      window.scrollTo({ top: 0, behavior: "smooth" });
    });
  });

  mountLabGenerator(activeGen);
}

function buildRelationshipSvg() {
  const zh = state.lang === "zh";
  return `
    <svg viewBox="0 0 980 320" width="100%" style="max-width:980px;display:block;margin:0 auto" aria-label="Family relationship diagram">
      <defs>
        <marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="#4b5b6b"/>
        </marker>
      </defs>
      <rect x="14" y="18" width="185" height="58" rx="8" fill="#d7e8f7" stroke="#8ebae0"/>
      <text x="106" y="42" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">Laczkovich (1990)</text>
      <text x="106" y="60" text-anchor="middle" font-size="10.5" fill="#3f5163">${zh ? "化圆为方 · 匹配偏差" : "Circle Squaring · Matching"}</text>

      <line x1="199" y1="47" x2="245" y2="47" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="249" y="18" width="195" height="58" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="346" y="42" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "任意正多边形四等分" : "Universal Four-Part Theorem"}</text>
      <text x="346" y="60" text-anchor="middle" font-size="10.5" fill="#3846a8">Lean 4 · Palomar · 2026</text>

      <line x1="444" y1="47" x2="495" y2="47" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>
      <line x1="346" y1="76" x2="346" y2="112" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="499" y="18" width="205" height="58" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="601" y="42" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "因数四倍族 · k | 4n" : "Divisor Family · k | 4n"}</text>
      <text x="601" y="60" text-anchor="middle" font-size="10.5" fill="#3846a8">4454aa · wan0201 · Lean 4</text>

      <line x1="704" y1="47" x2="752" y2="47" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="756" y="18" width="210" height="58" rx="8" fill="#efe6f8" stroke="#c4a6e3"/>
      <text x="861" y="42" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "有理流与渐近区间" : "Flows & Asymptotic Bounds"}</text>
      <text x="861" y="60" text-anchor="middle" font-size="10.5" fill="#6f429c">Libra · (Ns, Ks), [n+A, Cn³]</text>

      <rect x="14" y="116" width="195" height="58" rx="8" fill="#fff2d1" stroke="#e6b85c"/>
      <text x="111" y="140" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "(8, 6) 与 (12, 9) 三轨道" : "(8, 6) & (12, 9) Three-Orbit"}</text>
      <text x="111" y="158" text-anchor="middle" font-size="10.5" fill="#8c5500">${zh ? "旋转 · 反射 · 平移" : "Rotation · Reflection · Shift"}</text>

      <rect x="249" y="116" width="195" height="58" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="346" y="140" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "道路连通与结构族" : "Path-Connected & Structural"}</text>
      <text x="346" y="158" text-anchor="middle" font-size="10.5" fill="#3846a8">kermanx · (5, 4), (10, 8), (12, 16)</text>

      <path d="M 111 174 L 111 215 L 495 215" fill="none" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="499" y="116" width="205" height="58" rx="8" fill="#fff2d1" stroke="#e6b85c"/>
      <text x="601" y="140" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "三格棋盘 · (2m, 6m), (4m, 6m)" : "3-Cell Board · (2m, 6m), (4m, 6m)"}</text>
      <text x="601" y="158" text-anchor="middle" font-size="10.5" fill="#8c5500">4454aa · 54 / 108 ${zh ? "三角形" : "triangles"}</text>

      <path d="M 111 174 L 111 195 L 470 195 L 470 145 L 495 145" fill="none" stroke="#4b5b6b" stroke-width="1.4" marker-end="url(#arr)"/>
      <line x1="704" y1="145" x2="752" y2="145" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="756" y="116" width="210" height="58" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="861" y="140" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "五格棋盘 · (6a, 10a)" : "5-Cell Board · (6a, 10a)"}</text>
      <text x="861" y="158" text-anchor="middle" font-size="10.5" fill="#3846a8">Libra · 270 ${zh ? "三角形" : "triangles"}</text>

      <rect x="499" y="190" width="205" height="56" rx="8" fill="#fff2d1" stroke="#e6b85c"/>
      <text x="601" y="213" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "奇偶 3n 等分 · 4 块 / 2 块" : "Odd/Even 3n · 4 / 2 Pieces"}</text>
      <text x="601" y="231" text-anchor="middle" font-size="10.5" fill="#8c5500">${zh ? "偶数 6m 简化至 2 凸块" : "Even 6m reduced to 2 convex"}</text>
      <line x1="601" y1="190" x2="601" y2="178" stroke="#4b5b6b" stroke-width="1.4" stroke-dasharray="3 2" marker-end="url(#arr)"/>

      <rect x="14" y="246" width="225" height="58" rx="8" fill="#d2e9e5" stroke="#9bcac2"/>
      <text x="126" y="270" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "正三角形 ct² · c | 30" : "Triangle ct² · c | 30"}</text>
      <text x="126" y="288" text-anchor="middle" font-size="10.5" fill="#0f685f">Patrakeev · Garkavy · Guzenko</text>

      <line x1="239" y1="275" x2="285" y2="275" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="289" y="246" width="180" height="58" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="379" y="270" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "正三角形全部 3m" : "Triangle All 3m"}</text>
      <text x="379" y="288" text-anchor="middle" font-size="10.5" fill="#3846a8">Libra · ${zh ? "另有 Lean 证明" : "separate Lean proof"}</text>

      <rect x="499" y="256" width="215" height="54" rx="8" fill="#d2e9e5" stroke="#9bcac2"/>
      <text x="606" y="278" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "正六边形 5, 7, 2m, 3m" : "Hexagon 5, 7, 2m, 3m"}</text>
      <text x="606" y="296" text-anchor="middle" font-size="10.5" fill="#0f685f">Kuyanov 2024–25 · ${zh ? "菱形" : "Rhombus"}</text>

      <line x1="714" y1="283" x2="752" y2="283" stroke="#4b5b6b" stroke-width="1.5" marker-end="url(#arr)"/>

      <rect x="756" y="256" width="210" height="54" rx="8" fill="#e1e5fa" stroke="#9da8e6"/>
      <text x="861" y="278" text-anchor="middle" font-size="12" font-weight="700" fill="#142538">${zh ? "正六边形单连通 ts²" : "Hexagon Connected ts²"}</text>
      <text x="861" y="296" text-anchor="middle" font-size="10.5" fill="#3846a8">Clarke · Weber · Libra</text>
    </svg>
  `;
}

function renderFamilyCard(f) {
  const relHtml =
    f.relations && f.relations.length
      ? f.relations
          .map((r) => {
            const target = state.engine.familyMap.get(r.target);
            const tName = target ? pick(target, "name", state.lang) : r.target;
            return `<div>→ <strong>${tName}</strong>: ${pick(r, "note", state.lang)}</div>`;
          })
          .join("")
      : "";
  return `
    <article class="card family-card" id="${escapeHtml(f.id)}">
      <div style="display:flex;flex-direction:column;gap:8px">
        <div class="tag-row">
          ${tierBadgeHtml(f.tier)}
          ${f.simply_connected ? `<span class="badge badge-connected">${state.lang === "zh" ? "单连通" : "Simply connected"}</span>` : f.connected ? `<span class="badge badge-connected">${state.lang === "zh" ? "连通" : "Connected"}</span>` : ""}
          <span class="meta-line" style="margin-left:auto">${escapeHtml(f.date)}</span>
        </div>
        <h3>${pick(f, "name", state.lang)}</h3>
        ${renderCredits(f)}
        <p>${pick(f, "statement", state.lang)}</p>
        <details><summary>${state.lang === "zh" ? "方法与适用范围" : "Method and scope"}</summary>
        <dl class="family-meta-table">
          <dt>${escapeHtml(t("families.lblScope"))}</dt><dd>${pick(f, "scope", state.lang)}</dd>
          <dt>${escapeHtml(t("families.lblComplexity"))}</dt><dd>${pick(f, "complexity", state.lang)}</dd>
          <dt>${escapeHtml(t("families.lblMethod"))}</dt><dd>${pick(f, "method", state.lang)}</dd>
          ${relHtml ? `<dt>${escapeHtml(t("families.lblRelations"))}</dt><dd>${relHtml}</dd>` : ""}
        </dl>
        </details>
      </div>
      <div class="tag-row" style="padding-top:4px">
        ${f.predicate.type !== "asymptotic_only" ? `<a class="link-pill link-pill-strong" href="#/table?theorem=${escapeHtml(f.id)}">${escapeHtml(t("common.highlightInMatrix"))} →</a>` : ""}
        ${f.parametric_generator ? `<button type="button" class="link-pill" data-open-gen="${escapeHtml(f.parametric_generator)}">${escapeHtml(t("common.openInLab"))}</button>` : ""}
        ${renderSourceLinks(f.sources)}
      </div>
    </article>
  `;
}

async function mountLabGenerator(gen) {
  cleanupViewer();
  const inputsBox = document.getElementById("lab-param-inputs");
  const readoutBox = document.getElementById("lab-readout");
  if (!inputsBox) return;

  const vals = {};
  for (const p of gen.params) {
    let v = state.lab.params[p.key];
    if (p.choices) {
      if (!p.choices.includes(v)) v = p.default;
    } else if (p.dynamicDivisorOf2n) {
      const divs = getDivisors(2 * (vals.n || 6));
      if (!divs.includes(v)) v = divs[Math.min(divs.length - 1, 2)];
    } else {
      if (typeof v !== "number" || v < p.min || v > p.max || (v - p.min) % (p.step || 1) !== 0) {
        v = p.default;
      }
    }
    vals[p.key] = v;
    state.lab.params[p.key] = v;
  }

  let baseGeom = null;
  if (gen.needsBaseGeom) {
    baseGeom = await loadGeometry(gen.needsBaseGeom);
  }

  function buildControls() {
    inputsBox.innerHTML = gen.params
      .map((p) => {
        const cur = vals[p.key];
        const lbl = escapeHtml(pick(p, "label", state.lang));
        if (p.choices || p.dynamicDivisorOf2n) {
          const choices = p.dynamicDivisorOf2n ? getDivisors(2 * vals.n) : p.choices;
          if (!choices.includes(vals[p.key])) {
            vals[p.key] = choices[choices.length - 1];
            state.lab.params[p.key] = vals[p.key];
          }
          return `
            <div class="param-control">
              <div class="param-control-head"><span>${lbl}</span><span style="font-family:var(--font-mono)">${vals[p.key]}</span></div>
              <div class="tag-row">
                ${choices
                  .map(
                    (ch) =>
                      `<button type="button" class="part-pill ${ch === vals[p.key] ? "active" : ""}" data-pkey="${p.key}" data-pval="${ch}">${ch}</button>`
                  )
                  .join("")}
              </div>
            </div>`;
        }
        return `
          <div class="param-control">
            <div class="param-control-head"><span>${lbl}</span><span style="font-family:var(--font-mono)" id="val-${p.key}">${cur}</span></div>
            <input type="range" data-pkey="${p.key}" min="${p.min}" max="${p.max}" step="${p.step || 1}" value="${cur}">
          </div>`;
      })
      .join("");

    renderMath(inputsBox);
    let labRaf = 0;
    inputsBox.querySelectorAll("input[type='range']").forEach((inp) => {
      inp.addEventListener("input", () => {
        const key = inp.dataset.pkey;
        vals[key] = Number(inp.value);
        state.lab.params[key] = vals[key];
        const span = document.getElementById(`val-${key}`);
        if (span) span.textContent = String(vals[key]);
        if (gen.params.some((p) => p.dynamicDivisorOf2n)) {
          buildControls();
          regenerate();
        } else if (!labRaf) {
          labRaf = requestAnimationFrame(() => {
            labRaf = 0;
            regenerate();
          });
        }
      });
    });
    inputsBox.querySelectorAll("[data-pval]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const key = btn.dataset.pkey;
        vals[key] = Number(btn.dataset.pval);
        state.lab.params[key] = vals[key];
        buildControls();
        regenerate();
      });
    });
  }

  let studio = null;
  readoutBox.innerHTML = `
    <span><strong>${renderLatexInline("(n, k)")}:</strong> <span id="lab-ro-nk"></span></span>
    <span><strong>${escapeHtml(t("constructions.closedComp"))}:</strong> <span id="lab-ro-cc"></span></span>
    <span><strong>${escapeHtml(t("constructions.edgeComp"))}:</strong> <span id="lab-ro-ec"></span></span>
    <span><strong>${escapeHtml(t("constructions.vertices"))}:</strong> <span id="lab-ro-v"></span></span>
  `;
  const roNk = document.getElementById("lab-ro-nk");
  const roCc = document.getElementById("lab-ro-cc");
  const roEc = document.getElementById("lab-ro-ec");
  const roV = document.getElementById("lab-ro-v");

  function regenerate() {
    const geom = gen.generate(vals, baseGeom);
    if (roNk) roNk.textContent = `(${geom.n}, ${geom.k})`;
    if (roCc) roCc.textContent = String(geom.metrics.closed_components);
    if (roEc) roEc.textContent = String(geom.metrics.edge_components);
    if (roV) roV.textContent = String(geom.metrics.total_vertices);
    if (!studio) {
      studio = mountInteractiveStudio(geom, "lab-canvas", geom.id);
    } else {
      studio.updateGeometry(geom, geom.id);
    }
  }

  buildControls();
  regenerate();
}

/* ==========================================================================
   View 5: Existence Proofs & Impossibility Theorems (Crisp Evidentiary Table)
   ========================================================================== */

function renderTheoremsView(root) {
  const meta = state.engine.meta;
  const uncondImps = state.engine.impossibility.filter((i) => i.scope !== "restricted");
  const restrImps = state.engine.impossibility.filter((i) => i.scope === "restricted");

  root.innerHTML = `
    <div class="page-header compact-header">
      <h1>${escapeHtml(t("theorems.title"))}</h1>
    </div>

    <nav class="theorem-jumps">
      <a href="#/theorems?section=existence">${state.lang === "zh" ? "存在性" : "Existence"}</a>
      <span class="sep-dot" aria-hidden="true">·</span>
      <a href="#/theorems?section=negative">${state.lang === "zh" ? "不可分" : "Impossibility"}</a>
      <span class="sep-dot" aria-hidden="true">·</span>
      <a href="#/theorems?section=restricted">${state.lang === "zh" ? "附加条件下的限制" : "Restricted results"}</a>
      <span class="sep-dot" aria-hidden="true">·</span>
      <a href="#/families">${state.lang === "zh" ? "构造族与参数实验台 →" : "Families & parametric lab →"}</a>
    </nav>
    <details class="grading">
      <summary>${escapeHtml(t("theorems.rubricHeading"))}</summary>
      <div class="open-cases-table-wrap">
        <table class="data-table rubric-table">
          <tbody>
            ${meta.existence_levels
              .map((lv) => {
                const statusCls = `cell-${lv.level.toLowerCase().replace(".", "")}`;
                return `
              <tr>
                <td style="width:170px;white-space:nowrap"><span class="inspector-status-pill"><span class="legend-swatch ${statusCls}" aria-hidden="true"></span><span>${escapeHtml(pick(lv, "name", state.lang))}</span></span></td>
                <td>${escapeHtml(pick(lv, "desc", state.lang))}</td>
              </tr>`;
              })
              .join("")}
          </tbody>
        </table>
      </div>
    </details>

    <section id="existence" style="margin-bottom:32px">
      <h2 class="section-title">${escapeHtml(t("theorems.exHeading"))}</h2>
      <div class="theorem-list">
        ${state.engine.families.filter((f) => f.predicate.type === "asymptotic_only").map(renderFamilyCard).join("")}
        ${state.engine.existence
          .map((e) => {
            const hlId = e.id === "ex-universal-four-dtq" ? "fam-universal-four" : e.id === "ex-four-a-4454aa" ? "fam-four-a" : e.id === "ex-yingqi-tri-3m" ? "fam-yingqi-tri-3m" : e.id;
            const proofLabel = e.level === "Lv.0" ? pick(e, "proof_label", state.lang) : "";
            const threshold = pick(e, "threshold", state.lang);
            const verification = `<div class="formal-audit-box">
              <strong>${escapeHtml(t("theorems.formalCheckLabel"))}:</strong> ${pick(e, "formalization_note", state.lang)}
            </div>`;
            return `
              <article class="card theorem-card" id="${escapeHtml(e.id)}">
                <div class="theorem-card-head">
                  <div>
                    <div class="tag-row" style="margin-bottom:5px">
                      ${tierBadgeHtml(e.level, proofLabel)}
                      <span class="badge badge-neutral">${escapeHtml(t(`theorems.constructivity.${e.constructivity}`))}</span>
                    </div>
                    <h3>${pick(e, "title", state.lang)}</h3>
                    <div class="result-caption">${renderCredits(e)}<span class="meta-line">${escapeHtml(e.date)} · ${pick(e, "scope", state.lang)}</span></div>
                  </div>
                  ${e.predicate.matrix !== false && e.predicate.type !== "asymptotic_only" ? `<a class="link-pill" href="#/table?theorem=${escapeHtml(hlId)}">${escapeHtml(t("common.highlightInMatrix"))} →</a>` : ""}
                </div>
                <div class="theorem-statement">${pick(e, "statement", state.lang)}</div>
                ${proofLabel ? verification : ""}
                <details><summary>${state.lang === "zh" ? "方法与核验" : "Method and verification"}</summary>
                <p class="theorem-note">${pick(e, "method", state.lang)}</p>
                ${threshold ? `<p class="theorem-note">${threshold}</p>` : ""}
                ${proofLabel ? "" : verification}
                </details>
                <div class="tag-row">${renderSourceLinks(e.sources)}</div>
              </article>`;
          })
          .join("")}
      </div>
    </section>

    <section>
      <h2 id="negative" class="section-title">${escapeHtml(t("theorems.impHeading"))}</h2>
      <h3 class="sub-section-title" style="color:var(--imp-text)">${escapeHtml(t("theorems.uncondTitle"))}</h3>
      <div class="theorem-list">
        ${uncondImps.map((imp) => renderImpossibilityCard(imp)).join("")}
      </div>

      <h3 id="restricted" class="sub-section-title">${escapeHtml(t("theorems.restrictedTitle"))}</h3>
      <div class="theorem-list">
        ${restrImps.map((imp) => renderImpossibilityCard(imp)).join("")}
      </div>
    </section>
  `;

  renderMath(root);
}

function renderImpossibilityCard(imp) {
  const scopeBadge =
    imp.scope === "unconditional" && isVerifiedTier(imp.level)
      ? `<span class="badge badge-impossible">${state.lang === "zh" ? "无条件不可能" : "Unconditional"}</span>`
      : imp.scope !== "restricted"
      ? `<span class="badge badge-provisional">${state.lang === "zh" ? "待审不可分稿" : "Impossibility draft"}</span>`
      : `<span class="badge badge-neutral">${state.lang === "zh" ? "受限刚性 / 障碍" : "Restricted"}</span>`;

  return `
    <article class="card theorem-card" id="${escapeHtml(imp.id)}">
      <div class="theorem-card-head">
        <div>
          <div class="tag-row" style="margin-bottom:5px">
            ${scopeBadge}
            ${tierBadgeHtml(imp.level)}
          </div>
          <h3>${pick(imp, "title", state.lang)}</h3>
          <div class="result-caption">${renderCredits(imp)}<span class="meta-line">${escapeHtml(imp.date)} · ${pick(imp, "scope", state.lang)}</span></div>
        </div>
        ${imp.predicate.type !== "asymptotic_only" ? `<a class="link-pill" href="#/table?theorem=${escapeHtml(imp.id)}">${escapeHtml(t("common.highlightInMatrix"))} →</a>` : ""}
      </div>
      <div class="theorem-statement">${pick(imp, "statement", state.lang)}</div>
      ${imp.scope !== "unconditional" ? `<div class="restriction-callout"><strong>${escapeHtml(t("theorems.restrictionLabel"))}:</strong> ${pick(imp, "restriction", state.lang)}</div>` : ""}
      <details><summary>${state.lang === "zh" ? "方法与核验" : "Method and verification"}</summary>
      <p class="theorem-note">${pick(imp, "method", state.lang)}</p>
      <div class="formal-audit-box">
        <strong>${escapeHtml(t("theorems.formalCheckLabel"))}:</strong> ${pick(imp, "formalization_note", state.lang)}
      </div>
      </details>
      <div class="tag-row">${renderSourceLinks(imp.sources)}</div>
    </article>
  `;
}

/* ==========================================================================
   View 6: Open Problems & Conjectures
   ========================================================================== */

function renderOpenProblemsView(root) {
  const op = state.engine.openProblems;

  root.innerHTML = `
    <div class="page-header compact-header">
      <h1>${escapeHtml(t("openProblems.title"))}</h1>
    </div>

    <section style="margin-bottom:32px">
      <h2 class="section-title">${escapeHtml(t("openProblems.generalHeading"))}</h2>
      <div class="theorem-list">
        ${op.general_problems
          .map(
            (p) => `
          <article class="card theorem-card">
            <h3>${p.priority}. ${pick(p, "title", state.lang)}</h3>
            <div class="theorem-statement">${pick(p, "statement", state.lang)}</div>
            <p class="theorem-note"><strong>${escapeHtml(t("openProblems.knownLabel"))}:</strong> ${pick(p, "known", state.lang)} ${renderSourceLinks(p.sources)}</p>
            ${p.related_cases.length ? `
              <div class="tag-row">
                <span class="meta-line">${escapeHtml(t("openProblems.relatedLabel"))}:</span>
                ${p.related_cases
                  .map(([n, k]) => `<a class="link-pill" href="#/table?n=${n}&k=${k}">$(${n}, ${k})$</a>`)
                  .join("")}
              </div>` : ""}
          </article>`
          )
          .join("")}
      </div>
    </section>

    <section>
      <h2 class="section-title">${escapeHtml(t("openProblems.casesHeading"))}</h2>
      <div class="open-cases-table-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th>${escapeHtml(t("openProblems.colPair"))}</th>
              <th>${escapeHtml(t("openProblems.colStatus"))}</th>
              <th>${escapeHtml(t("openProblems.colProgress"))}</th>
              <th>${escapeHtml(t("openProblems.colMissing"))}</th>
              <th>${escapeHtml(t("openProblems.colAction"))}</th>
            </tr>
          </thead>
          <tbody>
            ${op.landmark_open_cases
              .map(
                (oc) => `
              <tr>
                <td style="white-space:nowrap"><strong>$(${oc.n}, ${oc.k})$</strong></td>
                <td>${pick(oc, "status", state.lang)}</td>
                <td>${pick(oc, "progress", state.lang)}</td>
                <td>${pick(oc, "missing", state.lang)}<div class="tag-row" style="margin-top:6px">${renderSourceLinks(oc.sources)}</div></td>
                <td><a class="link-pill" href="#/table?n=${oc.n}&k=${oc.k}">→</a></td>
              </tr>`
              )
              .join("")}
          </tbody>
        </table>
      </div>
    </section>
  `;

  renderMath(root);
}

/* ==========================================================================
   View 7: Chronology & Sources
   ========================================================================== */

function hasMatrixResults({ id }) {
  const { constructions, families, existence, impossibility, tableAnnotations } = state.engine;
  return [constructions, families, existence, impossibility, tableAnnotations.lv0_table_records].some(records =>
    records.some(record => record.contributors?.includes(id)));
}

function contributorDirectory() {
  const collator = new Intl.Collator(state.lang, { numeric: true, sensitivity: "base" });
  return [...state.engine.contributors].sort((a, b) =>
    collator.compare(pick(a, "name", state.lang), pick(b, "name", state.lang)));
}

function renderContributorsView(root) {
  root.innerHTML = `
    <div class="page-header compact-header">
      <h1>${escapeHtml(t("contributors.title"))}</h1>
    </div>

    <section style="margin-bottom:32px">
      <h2 class="section-title">${escapeHtml(t("contributors.timelineHeading"))}</h2>
      <div class="timeline">
        ${TIMELINE_EVENTS.map(
          (ev) => `
          <div class="timeline-item">
            <div class="timeline-date">${escapeHtml(ev.date)}</div>
            <h4>${escapeHtml(pick(ev, "title", state.lang))}</h4>
            <p>${escapeHtml(pick(ev, "desc", state.lang))}</p>
          </div>`
        ).join("")}
      </div>
    </section>

    <section>
      <h2 class="section-title">${escapeHtml(t("contributors.directoryHeading"))}</h2>
      <div class="cards-grid-2">
        ${contributorDirectory()
          .map(
            (c) => `
          <article id="contributor-${escapeHtml(c.id)}" class="card family-card contributor-card" tabindex="-1">
            <div style="display:flex;flex-direction:column;gap:6px">
              <div class="tag-row">
                <span class="badge badge-neutral">${escapeHtml(c.period)}</span>
                ${c.roles.map((r) => `<span class="badge badge-elementary">${escapeHtml(t(`contributors.roles.${r}`))}</span>`).join("")}
              </div>
              <h3>${escapeHtml(pick(c, "name", state.lang))}</h3>
              <p>${escapeHtml(pick(c, "summary", state.lang))}</p>
            </div>
            <div class="tag-row" style="padding-top:4px">
              ${hasMatrixResults(c) ? `<a class="link-pill link-pill-strong" href="#/table?contributor=${escapeHtml(c.id)}">${escapeHtml(t("contributors.filterMatrixBtn"))} →</a>` : ""}
              ${renderSourceLinks(c.links)}
            </div>
          </article>`
          )
          .join("")}
      </div>
    </section>
  `;

  renderMath(root);
  const id = new URLSearchParams(location.hash.split("?")[1]).get("id");
  if (id && state.engine.contributorMap.has(id)) {
    const card = document.getElementById(`contributor-${id}`);
    requestAnimationFrame(() => {
      if (!card?.isConnected) return;
      card.focus({ preventScroll: true });
      card.scrollIntoView({ block: "start", behavior: "instant" });
    });
  }
}

/* ==========================================================================
   App Bootstrap
   ========================================================================== */

// Load community tools only on request. A failure here must not take the atlas offline.
let leaveParticipation, renderParticipation;
async function openParticipation(root) {
  const slot = document.createElement("div");
  const zh = state.lang === "zh";
  slot.textContent = zh ? "正在读取参与说明…" : "Loading participation options…";
  if (!renderParticipation) root.replaceChildren(slot);
  try {
    if (!renderParticipation) {
      const module = await import("./participate.js");
      if (!slot.isConnected) return;
      renderParticipation = module.renderParticipation;
    }
    leaveParticipation = renderParticipation(root, state.lang, (n, k) =>
      statusLabel(state.engine.classifyCell(n, k).status));
  } catch (error) {
    if (state.route !== "participate") return;
    console.error(error);
    const guide = document.createElement("a");
    guide.href = "assets/participate.txt";
    guide.textContent = zh ? "暂时无法加载, 打开参与说明" : "Unable to load. Read the participation guide.";
    root.replaceChildren(guide);
  }
}
function renderCurrentView() {
  leaveParticipation?.();
  leaveParticipation = null;
  cleanupViewer();
  updateChrome();
  const root = document.getElementById("app");
  if (!state.engine) return;
  switch (state.route) {
    case "participate":
      openParticipation(root);
      break;
    case "table":
      renderOverview(root, { scrollToMatrix: true });
      break;
    case "constructions":
      renderConstructionsView(root);
      break;
    case "families":
      renderFamiliesView(root);
      break;
    case "theorems":
      renderTheoremsView(root);
      const section = new URLSearchParams(location.hash.split("?")[1]).get("section");
      if (section) {
        const target = document.getElementById(section);
        if (target && root.contains(target)) {
          requestAnimationFrame(() => {
            if (target.matches("article")) scrollToRecord(target);
            else target.scrollIntoView({ behavior: "instant", block: "start" });
          });
        }
      }

      break;
    case "open-problems":
      renderOverview(root, { scrollToOpenProblems: true });
      break;
    case "contributors":
      renderContributorsView(root);
      break;
    default:
      renderOverview(root);
      break;
  }
}

async function boot() {
  initLang();
  document.documentElement.lang = state.lang === "zh" ? "zh-CN" : "en";

  document.getElementById("btn-lang-en").addEventListener("click", () => setLang("en"));
  document.getElementById("btn-lang-zh").addEventListener("click", () => setLang("zh"));

  const menuBtn = document.getElementById("menu-toggle");
  const navLinks = document.getElementById("nav-links");
  menuBtn.addEventListener("click", () => {
    const open = navLinks.classList.toggle("open");
    menuBtn.setAttribute("aria-expanded", String(open));
  });
  navLinks.addEventListener("click", (e) => {
    if (e.target.closest("a")) {
      navLinks.classList.remove("open");
      menuBtn.setAttribute("aria-expanded", "false");
    }
  });

  try {
    const fetchJson = async (p) => {
      for (let attempt = 0; attempt < 2; attempt++) {
        try {
          const r = await fetch(p);
          if (!r.ok) throw new Error(`HTTP ${r.status} for ${p}`);
          return await r.json();
        } catch (e) {
          if (attempt === 1) throw e;
        }
      }
    };
    const [
      meta,
      contributors,
      constructions,
      families,
      existence,
      impossibility,
      openProblems,
      tableAnnotations,
    ] = await Promise.all([
      fetchJson("data/meta.json"),
      fetchJson("data/contributors.json"),
      fetchJson("data/constructions.json"),
      fetchJson("data/families.json"),
      fetchJson("data/existence.json"),
      fetchJson("data/impossibility.json"),
      fetchJson("data/open_problems.json"),
      fetchJson("data/table_annotations.json"),
    ]);

    state.engine = new AtlasEngine({
      meta,
      contributors,
      constructions,
      families,
      existence,
      impossibility,
      openProblems,
      tableAnnotations,
    });

    parseHash();
    renderCurrentView();
    window.addEventListener("hashchange", () => {
      parseHash();
      renderCurrentView();
      if (state.route !== "table" && state.route !== "open-problems") window.scrollTo({ top: 0, behavior: "instant" });
    });
    window.addEventListener("resize", () => {
      for (const v of state.activeViewers) v.render();
    });
  } catch (err) {
    document.getElementById("app").innerHTML = `
      <div class="card" style="max-width:600px;margin:40px auto">
        <h2>Failed to load data</h2>
        <p style="color:var(--ink-2)">${escapeHtml(err.message)}</p>
      </div>`;
  }
}

boot();
