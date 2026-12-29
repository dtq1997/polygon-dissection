/**
 * Bilingual English (default) & Chinese UI dictionary and KaTeX render helper.
 * Concise, formal mathematical prose throughout.
 */

export const I18N = {
  en: {
    brandTitle: "Congruent Dissections of Regular Polygons",
    nav: {
      overview: "Home",
      table: "Matrix",
      constructions: "Constructions",
      families: "Families",
      theorems: "Theorems",
      openProblems: "Open Problems",
      contributors: "Sources",
    },
    common: {
      cutoffLabel: "Information cutoff",
      cutoffValue: "December 28, 2026",
      viewMatrix: "Explore the table",
      viewConstructions: "Constructions",
      viewLab: "Parametric Lab",
      viewTheorems: "Theorems",
      highlightInMatrix: "Matrix",
      openInLab: "Open in Lab",
      inspectGeometry: "Details",
      downloadSvg: "SVG",
      all: "All",
      parts: "parts",
      multipleResults: "2+ distinct results",
      clickHint: "Click any region to isolate all components of that part.",
      playMotion: "Play",
      stopAnim: "Pause",
      modeFull: "Full",
      modeSingle: "One part",
      modeEnsemble: "Animate",
      modePair: "Pair",
      paletteLabel: "Palette",
      partLabel: "Part",
      colorByComp: "Components",
      motionFormula: "Motion",
      relIsometry: "Relative isometry",
      compareSyncBtn: "Compare side by side",
      compareExitBtn: "Exit side-by-side",
      compareSyncNote: "Identical Euclidean motion group · synchronized playback and part spotlight",
      externalNotice: "Original figures and data are linked below.",
      openOriginalSvg: "Original SVG",
      openOriginalDemo: "Original Demo",
      openOriginalCert: "Certificate / Data",
    },
    overview: {
      siteHeading: "Congruent Dissections of Regular Polygons",
      heroLead: "Can a regular $n$-gon be dissected into $k$ congruent pieces?",
      introP1: "Pieces need not be connected and reflections are allowed, so even familiar polygons admit surprising dissections. Formally, for integers $n \\geqslant 3$ and $k \\geqslant 1$, we ask whether a regular <span class=\"nowrap\">$n$-gon</span> $P_n$ can be written as",
      introFormula: "$$P_n = \\bigcup_{i=1}^{k} g_i(Q), \\quad \\operatorname{int}\\bigl(g_i(Q)\\bigr) \\cap \\operatorname{int}\\bigl(g_j(Q)\\bigr) = \\varnothing, \\quad i \\neq j,$$",
      introP1b: "where the prototype $Q \\subset \\mathbb{R}^2$ is a finite union of closed polygons with nonempty interior and the motions $g_1, \\dots, g_k$ lie in $\\mathrm{Isom}(\\mathbb{R}^2)$. Alongside existence, we record impossibility theorems and ask how simple a valid piece $Q$ can be.",
      introP2: "Before December 2026, beyond elementary constructions, the known nontrivial examples were the <span class=\"nowrap\">$5$-</span>, <span class=\"nowrap\">$10$-</span>, <span class=\"nowrap\">$15$-</span>, and <span class=\"nowrap\">$30$-part</span> dissections of the equilateral triangle (giving $ct^2$ parts for every $c \\mid 30$ by triangular subdivision), Fedor Kuyanov's <span class=\"nowrap\">$5$-</span>, <span class=\"nowrap\">$7$-</span>, and arbitrary <span class=\"nowrap\">$2m$-part</span> dissections of the regular hexagon, and Andrew Clarke's hook tilings with parallel slicing yielding simply connected <span class=\"nowrap\">$ts^2$-part</span> hexagon dissections for all $s \\geqslant 2$ and $t \\geqslant 1$. On the theoretical side, Laczkovich and others characterized congruent-triangle tilings via elliptic curves and proved several restricted rigidity theorems.",
      groupHighlights: "Highlights",
      groupPre2026: "Pre-2026",
      groupExamples: "Examples",
      groupFamilies: "Families",
      unifiedHeading: "General Results",
      unifiedSub: "",
      unifiedElemLabel: "Elementary baseline",
      unifiedPosHeading: "General Positive Results & Families",
      unifiedPosVerified: "Formalized & Verified",
      unifiedPosDrafts: "Proof Drafts, Asymptotics & Reports",
      unifiedImpHeading: "Impossibility & Restricted Rigidity",
      unifiedImpUncond: "General Problem · Unconditional",
      unifiedImpRestr: "Under Extra Restrictions",
      colRange: "Condition / Range",
      colResult: "Result",
      colStatus: "Status",
      colSource: "Source",
      viewAllConstructions: "All constructions",
      viewAllTheorems: "Full theorem details",
      viewParametricLab: "Parametric lab",
      frontierHeading: "Open Problems",
      openCasesLabel: "Notable open pairs",
    },
    matrix: {
      title: "$(n, k)$ Table",
      lead: "",
      filtersBtn: "Filters",
      verifiedOnly: "Verified only",
      showSlopes: "Slopes",
      theoremsBtn: "Compare theorems",
      allContributors: "All sources",
      allTiers: "All statuses",
      allProps: "All properties",
      propConnected: "Connected / path-connected",
      propSimply: "Simply connected",
      propDirect: "Orientation-preserving",
      propMulti: "Multiple results",
      propOpenNoted: "Open dossier",
      tierElem: "Elementary",
      tierExplicit: "Explicit construction",
      tierLv2: "Formalized",
      tierLv1: "AI proof draft",
      tierLv0: "Reported",
      tierImp: "Impossible / draft",
      tierUnknown: "Open",
      overlayHint: "",
      clearSelection: "Clear",
      modeUnion: "Union",
      modeIntersection: "$A \\cap B$",
      modeDiff: "$A \\setminus B$",
      modeVenn: "Venn",
      legendElem: "Elementary",
      legendExplicit: "Explicit",
      legendLv2: "Formalized",
      legendLv1: "AI proof draft",
      legendLv0: "Reported",
      legendImp: "Impossible",
      legendImpProv: "Impossibility draft",
      legendUnknown: "Open",
      legendPip: "",
      legendOpenDot: "",
      inspectorEmpty: "",
      secConstructions: "Explicit Constructions",
      secFamilies: "Applicable families",
      secExistence: "Existence Results",
      secImpossibility: "Impossibility & Obstructions",
      secOpenCase: "Open Dossier",
      secLv0: "Reported",
      openNoRecords: "No records.",
      ratioLabel: "$k/n$",
    },
    constructions: {
      title: "Explicit Constructions",
      searchPlaceholder: "Filter by n, k, author...",
      filterAll: "All",
      filterInteractive: "Interactive",
      filterConnected: "Connected",
      filterMulti: "Multi-solution",
      rawCells: "Cells",
      closedComp: "Closed comp.",
      edgeComp: "Interior comp.",
      vertices: "Vertices",
      field: "Field",
      principle: "Method",
      verification: "Verification",
      sources: "Sources",
      siblingsNote: "Other solutions for",
      connSimply: "Simply connected",
      connPath: "Path-connected",
      connDisc: "Disconnected",
      orientDirect: "Orientation-preserving",
      orientRefl: "Uses reflections",
    },
    families: {
      title: "Families & Parametric Lab",
      labTitle: "Parametric Lab",
      relTitle: "Structural Map of Families",
      catElementary: "Elementary Families",
      catConstructive: "Constructive Families",
      catExistence: "Existence & Asymptotic Families",
      catStructural: "Parametric Structural Families",
      lblScope: "Range",
      lblComplexity: "Complexity",
      lblAuthors: "Sources",
      lblMethod: "Method",
      lblRelations: "Relations",
    },
    theorems: {
      title: "Existence & Impossibility Theorems",
      rubricHeading: "Proof Verification Status",
      rubricNote: "Traditional papers and preprints are labeled separately. Formalized entries verify the original geometric statement directly.",
      exHeading: "Part I · Existence Results",
      impHeading: "Part II · Impossibility & Restricted Obstructions",
      uncondTitle: "General Problem · Unconditional",
      restrictedTitle: "Under Extra Restrictions",
      restrictionLabel: "Restriction",
      formalCheckLabel: "Audit",
      constructivity: {
        existence: "Existence",
        non_constructive: "Non-constructive",
        high_complexity_constructive: "High-complexity constructive",
        algorithmic_unrendered: "Algorithmic, unrendered",
        explicit_bounds_only: "Exists for some t",
        unverified_claim: "Unverified claim",
      },
    },
    openProblems: {
      title: "Open Problems & Conjectures",
      generalHeading: "General Questions",
      casesHeading: "Landmark Small Open Cases",
      knownLabel: "Current status",
      relatedLabel: "Cells",
      colPair: "$(n, k)$",
      colStatus: "Significance",
      colProgress: "Partial Results",
      colMissing: "Remaining Gap",
      colAction: "Table",
    },
    contributors: {
      title: "Chronology & Sources",
      timelineHeading: "Chronology",
      directoryHeading: "Contributors & References",
      filterMatrixBtn: "Filter in Matrix",
      roles: {
        construction: "Construction",
        first_discovery: "First discovery",
        independent_discovery: "Independent",
        simplification: "Simplification",
        connected_upgrade: "Connected",
        generalization: "Generalization",
        formalization: "Formalization",
        redraw: "Redraw",
        restricted_theory: "Restricted theory",
      },
    },
    footer: {
      repoLink: "Source & Data",
    },
  },
  zh: {
    brandTitle: "正多边形的全等分割",
    nav: {
      overview: "首页",
      table: "总表",
      constructions: "构造",
      families: "构造族",
      theorems: "定理",
      openProblems: "开放问题",
      contributors: "来源",
    },
    common: {
      cutoffLabel: "信息截止",
      cutoffValue: "2026 年 12 月 28 日",
      viewMatrix: "查看总表",
      viewConstructions: "具体构造",
      viewLab: "参数化实验台",
      viewTheorems: "定理总览",
      highlightInMatrix: "定位总表",
      openInLab: "参数实验台",
      inspectGeometry: "详情",
      downloadSvg: "导出 SVG",
      all: "全部",
      parts: "份",
      multipleResults: "2 项以上独立结果",
      clickHint: "点击任意色块可单独高亮该份全部连通分支.",
      playMotion: "播放",
      stopAnim: "暂停",
      modeFull: "完整图",
      modeSingle: "单独一份",
      modeEnsemble: "生成动画",
      modePair: "两份变换",
      paletteLabel: "配色",
      partLabel: "当前份",
      colorByComp: "按连通块",
      motionFormula: "整份运动",
      relIsometry: "相对等距变换",
      compareSyncBtn: "并排同步比较",
      compareExitBtn: "退出并排比较",
      compareSyncNote: "两项构造共享同一组等距变换 · 支持同步播放与联动高亮",
      externalNotice: "原图与数据见下方来源链接.",
      openOriginalSvg: "原图 SVG",
      openOriginalDemo: "原演示页",
      openOriginalCert: "核验数据",
    },
    overview: {
      siteHeading: "正多边形的全等分割",
      heroLead: "一个正 $n$ 边形, 能否分成 $k$ 个全等的部分?",
      introP1: "每份不必连通, 也允许翻面反射, 因此即使对常见正多边形, 答案也常出人意料. 严格来说, 给定正整数 $n \\geqslant 3$ 与 $k \\geqslant 1$, 我们问正 $n$ 边形 $P_n$ 能否写成",
      introFormula: "$$P_n = \\bigcup_{i=1}^{k} g_i(Q), \\quad \\operatorname{int}\\bigl(g_i(Q)\\bigr) \\cap \\operatorname{int}\\bigl(g_j(Q)\\bigr) = \\varnothing, \\quad i \\neq j,$$",
      introP1b: "其中原型 $Q \\subset \\mathbb{R}^2$ 为有限个具有非空内部的闭多边形之并, 且 $g_1, \\dots, g_k \\in \\mathrm{Isom}(\\mathbb{R}^2)$. 除了可分性外, 我们也系统追踪不可分定理, 并关心在可分时原型 $Q$ 最简单能达到何种形式.",
      introP2: "2026 年 12 月以前, 除去常规构造外, 已知的非平凡例子主要有正三角形的 5, 10, 15, 30 等分 (经小正三角形细分直接给出所有 $c \\mid 30$ 的 $ct^2$ 等分), Fedor Kuyanov 发现的正六边形 5, 7 及任意 $2m$ 等分, 以及 Andrew Clarke 钩形铺砌平行切分给出的正六边形单连通 $ts^2$ 等分 ($s \\geqslant 2$ 且 $t \\geqslant 1$). 理论方面, Laczkovich 等人借助椭圆曲线刻画了正三角形的全等三角形剖分, 并建立了若干受限刚性定理.",
      groupHighlights: "精选动画",
      groupPre2026: "2026 年前",
      groupExamples: "经典例子",
      groupFamilies: "参数构造族",
      unifiedHeading: "统一性结果",
      unifiedSub: "",
      unifiedElemLabel: "常规基准族",
      unifiedPosHeading: "一、一般可分定理与构造族",
      unifiedPosVerified: "已形式化与精确验证",
      unifiedPosDrafts: "公开证明稿, 渐近结果与未公开报告",
      unifiedImpHeading: "二、不可分与受限刚性定理",
      unifiedImpUncond: "一般问题 · 无附加限制",
      unifiedImpRestr: "附加限制下的刚性",
      colRange: "条件与范围",
      colResult: "主要结论",
      colStatus: "状态",
      colSource: "来源",
      viewAllConstructions: "全部具体构造",
      viewAllTheorems: "完整定理与核验细节",
      viewParametricLab: "参数实验台",
      frontierHeading: "开放问题",
      openCasesLabel: "重点未决小参数",
    },
    matrix: {
      title: "$(n, k)$ 总表",
      lead: "",
      filtersBtn: "筛选",
      verifiedOnly: "只看已核",
      showSlopes: "斜率射线",
      theoremsBtn: "比较定理",
      allContributors: "全部来源",
      allTiers: "全部状态",
      allProps: "全部属性",
      propConnected: "连通 / 道路连通",
      propSimply: "单连通",
      propDirect: "仅保向运动",
      propMulti: "多条记录",
      propOpenNoted: "含开放题记录",
      tierElem: "常规构造",
      tierExplicit: "显式构造",
      tierLv2: "形式化证明",
      tierLv1: "公开证明稿",
      tierLv0: "未公开证明",
      tierImp: "不可分 / 待审稿",
      tierUnknown: "未知",
      overlayHint: "",
      clearSelection: "清空",
      modeUnion: "并集",
      modeIntersection: "$A \\cap B$",
      modeDiff: "$A \\setminus B$",
      modeVenn: "双色 Venn",
      legendElem: "常规构造",
      legendExplicit: "显式构造",
      legendLv2: "形式化证明",
      legendLv1: "公开证明稿",
      legendLv0: "未公开证明",
      legendImp: "不可分",
      legendImpProv: "待审不可分稿",
      legendUnknown: "未知",
      legendPip: "",
      legendOpenDot: "",
      inspectorEmpty: "",
      secConstructions: "具体构造",
      secFamilies: "相关构造族",
      secExistence: "存在性结果",
      secImpossibility: "不可能性与受限障碍",
      secOpenCase: "开放题记录",
      secLv0: "未公开证明",
      openNoRecords: "暂无记录.",
      ratioLabel: "$k/n$",
    },
    constructions: {
      title: "具体等分构造",
      searchPlaceholder: "输入 5,15 或作者名",
      filterAll: "全部",
      filterInteractive: "可交互",
      filterConnected: "连通",
      filterMulti: "同格多解",
      rawCells: "原始小块",
      closedComp: "闭集分支",
      edgeComp: "内部分支",
      vertices: "顶点数",
      field: "代数数域",
      principle: "构造原理",
      verification: "核验状态",
      sources: "原始出处",
      siblingsNote: "同组其他方案",
      connSimply: "单连通",
      connPath: "道路连通",
      connDisc: "不连通",
      orientDirect: "保向",
      orientRefl: "含反射",
    },
    families: {
      title: "构造族",
      labTitle: "参数构造",
      relTitle: "构造族与方法关系图",
      catElementary: "常规构造族",
      catConstructive: "非平凡显式构造族",
      catExistence: "存在性与渐近构造族",
      catStructural: "参数化结构族",
      lblScope: "范围",
      lblComplexity: "复杂度",
      lblAuthors: "来源",
      lblMethod: "方法",
      lblRelations: "关联",
    },
    theorems: {
      title: "存在性证明与不可能性定理",
      rubricHeading: "AI 辅助证明的状态说明",
      rubricNote: "传统论文与预印本单独标注, 形式化证明对应原始平面几何陈述.",
      exHeading: "一、存在性结果",
      impHeading: "二、不可能性与受限刚性定理",
      uncondTitle: "一般问题 · 无附加限制",
      restrictedTitle: "附加限制下的不可分与刚性",
      restrictionLabel: "附加限制",
      formalCheckLabel: "核验说明",
      constructivity: {
        existence: "存在性",
        non_constructive: "非构造性",
        high_complexity_constructive: "理论可构造",
        algorithmic_unrendered: "已有算法, 尚未出图",
        explicit_bounds_only: "刻画存在尺度 t",
        unverified_claim: "待核查声称",
      },
    },
    openProblems: {
      title: "开放问题与猜想",
      generalHeading: "一般性数学问题",
      casesHeading: "重点小参数未解题",
      knownLabel: "当前进展",
      relatedLabel: "相关格子",
      colPair: "$(n, k)$",
      colStatus: "问题意义",
      colProgress: "已有局部结果",
      colMissing: "尚缺环节",
      colAction: "总表",
    },
    contributors: {
      title: "时间线与文献来源",
      timelineHeading: "研究时间线",
      directoryHeading: "贡献者与公开资料",
      filterMatrixBtn: "总表筛选",
      roles: {
        construction: "构造",
        first_discovery: "首次发现",
        independent_discovery: "独立发现",
        simplification: "简化",
        connected_upgrade: "连通提升",
        generalization: "推广",
        formalization: "形式化",
        redraw: "重绘",
        restricted_theory: "受限理论",
      },
    },
    footer: {
      repoLink: "项目仓库",
    },
  },
};

export function pick(obj, field, lang) {
  if (!obj) return "";
  if (typeof obj[field] === "object" && obj[field] !== null) {
    return obj[field][lang] ?? obj[field].en ?? "";
  }
  return obj[`${field}_${lang}`] ?? obj[`${field}_en`] ?? "";
}

export function escapeHtml(str) {
  return String(str ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

/**
 * Render KaTeX inline/display formulas and inline `code` spans inside an element safely.
 */
export function renderMath(el) {
  if (!el || typeof window === "undefined") return;
  if (typeof window.renderMathInElement === "function") {
    try {
      window.renderMathInElement(el, {
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "\\[", right: "\\]", display: true },
          { left: "$", right: "$", display: false },
          { left: "\\(", right: "\\)", display: false },
        ],
        throwOnError: false,
        strict: "ignore",
      });
    } catch {
      // Ignore unexpected KaTeX tokens
    }
  }
  if (typeof document !== "undefined") {
    const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
    const targets = [];
    let node;
    while ((node = walker.nextNode())) {
      if (!node.nodeValue || !node.nodeValue.includes("`")) continue;
      const parent = node.parentElement;
      if (!parent || parent.closest(".katex, code, pre, script, style, textarea")) continue;
      if (/`[^`]+`/.test(node.nodeValue)) targets.push(node);
    }
    for (const textNode of targets) {
      const parts = textNode.nodeValue.split(/(`[^`]+`)/g);
      const frag = document.createDocumentFragment();
      for (const part of parts) {
        if (part.length >= 2 && part.startsWith("`") && part.endsWith("`")) {
          const codeEl = document.createElement("code");
          codeEl.textContent = part.slice(1, -1);
          frag.appendChild(codeEl);
        } else if (part) {
          frag.appendChild(document.createTextNode(part));
        }
      }
      textNode.parentNode.replaceChild(frag, textNode);
    }
  }
}

export function renderLatexInline(tex) {
  if (typeof window !== "undefined" && window.katex) {
    try {
      return window.katex.renderToString(tex, { throwOnError: false, displayMode: false });
    } catch {
      return `<code>${escapeHtml(tex)}</code>`;
    }
  }
  return `<code>${escapeHtml(tex)}</code>`;
}
