# 网站维护与投稿审核流程 (`site/`)

**保留首页红字声明.** 未经网站所有者明确同意, 不得删除, 改写, 弱化或隐藏中英文声明. 桌面和手机首页均须在标题下直接显示全文. 改版时保留 AI 辅助整理和资料可能不全的说明. 发布前用 Chrome 和 Python Playwright 运行 `python3 site/scripts/check_notice.py`. 检查失败时修复页面, 不要放宽检查或绕过发布流程.

本站所有数学数据与网页展示完全分离, 集中在 `site/data/` 下. 新增具体构造, 构造族, 存在性定理, 不可能性定理或作者时, 不必修改页面排版代码, 只需按下面流程审核并写入对应的 JSON 文件, 总表, 筛选, 定理比较与详情页均会自动更新.

## 一、投稿分类与审核标准

收到外部投稿 (GitHub Issue, Pull Request, 论坛帖子或邮件) 后, 按类型核对以下事项:

1. **具体等分构造**
   - 核对原始出处, 作者署名, 发现或公开日期及代码/图片许可.
   - 整理为标准几何 JSON 放入 `site/data/geometry/<id>.json` (`outer`, `prototype`, `motions`), 运行独立几何核验脚本:
     ```sh
     python3 site/scripts/verify_geometry.py site/data/geometry/<id>.json
     ```
     确认外轮廓为正 $n$ 边形, $k$ 个刚体像面积和等于母图面积, 无顶点越界且内部采样单重覆盖.
   - 同一 $(n, k)$ 可收录多个不同构造, 不覆盖原有记录.
2. **无穷构造族与存在性定理**
   - 核对精确数学条件, 适用范围, 原始公开日期与文献链接. `date` 字段填写成果原始公开发表或提交日期, 不填导入网站的日期.
   - 严格区分状态:
     - 传统人类论文, 公开构造或精确棋盘/解析构造族: `peer_reviewed`, `exact_symbolic` 或 `human_preprint`. 已有明确几何规则或有限棋盘核验的显式构造族归入已核验构造, 不归为 `Lv.0`.
     - 形式化证明 (`Lv.2`, 含可读整理稿则 `Lv.3`): 必须覆盖原始平面几何命题本身, 不接受仅形式化局部引理或含 `sorry` 的版本.
     - 公开 AI 证明稿 (`Lv.1`): 附完整公开稿链接.
     - 未公开证明 (`Lv.0`): 仅用于尚未公开可供检查完整证明的结果.
   - 若覆盖范围可用现有条件表达式描述 (如 `divides_4n`, `explicit_pairs`, `asymptotic_only`), 直接复用 `site/js/coverage.js` 中已有的 `predicate.type`; 若是新的数学条件, 在 `site/js/coverage.js` 的 `evalPredicate` 中增加一条 `case`.
3. **不可能性与受限刚性定理**
   - 严格区分无条件不可分 (`scope: "unconditional"`) 与附加限制下的不可分/刚性 (`scope: "restricted"`, 如限定连通, 闭圆盘, 凸多边形, 三角形或仅保向运动).
   - 尚未形式化或待审的无条件不可分稿标为 `level: "Lv.1"`, 总表会自动以虚线叉号区分.
4. **开放问题与重点未决对**
   - 写入 `site/data/open_problems.json`, 标明已知局部进展, 尚缺环节与原始来源.

## 二、标准入库步骤

1. **登记贡献者 (如为新作者):** 在 `site/data/contributors.json` 新增一条记录, 填写 `id`, 中英文全名与简称 (`name_en`, `name_zh`, `short_en`, `short_zh`), 时期, 简介及主页/来源链接.
   - 同一个图样有多项贡献时, 在原条目的 `contributors` 中保留各方, 在 `credit_roles` 中按贡献者 ID 写明 `role_zh` 和 `role_en`, 并在 `sources` 中附相应出处. 例如 `pentagon-15-analysis-eq7` 分列图例, 滑移反射和等弦推广. 个例的贡献只在对应图样署名.
   - 目录里多人共用一个条目时, 可以在该项分工下用 `name_zh` 和 `name_en` 指定本项涉及的人. 本站仍保留在来源和检索中, 省略本站署名.
2. **写入对应数据文件:**
   - 具体构造 -> `site/data/constructions.json` (及 `site/data/geometry/<id>.json`)
   - 构造族 -> `site/data/families.json`
   - 存在性定理 -> `site/data/existence.json`
   - 不可能性定理 -> `site/data/impossibility.json`
   - 开放问题 -> `site/data/open_problems.json`
3. **更新信息截止日期:** 修改 `site/data/meta.json` 中的 `cutoff_date` (`YYYY-MM-DD`), 首页的「收录说明」日期会自动同步.
4. **运行自动校验:**
   ```sh
   python3 site/scripts/validate_data.py
   ```
   若新增或改动了几何文件, 再跑一次:
   ```sh
   python3 site/scripts/verify_geometry.py site/data/geometry/<id>.json
   ```
   发布前再从仓库根目录运行:
   ```sh
   python3 site/scripts/verify_geometry.py --all
   python3 -B site/scripts/verify_triangle_grid.py
   node site/scripts/verify_table.mjs
   ```
   `verify_geometry.py` 检查浮点图形, 面积和采样覆盖, 不能证明全域单重覆盖. `verify_triangle_grid.py` 用 `lattice` 字段中的整数格点和整份运动核验 Ferudun 与 Mueller 的构造, 并逐顶点核对显示数据. `verify_table.mjs` (Node.js 22.7+) 逐格对照中文 SVG 和网站判定, 前两行只检查制表约定.

   对 OpenAI Codex and Cinna Davis 的正五边形四等分, 从条目所引的固定版本取得原始坐标文件, 只读数据, 不运行外部代码. 例如:
   ```sh
   python3 site/scripts/verify_pentagon.py prototype.txt path/to/exact/Seventy/463.json
   ```
   该脚本在五次单位根生成的数域内验证凸单元方向和有向边相消. 分割线段统计全图连续的共线内界, 支承线可含多段. 连通分支, 内部分支, 拐角和拐角位置均按一份计算, 不把单元的人工细分计为拐角. 只验证给定实例, 不验证一般下界.
5. **本地预览确认:**
   ```sh
   python3 -m http.server 8765 --directory site
   ```
   打开 `http://127.0.0.1:8765/` 检查中英文切换, 总表对应格子, 详情图形和来源链接无误后, 再提交并推送到 GitHub Pages.

## 三、最小 JSON 条目模板

### 新增具体构造 (`site/data/constructions.json`)

```json
{
  "id": "n-k-author-short",
  "n": 7,
  "k": 21,
  "title_en": "Regular Heptagon in 21 Parts · Equilateral Nonagons",
  "title_zh": "正七边形二十一等分 · 等边凹九边形",
  "contributors": ["author-id"],
  "date": "2026-12-28",
  "topology": {
    "connected": true,
    "path_connected": true,
    "simply_connected": true,
    "orientation_preserving": false,
    "closed_components": 1,
    "edge_components": 1,
    "vertices": 9,
    "raw_cells": 1
  },
  "principle_en": "Short factual description of the geometric construction.",
  "principle_zh": "简明客观描述几何构造方法.",
  "verification": {
    "status": "exact_symbolic",
    "algebraic_field": "$\\mathbb{Q}(\\cos(2\\pi/7))$",
    "details_en": "Exact boundary cancellation; viewer sampled by verify_geometry.py.",
    "details_zh": "精确核验边界相消, 另用 verify_geometry.py 抽查显示数据."
  },
  "viewer": {
    "type": "interactive",
    "file": "data/geometry/n-k-author-short.json"
  },
  "sources": [
    {
      "label_en": "Original source",
      "label_zh": "原始出处",
      "url": "https://..."
    }
  ],
  "license_note_en": "Drawn locally from author's public coordinates.",
  "license_note_zh": "依据作者公开坐标本地重绘."
}
```

### 新增构造族或定理 (`site/data/families.json` / `existence.json`)

```json
{
  "id": "fam-short-name",
  "category": "constructive",
  "tier": "human_preprint",
  "name_en": "Short Theorem Name",
  "name_zh": "简短定理名称",
  "statement_en": "Exact mathematical statement.",
  "statement_zh": "精确数学陈述.",
  "scope_en": "$n \\geqslant 3,\\; \\dots$",
  "scope_zh": "$n \\geqslant 3,\\; \\dots$",
  "predicate": { "type": "explicit_pairs", "pairs": [[7, 21]] },
  "method_en": "Concise method summary.",
  "method_zh": "简明方法概述.",
  "complexity_en": "Complexity or component bound.",
  "complexity_zh": "复杂度或分支数说明.",
  "connected": false,
  "simply_connected": false,
  "orientation_preserving": false,
  "contributors": ["author-id"],
  "date": "2026-12-28",
  "sources": [{ "label_en": "Source", "label_zh": "来源", "url": "https://..." }],
  "parametric_generator": null,
  "relations": []
}
```
