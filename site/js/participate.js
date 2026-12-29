import { mountRecords } from "./records.js";

// Settings live on this page only. Never put free text, preferences or names in a URL.
const guide = "assets/participate.txt";
const guideUrl = "https://dtq1997.github.io/polygon-dissection/" + guide;
const options = (labels) => labels.map((s, i) => `<option value="${i}">${s}</option>`).join("");
const goals = [
  ["自由探索", "Open exploration"], ["寻找或简化构造", "Find or simplify a construction"],
  ["证明存在性", "Prove existence"], ["证明不可分", "Prove impossibility"],
  ["研究最优性", "Investigate optimality"], ["独立复核", "Independently check a result"],
  ["形式化已有证明", "Formalize an existing proof"], ["提出或解决中间命题", "Propose or prove a lemma"]
];
const visibility = [
  ["仅自己可见", "Private"], ["只公开题目", "Question only"],
  ["公开阶段进展", "Share progress"], ["只公开最终成果", "Final results only"]
];

function controls(t) {
  return `<section class="join-controls">
    <fieldset><legend>${t("研究对象", "Research topic")}</legend>
      <div class="join-choice">${[["自选问题","Free choice"],["指定一格","One case"],["整族或引理","Family or lemma"]].map(([a,b], i) =>
        `<label><input type="radio" name="scope" value="${i}"><span>${t(a,b)}</span></label>`).join("")}</div>
    </fieldset>
    <div id="join-nk" class="join-pair" hidden>
      <label>${t("边数","Sides")} n<input type="number" name="n" min="3" step="1" value="10" required></label>
      <label>${t("份数","Parts")} k<input type="number" name="k" min="1" step="1" value="8" required></label>
    </div>
    <label id="join-family" hidden>${t("题目或条件", "Question or conditions")}
      <input name="family" maxlength="220" autocomplete="off" placeholder="${t("例如, 正偶数边形的六等分", "e.g. Six parts for even-sided polygons")}">
    </label>
    <div id="join-current"></div>
    <label>${t("研究方向","Goal")}<select name="goal">${options(goals.map(g=>t(...g)))}</select></label>
    <label>${t("准备公开的范围","What to share")}<select name="share">${options(visibility.map(g=>t(...g)))}</select></label>
    <fieldset><legend>${t("合作意愿","Collaboration")}</legend>
      <div class="join-choice"><label><input type="radio" name="collab" value="solo" checked><span>${t("独立探索","Independent")}</span></label>
      <label><input type="radio" name="collab" value="open"><span>${t("欢迎合作","Open to collaboration")}</span></label></div>
    </fieldset>
  </section>`;
}

function layout(t) {
  return `<article class="join">
    <header><h1>${t("参与研究","Participate in the research")}</h1>
    <p>${t("同一问题可以有不同解法. 无需认领, 可以独立研究, 也可以只公开一个希望别人帮忙的步骤.",
      "Different approaches to the same question are welcome. Work independently or invite help with a single step. No reservation needed.")}</p></header>
    <form class="join-top" autocomplete="off">
      ${controls(t)}
      <section class="join-task">
        <h2>${t("把这句话交给你的 AI","Give this prompt to your AI")}</h2>
        <p id="join-prompt" tabindex="0" dir="auto"></p>
        <div class="join-actions">
          <button type="button" class="btn btn-primary" id="join-copy">${t("复制提示词","Copy prompt")}</button>
          <a class="quiet-link" href="${guide}" target="_blank" rel="noopener">${t("完整参与说明","Participation guide")} ↗</a>
        </div>
        <p id="join-copy-status" role="status"></p>
        <p class="join-privacy" id="join-privacy"></p>
        <details><summary>${t("如何留下公开记录","How to share a record")}</summary>
          <p>${t("确认内容后, 让 AI 把 polygon.json 放在你自己的公开 GitHub 仓库根目录, 添加主题 polygon-dissection-research. 也可以直接分享文件. 无需向本站提交合并申请.",
            "After reviewing the draft, put polygon.json at the root of your own public GitHub repository and add the topic polygon-dissection-research. You may also share the file directly. No pull request here is required.")}</p>
          <p>${t("可使用公开昵称. 记录原作者和来源, 注明自己做了哪一步. 暂停或撤回时更新原记录. 公开仓库的历史与他人的副本可能仍保留旧内容.",
            "A public pseudonym is fine. Credit earlier work and describe your contribution. Update your record to pause or withdraw. Public history and copies may retain old content.")}</p>
        </details>
        <details><summary>${t("怎样复核一项结果","How to check a contribution")}</summary>
          <p>${t("构造需给出精确坐标和每一整份的保距变换, 核对覆盖与内部不重叠. 最优性或无解结论要写清限制和穷尽范围. 若提出引理, 说明证明它可以推进哪一步.",
            "For a construction, supply exact coordinates and one isometry per whole part. Check coverage and disjoint interiors. For optimality or impossibility, specify the restrictions and justify completeness. Explain what a proposed lemma would imply.")}</p>
          <p>${t("在 Lean 外搜索参数, 保存可直接核验的数据. 复核时锁定版本, 对照原命题, 检查全部前提和公理. 明确区分一部分通过与整条定理完成.",
            "Search for parameters outside Lean and save the data needed to check them. Pin versions, compare the formal statement with the intended claim, and audit assumptions and axioms. Report partial checks separately.")}</p>
        </details>
      </section>
    </form>
    <section class="join-community">
      <h2>${t("社区进展","Community records")}</h2>
      <p>${t("这里展示参与者自行发布的记录. 署名和结论由发布者提供, 不影响总表. 仅在点击查询时读取公开仓库, 不发送你填写的内容.",
        "Authors supply their own names and claims. Records do not change the atlas. Public repositories are queried on request without sending your form entries.")}</p>
      <div class="join-actions">
        <button type="button" id="join-search" class="btn">${t("查找公开记录", "Find public records")}</button>
        <button type="button" id="join-import" class="btn">${t("读取本地文件", "Open local files")}</button>
        <input type="file" id="join-files" accept=".json,application/json" multiple hidden>
        <a href="https://github.com/search?q=topic%3Apolygon-dissection-research&amp;type=repositories" target="_blank" rel="noopener noreferrer">${t("在 GitHub 查看","Browse GitHub")} ↗</a>
        <label><input type="checkbox" id="join-welcome"> ${t("只看欢迎合作的记录", "Open to collaboration only")}</label>
      </div>
      <p id="join-report" role="status"></p>
      <div id="join-list"></div>
    </section>
  </article>`;
}

function topic(f, t) {
  if (f.scope.value==="1") {
    const n = f.n.valueAsNumber, k = f.k.valueAsNumber;
    const valid = [n,k].every(Number.isSafeInteger) && n>=3 && k>=1;
    if (!valid) return {error:t("请输入整数 n ≥ 3, k ≥ 1.", "Enter integers n ≥ 3, k ≥ 1.")};
    return {pair:[n,k], title:t(`正 ${n} 边形的 ${k} 等分`, `a regular ${n}-gon in ${k} congruent parts`)};
  }
  if (f.scope.value==="2") {
    const question = f.family.value.trim();
    return {family:true, title:question || t("一族正多边形全等分割问题或一个中间命题", "a family or intermediate claim of your choice")};
  }
  return {title:t("一个正多边形全等分割问题", "a regular polygon dissection problem of your choice")};
}

function instruction(f, target, t) {
  const share = Number(f.share.value);
  const action = [
    ["只向我报告进展和依据, 不登记, 不公开", "report progress and obstacles privately, without registering or publishing"],
    ["只在记录中写题目, 不透露方法和进度", "share only the question in the draft, omitting methods and progress"],
    ["在记录中区分已完成和待证的部分", "distinguish established and open steps in the draft"],
    ["仅在有可复核的最终成果时准备记录, 不公开过程", "prepare a draft only for a reproducible final result, keeping working notes private"]
  ][share];
  const open = f.collab.value==="open";
  const work = open ? t("我欢迎合作, 请指出哪里需要帮助", "I welcome collaboration. Identify where help is needed")
    : t("请独立探索, 不读他人尚在进行的研究笔记","Work independently without reading others’ working notes");
  const end = share ? t(`, 按说明拟好 polygon.json (open 为 ${open}) 交我过目, 不代发`, `. Prepare polygon.json (open = ${open}) for my review without publishing it`) : "";
  const goal = Number(f.goal.value);
  const focus = goal ? t(`, 重点是${goals[goal][0]}`, ` (goal: ${goals[goal][1]})`) : "";
  const choose = !target.pair && (!target.family || !f.family.value.trim());
  const subject = choose ? "自选并研究"+target.title : "研究「"+target.title+"」";
  return t(`请参照 ${guideUrl} ${subject}${focus}, 先查已发表的结果并注明出处. ${work}, ${t(...action)}${end}.`,
    `Follow ${guideUrl} to study ${target.title}${focus}. Check and credit prior work. ${work}, then ${t(...action)}${end}.`);
}

function showContext(box, target, lang, t, status) {
  box.replaceChildren();
  if (target.error) { box.textContent=target.error; return; }
  const a=document.createElement("a");
  a.className="quiet-link";
  if (target.pair) {
    const [n,k]=target.pair;
    if (Math.max(n,k)>100) {
      box.textContent=t("超出网页表格范围, 仍可参与.", "Outside the displayed table. Contributions are welcome.");
      return;
    }
    a.href=`#/table?lang=${lang}&n=${n}&k=${k}`;
    a.textContent=`${t("查看总表","Atlas entry")} · ${status(n,k)} →`;
  } else {
    const family=target.family;
    a.href=`#/${family ? "theorems":"open-problems"}?lang=${lang}`;
    a.textContent=family ? t("查看已有定理 →", "Browse theorems →") : t("查看开放问题 →", "Browse open problems →");
  }
  box.append(a);
}

export function renderParticipation(root, lang, status) {
  const t=(zh,en)=>lang==="zh"?zh:en;
  const query = new URLSearchParams(location.hash.split("?")[1]);
  const old = root.querySelector(".join-top");
  const saved = old && old.dataset.origin===location.hash ? new FormData(old) : null;
  root.innerHTML=layout(t);
  const $=id=>root.querySelector("#join-"+id);
  const form=root.querySelector(".join-top"), f=form.elements;
  form.dataset.origin=location.hash;
  form.addEventListener("submit", e=>e.preventDefault());
  f.scope.value="0";
  if (query.has("n") && query.has("k")) {
    f.scope.value="1";
    f.n.value=query.get("n");
    f.k.value=query.get("k");
  }
  if (saved) for (const [name,value] of saved) f.namedItem(name).value=value;
  const records=mountRecords($,t,lang);
  function update() {
    $("nk").hidden=f.scope.value!=="1";
    $("family").hidden=f.scope.value!=="2";
    const target=topic(f,t);
    showContext($("current"),target,lang,t,status);
    $("copy").disabled=!!target.error;
    $("prompt").textContent=target.error || instruction(f,target,t);
    $("copy-status").textContent="";
    $("privacy").textContent=f.share.value==="0"
      ? t("本站不保存草稿. 你把提示词发给 AI 后, 它才能看到题目.",
          "The prompt stays on this page until you share it with your AI. This site saves no draft and contacts no one.")
      : t("这只会要求 AI 准备草稿. 确认署名、出处和可公开范围后, 再决定是否发布.",
          "This requests a draft only. Review names, sources and disclosure before choosing whether to publish.");
    records.filter(target);
  }
  form.addEventListener("input",update);
  const feedback=$("copy-status"), prompt=$("prompt");
  $("copy").onclick=async()=>{
    const value=prompt.textContent;
    try {
      await navigator.clipboard.writeText(value);
      if (prompt.textContent===value) feedback.textContent=t("已复制, 可粘贴给你的 AI.", "Copied. Paste it into your AI.");
    } catch {
      if (!prompt.isConnected || value!==prompt.textContent) return;
      const range=document.createRange();
      range.selectNodeContents(prompt);
      const selection=window.getSelection();
      selection.removeAllRanges(); selection.addRange(range);
      feedback.textContent=t("已选中提示词, 请手动复制.", "Prompt selected. Copy the selected text.");
    }
  };
  update();
  return records.dispose;
}
