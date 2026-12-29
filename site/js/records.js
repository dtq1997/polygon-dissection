// Only fetch public GitHub metadata and a single, fixed file per repository.
// The reader neither follows links in records nor executes contributor code.
const topic="polygon-dissection-research";
const api="https://api.github.com";
const limit=128*1024;
const states=new Map([
  ["work",["研究中","In progress"]], ["result",["报告结果","Result reported"]],
  ["review",["复核记录","Review"]], ["paused",["已暂停","Paused"]], ["withdrawn",["已撤回","Withdrawn"]]
]);
const text=(s,max)=>typeof s==="string" && !!s.trim() && s.length<=max && !/\p{C}/u.test(s);
const pair=p=>Array.isArray(p) && p.length===2 && p.every(Number.isSafeInteger) && p[0]>=3 && p[1]>=1;
function link(s) {
  if (!text(s,1000) || !/^https:\/\/[^/]/i.test(s) || /[\s\\]/.test(s)) return false;
  try {
    const u=new URL(s);
    return u.protocol==="https:" && !!u.hostname && !u.username && !u.password;
  } catch { return false; }
}

function valid(r) {
  if (!r || !states.has(r.state) || !text(r.by,100) || !text(r.note,500) || typeof r.open!=="boolean") return false;
  if (!text(r.date,10) || !/^\d{4}-\d\d-\d\d$/.test(r.date) || !Number.isFinite(Date.parse(r.date))) return false;
  if (new Date(r.date).toISOString().slice(0,10)!==r.date) return false;
  if ("case" in r) {
    if (!pair(r.case) || "family" in r || "examples" in r) return false;
  } else {
    if (!text(r.family,220)) return false;
    if ("examples" in r && !(Array.isArray(r.examples) && r.examples.every(pair))) return false;
  }
  if (["result","review"].includes(r.state) || "evidence" in r) {
    if (!link(r.evidence)) return false;
  }
  return !("based_on" in r) || (Array.isArray(r.based_on) && r.based_on.length<=20 && r.based_on.every(link));
}

export function parseRecords(bytes) {
  if (bytes.length>limit) throw Error("size");
  const entries=JSON.parse(new TextDecoder("utf-8",{fatal:true}).decode(bytes));
  if (!Array.isArray(entries) || entries.length>200) throw Error("format");
  const rows=entries.filter(valid);
  return {rows, rejected:entries.length-rows.length};
}

async function request(path, signal) {
  const res=await fetch(api+path,{signal,credentials:"omit",referrerPolicy:"no-referrer",redirect:"error",cache:"no-store"});
  if (!res.ok) throw Error([403,429].includes(res.status)?"rate":"http");
  if (!res.headers.get("content-type")?.includes("application/json")) throw Error("format");
  const raw=await res.text();
  if (raw.length>512*1024) throw Error("size");
  return JSON.parse(raw);
}

async function readRepo(name, signal) {
  if (!/^[a-z\d][a-z\d-]{0,38}\/[a-z\d._-]{1,100}$/i.test(name) || /\/\.{1,2}$/.test(name)) throw Error("name");
  const obj=await request(`/repos/${name}/contents/polygon.json`,signal);
  if (obj.type!=="file" || obj.encoding!=="base64" || obj.size>limit || !/^[a-f0-9]{40}$/.test(obj.sha)) throw Error("format");
  const bytes=Uint8Array.from(atob(obj.content),c=>c.charCodeAt(0));
  return {...parseRecords(bytes), name, href:"https://github.com/"+name, version:api+"/repos/"+name+"/git/blobs/"+obj.sha};
}

async function findSources(signal) {
  const page=await request("/search/repositories?q=topic%3A"+topic+"+is%3Apublic+fork%3Afalse&per_page=12", signal);
  if (!Array.isArray(page.items)) throw Error("format");
  const sources=[], errors=[];
  // Keep a slow or malformed repository from hiding another participant's work.
  for (let i=0;i<page.items.length && !signal.aborted;i+=4) {
    const group=page.items.slice(i,i+4);
    const results=await Promise.allSettled(group.map(item=>readRepo(item.full_name,signal)));
    for (const item of results) {
      if (item.status==="fulfilled") sources.push(item.value);
      else errors.push(item.reason.message);
    }
  }
  return {sources,errors,partial:page.incomplete_results || page.total_count>page.items.length || signal.aborted};
}

async function readFiles(files) {
  const sources=[],errors=[];
  for (const file of files.slice(0,12)) {
    try {
      if (file.size>limit) throw Error("size");
      sources.push({...parseRecords(new Uint8Array(await file.arrayBuffer())),name:file.name});
    } catch { errors.push("format"); }
  }
  return {sources,errors,partial:files.length>12};
}

function append(host, tag, value, url) {
  const el=document.createElement(tag);
  el.textContent=value;
  if (url) {
    el.href=url;
    el.target="_blank";
    el.rel="noopener noreferrer nofollow";
  }
  host.append(el);
  return el;
}

function showRow(host, entry, t, lang) {
  const {r, sources}=entry;
  const el=append(host,"article","");
  const label=r.case ? `(${r.case.join(", ")})` : r.family;
  const head=append(el,"div","");
  if (r.case && Math.max(...r.case)<=100) {
    const a=append(head,"a",label);
    a.href=`#/table?lang=${lang}&n=${r.case[0]}&k=${r.case[1]}`;
  } else append(head,"strong",label);
  append(head,"span",t(...states.get(r.state)));
  if (r.open && !["withdrawn","paused"].includes(r.state)) append(head,"span",t("欢迎合作","Open to collaboration"));
  append(el,"small",r.by+" · "+r.date);
  if (r.state!=="withdrawn") {
    append(el,"p",r.note);
    const links=append(el,"div","");
    if (r.evidence) append(links,"a",t("材料","Evidence")+" · "+new URL(r.evidence).hostname+" ↗",r.evidence);
    for (const url of r.based_on || []) append(links,"a",t("依据","Source")+" · "+new URL(url).hostname+" ↗",url);
  }
  for (const source of sources) {
    const foot=append(el,"small",source.href?t("发布仓库 ","Repository "):t("本地文件 ","Local file "));
    append(foot,source.href?"a":"span",source.name,source.href);
    if (source.version) append(foot,"a"," · "+t("文件版本","File version")+" ↗",source.version);
  }
}

function matching(sources, target, onlyOpen) {
  const rows=new Map();
  for (const source of sources) {
    for (const r of source.rows) {
      if (onlyOpen && (!r.open || ["paused","withdrawn"].includes(r.state))) continue;
      if (target.pair && ![r.case,...(r.examples||[])].some(p=>p && p[0]===target.pair[0] && p[1]===target.pair[1])) continue;
      if (target.family && !r.family) continue;
      const key=JSON.stringify(r,Object.keys(r).sort());
      if (!rows.has(key)) rows.set(key,{r,sources:new Set()});
      rows.get(key).sources.add(source);
    }
  }
  return [...rows.values()].sort((a,b)=>b.r.date.localeCompare(a.r.date));
}

function errorText(type,t) {
  if (type==="timeout") return t("查询超时.", "Request timed out.");
  if (type==="rate") return t("GitHub 暂时限制了访问.", "GitHub limited access.");
  if (type==="network") return t("无法连接 GitHub.", "Cannot reach GitHub.");
  return t("无法读取公开目录.", "Could not read the public index.");
}

export function mountRecords($,t,lang) {
  const search=$("search"), load=$("import"), input=$("files"), welcome=$("welcome");
  const report=$("report"), list=$("list");
  let current, activity, target, count=12;
  function paint() {
    list.replaceChildren();
    if (!current || activity) return;
    if (target.error) { report.textContent=target.error; return; }
    const {sources,errors,partial}=current;
    const dropped=sources.reduce((n,x)=>n+x.rejected,0);
    const rows=matching(sources,target,welcome.checked);
    const scope=target.pair?`(${target.pair.join(", ")})`:target.family?t("全部整族和引理","All families and lemmas"):t("全部题目","All topics");
    report.textContent=[scope,t(`本次匹配 ${rows.length} 条`,`${rows.length} matches`),
      current.local?t("仅本地文件","Local files only"):t("公开检索可能有遗漏","Public search may miss records"),
      partial?t("只读到部分来源","Partial results"):"",
      errors.length?t(`${errors.length} 个来源未读到`,`${errors.length} unread sources`):"",
      errors.includes("rate")?errorText("rate",t):"",
      dropped?t(`忽略 ${dropped} 条格式有误的记录`,`${dropped} malformed records ignored`):""].filter(Boolean).join(" · ");
    for (const row of rows.slice(0,count)) showRow(list,row,t,lang);
    if (rows.length>count) {
      const more=append(list,"button",t("查看更多","Show more"));
      more.className="btn"; more.onclick=()=>{count+=12;paint();};
    }
  }
  async function refresh(files) {
    if (activity) return;
    const c=new AbortController();
    activity=c;
    const timer=setTimeout(()=>c.abort(),12000);
    load.disabled=search.disabled=true;
    current=null;
    list.replaceChildren();
    report.textContent=files?t("正在读取文件…","Reading files…"):t("正在查询公开仓库…","Checking public repositories…");
    try {
      const data=files?await readFiles(files):await findSources(c.signal);
      current={...data,local:!!files};
      count=12;
    } catch(e) {
      const type=c.signal.aborted?"timeout":e instanceof TypeError?"network":e.message;
      report.textContent=errorText(type,t)+t(" 可改用本地文件.", " You can open local files instead.");
    } finally {
      clearTimeout(timer);
      load.disabled=search.disabled=false;
      activity=null;
      if (report.isConnected) paint();
    }
  }
  search.onclick=()=>refresh();
  load.onclick=()=>input.click();
  input.onchange=()=>{
    if (input.files.length) refresh([...input.files]);
    input.value="";
  };
  welcome.onchange=()=>{count=12;paint();};
  return {filter(next){target=next;count=12;paint();}, dispose(){activity?.abort();}};
}
