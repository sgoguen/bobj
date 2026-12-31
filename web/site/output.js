/* Turns what the interpreter reports for one item into HTML.
   Uses no state of the page, so that it can also be tested in Node. */
"use strict";
const Output = (() => {
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
const clip = (s, n = 70) => { s = s.replace(/\s+/g, " ").trim(); return s.length > n ? s.slice(0, n - 1) + "…" : s; };
const plural = (n, w) => `${n.toLocaleString("en")} ${/y$/.test(w) && n !== 1 ? w.slice(0, -1) + "ies" : w + (n === 1 ? "" : "s")}`;
const squeeze = (s) => s.replace(/\s+/g, " ").trim();

/* ---------- names ---------- */
// "(N:NIND)" is the parameter N, seen from inside of the module
function plain(name) {
  let out = "", i = 0;
  while (i < name.length) {
    const m = /^\(([^\s():[\]]+):/.exec(name.slice(i));
    if (!m) { out += name[i++]; continue; }
    let depth = 0, j = i;
    do { if (name[j] === "(") depth++; else if (name[j] === ")") depth--; j++; } while (depth && j < name.length);
    out += m[1]; i = j;
  }
  return out;
}
const opName = (s) => squeeze(s).replace(/(\S) _(?= |$)/g, "$1_").replace(/(^| )_ (?=\S)/g, "$1_").replace(/_ _/g, "__");
const isParam = (name) => /^\([^\s():[\]]+:/.test(name);
const changed = (maps) => maps.filter(([, a, b]) => squeeze(a) !== squeeze(b));
const mapText = (maps) => maps.map(([, a, b]) => `${squeeze(a)} ↦ ${squeeze(b)}`).join(", ");
// what a use of a parameterized module looks like: G[x ↦ 0]
// "names" are those that another copy changes, so that x ↦ x is shown beside x ↦ 0
const useText = (spec, names = []) => plain(spec.main) + (spec.args.length ? `[${spec.args.map((a) => {
  const diff = changed(a.maps), rest = names.filter((n) => !diff.some((m) => squeeze(m[1]) === n));
  return plain(a.name) || [mapText(diff), ...rest.map((n) => `${n} ↦ ${n}`)].filter(Boolean).join(", ") || "itself";
}).join(", ")}]` : "");
const namesIn = (listOfMaps) => [...new Set(listOfMaps.flatMap((m) => changed(m).map((x) => squeeze(x[1]))))];

/* ---------- reading BOBJ's text ---------- */
const TROUBLE = /^(Errors at the following|Unknown |There are \d+ parses|No parse|no parse|multiple parsing|stack overflow|Encountered )/;
function parse(item) {
  const text = item.out.replace(/^=+\n/, ""), v = { key: item.key, errors: [], echo: "", term: null, sort: "", raw: "", warnings: [] };
  const lines = text.replace(/\s+$/, "").split("\n");
  while (/^Warning/.test(lines[0] || "")) {
    const at = /^Warning at line (\d+):/.exec(lines[0]);
    if (!at) { v.warnings.push([item.line, lines.shift().replace(/^Warning: /, "")]); continue; }
    lines.shift();
    let end = lines.findIndex((l) => /^=+$/.test(l)); if (end < 0) end = lines.length;
    v.warnings.push([+at[1], squeeze(lines.splice(0, end + 1).filter((l) => !/^=+$/.test(l)).join(" "))]);
  }
  if (/^(c-)?reduce in /.test(lines[0] || "")) {
    let i = 1;
    while (i < lines.length && !/^(result |result: |stack overflow|using cobasis|reduced to|rewrite time|c-rewrite time)/.test(lines[i])) i++;
    v.echo = squeeze(lines.slice(0, i).join(" "));
    const rest = lines.slice(i).filter((l) => !/^(c-)?rewrite time/.test(l));
    const at = rest.findIndex((l) => /^result[ :]/.test(l));
    if (at >= 0) {
      const m = /^result(?: (.+?))?: ([^]*)$/.exec(rest.slice(at).join("\n"));
      v.sort = m[1] || ""; v.term = squeeze(m[2]);
    }
    v.raw = rest.slice(0, at < 0 ? rest.length : at).join("\n");
  } else v.raw = lines.join("\n");
  const bad = item.failed || TROUBLE.test(v.raw);
  if (bad) {
    let t = v.raw.replace(/\n +/g, " ").trim(), line = item.line, col = 0;
    const m = /\s*,? at line (\d+)(?:,? ?column (\d+))?\.?\s*$/.exec(t) || /\bat line (\d+)(?:,? column (\d+))?/.exec(t);
    if (m) { line = +m[1]; col = +(m[2] || 0); if (t.endsWith(m[0])) t = t.slice(0, -m[0].length); }
    t = t.replace(/\s*Was expecting[^]*/, "").replace(/,? when parsing "[^]*$/, "").trim();
    if (/^multiple parsing/.test(t)) t = "This can be read in more than one way. Add parentheses.\n" + v.raw.replace(/^multiple.*\n|^-+\n?|^at line.*$/gm, "\n").replace(/\n{3,}/g, "\n\n").trim();
    if (/^stack overflow/.test(t)) t = "This nests too deeply. The reduction may be endless.";
    v.errors.push({ kind: "error", line, col, text: t[0] ? t[0].toUpperCase() + t.slice(1) : "This could not be read." });
    v.raw = "";
  }
  for (const [line, text] of v.warnings) if (!/is closed$/.test(text)) v.errors.push({ kind: "warning", line, col: 0, text });
  return v;
}

/* ---------- one line for the editor ---------- */
function ghost(item, v) {
  if (v.errors.length) return [clip(v.errors[0].text), v.errors[0].kind === "error" ? "err" : "wrn"];
  if (v.key === "cred") return ["⟶ " + (v.term === "true" ? "true, no observation tells them apart" : "false, not shown"), ""];
  if (v.term != null) return ["⟶ " + clip(v.term, 48), ""];
  if (/^(apply|start)$/.test(v.key)) { const m = /^(?:result|start): (.*)$/m.exec(v.raw); if (m) return ["⟶ " + clip(m[1], 48), ""]; }
  if (item.key === "make" && item.module && item.module.params.length) return ["still waits for " + item.module.params.map((p) => p.n).join(", "), ""];
  return null;
}

/* ---------- pieces ---------- */
const big = (t) => `<p class="big${t.length > 120 ? " long" : ""}">${esc(t)}</p>`;
const from = (home, line) => (line ? `<button class="src" data-line="${line}">${esc(plain(home))}, line ${line}</button>` : home ? esc(plain(home)) : "");
const binds = (bs) => (bs.length ? `<span class="sb">with ${bs.map(([x, t]) => `${esc(x)} = ${esc(squeeze(t))}`).join(", &ensp;")}</span>` : "");

/* ---------- the reduction inspector ---------- */
function tree(nodes) {
  const root = { kids: [] }, stack = [root];
  for (const n of nodes) {
    const x = { ...n, kids: [] };
    while (stack.length > 1 && stack.at(-1).d >= n.d) stack.pop();
    stack.at(-1).kids.push(x); stack.push(x);
  }
  return root.kids;
}
const count = (kids) => kids.reduce((a, k) => a + 1 + count(k.kids), 0);
function step(x, depth) {
  const inner = x.kids.length ? `<details${depth < 2 ? " open" : ""}><summary>${plural(count(x.kids), "step")} inside${x.i !== x.r || x.k !== "eq" ? `, giving <code>${esc(clip(x.r, 60))}</code>` : ""}</summary>${ladder(x.kids, depth + 1)}</details>` : "";
  if (x.k === "compare") return `<li><div><div class="t">compare ${esc(x.t)} <b>⟶</b> ${esc(x.r)}</div><span class="eq">both sides are reduced, then compared</span>${inner}</div></li>`;
  if (x.k === "seen") return `<li><div><div class="t">${esc(x.t)} <b>⟶</b> ${esc(x.r)}</div><span class="eq">known from before</span></div></li>`;
  if (x.k === "builtin") return `<li><div><div class="t">${esc(x.t)} <b>⟶</b> ${esc(x.r)}</div><span class="eq">built in</span></div></li>`;
  return `<li><div><div class="t">${esc(x.t)} <b>⟶</b> ${esc(x.i || x.r)}</div><span class="eq">${esc(x.q)} ${from(x.h, x.l)}</span>${binds(x.s)}${inner}</div></li>`;
}
const ladder = (kids, depth) => `<ol class="steps">${kids.map((k) => step(k, depth)).join("")}</ol>`;
function steps(item) {
  if (!item.steps || !item.steps.length) return "";
  const list = item.steps.slice(0, 400), n = item.rewrites;
  // the whole term after each of the outer steps
  const way = tree(list);
  return `<h3>How it got there</h3>${ladder(way, 0)}${item.more || item.steps.length > 400 ? `<p class="meta">Only the first ${list.length} steps of ${n.toLocaleString("en")} are shown.</p>` : ""}`;
}

/* ---------- circular coinductive rewriting ---------- */
function circle(log) {
  const rows = [];
  for (const block of log.split(/\n-{10,}\n?/)) {
    const b = block.trim(); if (!b) continue;
    let m;
    if ((m = /^add rule (\(C\d+\)) : ([^]*)$/.exec(b))) rows.push(`<li class="rule"><div><b>${m[1]}</b> ${esc(squeeze(m[2]))}<span class="eq">kept as a hypothesis, to be used only below an observation</span></div></li>`);
    else if ((m = /^target is: ([^]*?)\nexpand by: op (.*?) : .*\n([^]*)$/.exec(b))) {
      const rest = m[3], ok = /: true\b/.test(rest), nf = /nf: ([^]*)$/.exec(rest), by = /using (\(C\d+\))/.exec(rest);
      const result = squeeze(rest.replace(/\n\s*nf: [^]*$/, "").replace(/^(reduced to|deduced using \(C\d+\)(?:, \(C\d+\))*) ?: /, ""));
      rows.push(`<li><div><b>look at ${esc(squeeze(m[2].replace(/_/g, "")))}</b> <span class="eq">of ${esc(squeeze(m[1]))}</span><div class="t">${ok ? `the same${nf ? `: ${esc(squeeze(nf[1]))}` : ""}${by ? `, by ${by[1]}` : ""}` : `left to show: ${esc(result)}`}</div></div></li>`);
    } else if ((m = /^reduced to: ([^]*)$/.exec(b))) rows.push(`<li><div><b>to show</b><div class="t">${esc(squeeze(m[1]))}</div></div></li>`);
    else rows.push(`<li><div><div class="t">${esc(b)}</div></div></li>`);
  }
  return rows.length ? `<h3>Round the circle</h3><ol class="steps">${rows.join("")}</ol>` : "";
}

/* ---------- the module inspector ---------- */
const KIND = ["object (initial meaning)", "theory (any model)", "behavioral theory"];
const row = (k, xs) => (xs.length ? `<dt>${k}</dt><dd>${xs.map((x) => `<div>${x}</div>`).join("")}</dd>` : "");
const eqList = (eqs, total, lineText) => `<ul class="eqs">${eqs.map((e) => {
  const src = e.l && lineText ? lineText(e.l) : "", told = src && squeeze(src).replace(/\s*\.?\s*(\*\*\*.*)?$/, "").replace(/ /g, "") !== e.t.replace(/ /g, "");
  return `<li><span class="t">${esc(e.t)}</span><span class="eq">${from(e.h, e.l)}${told && /(\blet\b|\.[A-Z]|\bl\b|\br\b)/.test(src) ? ` written as <code>${esc(clip(src.replace(/\*\*\*.*/, ""), 90))}</code>` : ""}</span></li>`;
}).join("")}</ul>${total > eqs.length ? `<p class="meta">${plural(total - eqs.length, "more equation")} not shown.</p>` : ""}`;
const group = (params) => { const g = []; for (const p of params) (g[p.g] ||= []).push(`${p.n} :: ${plain(p.t)}`); return g.filter(Boolean).map((x) => `[${x.join(", ")}]`).join(" "); };

function moduleView(m, item, ctx, made) {
  const twice = new Set(m.ops.map((o) => o.n).filter((n, i, l) => l.indexOf(n) !== i));
  const op = (o) => `${esc(opName(o.n))}${twice.has(o.n) && !/^(NAT|INT|BOOL|QID|TRUTH)/.test(o.m) ? ` <i>of ${esc(plain(o.m))}</i>` : ""} : ${o.d.length ? esc(o.d.join(" ")) + " " : ""}→ ${esc(o.r)}${o.a ? ` <i>${esc(o.a)}</i>` : ""}`;
  // the copies "pr B is G[...]" in the order in which they were made
  const insts = (item.insts || []).filter((i) => i.depth === 0), used = new Set();
  const imports = m.imports.map(([k, { a, n }]) => {
    let text = plain(n);
    if (/\[\]$/.test(n)) {
      const i = insts.find((i) => i.name === n && !used.has(i)); used.add(i);
      if (i) text = useText({ main: i.of, args: i.args.map((x) => ({ name: "", maps: x.maps })) }, namesIn(insts.filter((k) => k.of === i.of).flatMap((k) => k.args.map((x) => x.maps))));
    }
    return (a ? `<b>${esc(a)}</b> = ` : "") + esc(text) + (k === "protecting" ? "" : ` <i>${k}</i>`);
  });
  const key = (e) => e.l + e.t, own = new Set(item.key === "make" ? instances(item).slice(0, 1).flatMap((i) => i.eqs.map(key)) : []), rest = m.eqs.filter((e) => !own.has(key(e)));
  const hidden = m.sorts.filter((s) => s.h).map((s) => esc(s.n)), seen = m.sorts.filter((s) => !s.h).map((s) => esc(s.n));
  return `<p class="big">${esc(plain(m.name))}</p><p class="meta">${KIND[m.ty] || "module"}${m.neqs ? " with " + plural(m.neqs, "equation") : ""}</p>
    ${m.params.length ? `<p class="open">${item.key === "make" ? "Still open" : "Parameters"}: <code>${esc(group(m.params))}</code></p>` : ""}
    ${item.key === "make" ? made : ""}
    ${item.key === "make" && made ? "<h3>What came out</h3>" : ""}<dl>${row("imports", imports)}${row(hidden.length ? "visible sorts" : "sorts", seen.length ? [seen.join(", ")] : [])}${row("hidden sorts", hidden.length ? [hidden.join(", ")] : [])}
    ${row("subsorts", m.subsorts.map((x) => esc(x.replace(/^subsorts? | \.$/g, ""))))}${row("operations", m.ops.map(op))}</dl>
    ${rest.length ? `<h3>${own.size ? "Equations it brought along" : "Equations"}<span>${m.neqs - (m.eqs.length - rest.length)}</span></h3>${eqList(rest, m.neqs - (m.eqs.length - rest.length), ctx.lineText)}` : ""}${item.key === "make" ? "" : made}`;
}

/* ---------- the higher-order module inspector ---------- */
function mapping(maps, all) {
  const diff = changed(maps), same = maps.length - diff.length;
  const line = ([k, a, b]) => `<div>${k === "sort" ? "sort " : ""}${esc(opName(a))} <b>↦</b> ${esc(opName(b))}</div>`;
  if (!diff.length) return `<div class="maps"><span class="eq">every name stands for itself</span></div>`;
  return `<div class="maps">${diff.map(line).join("")}${same && !all ? `<span class="eq">${plural(same, "other name")} unchanged</span>` : ""}</div>`;
}
function copies(inst) {
  // parts made from one and the same argument stand side by side
  const by = new Map();
  for (const p of inst.parts) { const k = p.spec.main; if (!by.has(k)) by.set(k, []); by.get(k).push(p); }
  let h = "";
  for (const [main, parts] of by) {
    const arg = inst.args.find((a) => a.p === main);
    if (!arg) continue;
    const names = [...new Set(parts.flatMap((p) => p.maps.map(([k, a]) => k + " " + a)))], open = namesIn(parts.flatMap((p) => p.spec.args.map((a) => a.maps)));
    const what = plain(arg.v || arg.m);
    h += `<h3>${parts.length > 1 ? `${esc(main)} is used ${parts.length} times` : `${esc(main)} is used once`}</h3>
      <p class="meta">${esc(main)} stands for ${esc(what)}. Each use puts something else in its open place.</p>
      <div class="wide"><table><tr><td></td>${parts.map((p) => `<th scope="col">${esc(p.a || useText(p.spec, open))}<span>${esc(p.a ? useText(p.spec, open) : "")}</span></th>`).join("")}</tr>
      ${names.map((n) => `<tr><th scope="row">${esc(opName(n.replace(/^op /, "")))}</th>${parts.map((p) => { const m = p.maps.find(([k, a]) => k + " " + a === n); return `<td>${m ? esc(squeeze(m[2])) : "<i>itself</i>"}</td>`; }).join("")}</tr>`).join("")}
      </table></div>`;
  }
  return h;
}
function instance(inst, ctx) {
  const args = inst.args.map((a) => `<li><p class="arg"><b>${esc(a.p)}</b> :: ${esc(plain(a.t))} <b>←</b> ${esc(plain(a.v || a.m))}${a.v && plain(a.v) !== plain(a.m) ? ` <span class="eq">a view to ${esc(plain(a.m))}</span>` : ""}</p>${mapping(a.maps)}</li>`).join("");
  return `<h3>Built from ${esc(plain(inst.of))}</h3><ul class="args">${args}</ul>${copies(inst)}
    ${inst.eqs.length ? `<h3>Equations of ${esc(plain(inst.of))}, filled in</h3>${eqList(inst.eqs, 0, ctx.lineText)}` : ""}`;
}
const instances = (item) => {
  const seen = new Set();
  return (item.insts || []).filter((i) => i.depth === 0 && !isParam(i.of) && !i.args.some((a) => isParam(a.m) || /^\(/.test(a.v))).reverse().filter((i) => !seen.has(i.name) && seen.add(i.name));
};

function viewView(v) {
  const given = v.maps.filter((m) => m[3]), auto = v.maps.filter((m) => !m[3]);
  const list = (xs) => `<div class="maps">${xs.map(([k, a, b]) => `<div>${k === "sort" ? "sort " : ""}${esc(opName(a))} <b>↦</b> ${esc(opName(b))}</div>`).join("")}</div>`;
  return `<p class="big">${esc(v.name || "view")}</p><p class="meta">view from ${esc(plain(v.from))} to ${esc(plain(v.to))}</p>
    ${v.params.length ? `<p class="open">Parameters: <code>${esc(plain(v.params.join(", ")))}</code></p>` : ""}
    ${given.length ? `<h3>Given</h3>${list(given)}` : ""}${auto.length ? `<h3>Found by name</h3>${list(auto)}` : ""}
    <p class="meta">BOBJ checks that sorts and operations fit. It does not check that the equations of ${esc(plain(v.from))} hold.</p>`;
}

/* ---------- the panel ---------- */
// ctx.lineText(n) gives a line of the document
function render(item, v, ctx = {}) {
  let h = v.errors.map((e) => `<p class="msg ${e.kind === "error" ? "bad" : "warn"}">${esc(e.text)}</p>`).join("");
  if (v.echo) h += `<p class="in">${esc(v.echo)}</p>`;
  if (v.key === "cred" && v.term != null) {
    h += big(v.term) + `<p class="meta">${v.term === "true" ? "No observation can tell the two sides apart." : "Not shown. The two sides may differ, or the method was not strong enough."}</p>`;
    const by = [...v.raw.matchAll(/^ {3}op (.+?) : /gm)].map((m) => squeeze(m[1].replace(/_/g, " ")));
    for (const m of (item.log || "").matchAll(/^expand by: op (.+?) : /gm)) by.push(squeeze(m[1].replace(/_/g, " ")));
    if (by.length) h += `<p class="meta">Observations: <code>${esc([...new Set(by)].join(", "))}</code></p>`;
    if (item.log) h += circle(item.log);
  } else {
    if (v.term != null) h += big(v.term) + `<p class="meta">${[v.sort && `sort ${esc(v.sort)}`, plural(item.rewrites, "rewrite")].filter(Boolean).join(", ")}</p>`;
    const made = instances(item).map((i, k) => (item.key === "make" && !k ? instance(i, ctx) : `<details><summary>How ${esc(plain(i.name))} was built</summary>${instance(i, ctx)}</details>`)).join("");
    if (item.module) h += moduleView(item.module, item, ctx, made);
    else if (item.view) h += viewView(item.view) + made;
    h += steps(item);
    if (!item.module && !item.view) h += made;
    if (v.raw && !item.module && !item.view && !/^(op|ops|eq|cq|var|vars|let|close|open)\b/.test(v.raw)) h += `<p class="msg">${esc(v.raw.replace(/^(parse )?time: .*\n/gm, ""))}</p>`;
    else if (v.raw && !item.module && !item.view) h += `<p class="meta">Added to the open module: <code>${esc(squeeze(v.raw))}</code></p>`.replace(/Added.*?<code>close<\/code>/, "Closed. What was added is forgotten.");
  }
  return h || `<p class="meta">${esc(item.key)}: done, nothing to show.</p>`;
}
return { parse, ghost, render, esc, clip, plural, plain };
})();
if (typeof module !== "undefined") module.exports = Output;
