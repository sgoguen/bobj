"use strict";
{
const { parse, ghost, render, esc, clip, plural } = Output;
const $ = (s) => document.querySelector(s);
const store = {
  get(k) { try { return localStorage.getItem("bobj:" + k); } catch { return null; } },
  set(k, v) { try { v == null ? localStorage.removeItem("bobj:" + k) : localStorage.setItem("bobj:" + k, v); } catch {} },
};
const TIME_LIMIT = 10000;

/* ---------- documents ---------- */
let groups = [], library = new Map(), title = new Map(), file = "01-sorts";
const saved = (n) => store.get("doc:" + n);
const textOf = (n) => saved(n) ?? library.get(n) ?? "";
const scratch = () => (store.get("scratch") || "").split("\n").filter(Boolean);
const known = (n) => library.has(n) || scratch().includes(n);

function fillPicker() {
  const link = (n) => `<a href="#${encodeURIComponent(n)}"${n === file ? ' aria-current="page"' : ""}>${esc(title.get(n) || n)}${library.has(n) && saved(n) != null ? " (edited)" : ""}</a>`;
  $("#parts").innerHTML = groups.map((g) => `<section><h3>${esc(g.group)}</h3><p>${esc(g.about)}</p>${g.files.map((f) => link(f.name)).join("")}</section>`).join("") +
    (scratch().length ? `<section><h3>Yours</h3><p>Kept in this browser only.</p>${scratch().map(link).join("")}</section>` : "");
  $("#title").textContent = (title.get(file) || file) + (library.has(file) && saved(file) != null ? " (edited)" : "");
  document.title = (title.get(file) || file) + " | Learn BOBJ live";
  $("#reset").hidden = !(library.has(file) && saved(file) != null);
  $("#copy").hidden = !library.has(file);
  const names = [...library.keys()], at = names.indexOf(file);
  for (const [id, n] of [["#prev", names[at - 1]], ["#next", names[at + 1]]]) {
    $(id).hidden = at < 0 || !n; $(id).dataset.file = n || ""; $(id).title = n ? title.get(n) : "";
  }
}

/* ---------- interpreter ---------- */
let worker = null, wasm = null, ready = false, runId = 0, stopped = null, beat = 0;
let results = [], live = [], running = false, reached = 0, startedAt = 0, sentSrc = "", sentLines = [];

function boot() {
  ready = false;
  worker?.terminate();
  worker = new Worker("worker.js");
  worker.onmessage = onWorker;
  worker.onerror = (e) => { status("The interpreter failed to load"); console.error(e.message); };
  worker.postMessage({ type: "init", wasm: wasm.slice(0) });
}

function run() {
  if (!wasm) return;
  const src = view.state.doc.toString();
  if (stopped && stopped.src === src) return;
  stopped = null;
  // A command that is still busy with an older text cannot be interrupted: restart.
  if (running && ready && performance.now() - beat > 400) boot();
  sentSrc = src; live = []; reached = 0; running = true; startedAt = beat = performance.now();
  units = /[\ud800-\udbff]/.test(src) ? offsets(src) : null;
  sentLines = [0]; for (let i = src.indexOf("\n"); i >= 0; i = src.indexOf("\n", i + 1)) sentLines.push(i + 1);
  runId++;
  if (ready) worker.postMessage({ type: "run", id: runId, src });
}

// The interpreter counts characters, the editor counts UTF-16 units.
let units = null;
const offsets = (s) => { const o = []; let i = 0; for (const c of s) { o.push(i); i += c.length; } o.push(i); return o; };
const unit = (i) => Math.min(units ? units[Math.min(i, units.length - 1)] : i, sentSrc.length);
const lineFrom = (n) => sentLines[Math.min(Math.max(n, 1), sentLines.length) - 1];
const lineTo = (n) => (n < sentLines.length ? sentLines[n] - 1 : sentSrc.length);

// Add to an error what most often is behind it.
function hint(e, c) {
  if (e.kind !== "error" || !/errors at|encountered|parse/i.test(e.text)) return;
  const src = sentSrc.slice(c.start, c.stop);
  if (/[^\s.]\.\s*$/m.test(src.replace(/\*\*\*.*/g, "")) && !/\bend\s*$/.test(src)) e.text += "\nThe period at the end needs a space before it.";
}

function onWorker({ data }) {
  if (data.type === "ready") {
    ready = true;
    beat = performance.now();
    if (running) worker.postMessage({ type: "run", id: runId, src: sentSrc });
    else run();
  } else if (data.type === "results") {
    if (data.id !== runId) return;
    beat = performance.now();
    for (const item of data.out) {
      const view = parse(item), start = unit(item.from), stop = unit(Math.max(item.to, item.from));
      const c = { item, view, start, stop };
      for (const e of view.errors) {
        e.start = lineFrom(e.line) + (e.col > 1 ? e.col - 1 : 0); e.stop = lineTo(e.line);
        if (e.start >= e.stop || e.start < start) e.start = Math.max(start, lineFrom(e.line));
        hint(e, c);
      }
      live.push(c);
      reached = stop;
    }
    if (data.end) { running = false; show(true); }
    else if (performance.now() - startedAt > 250) show(false);
  } else if (data.type === "crash") halt(data.text);
}

// Stop the current run and pin the reason to the command that was running.
function halt(text) {
  let start = reached;
  // skip blank lines and comments
  for (;;) {
    const rest = sentSrc.slice(start), gap = /^(?:\s+|\*\*\*(?!\s*>?\s*\()[^\n]*)/.exec(rest);
    if (gap) { start += gap[0].length; continue; }
    if (!/^\*\*\*\s*\(/.test(rest)) break;
    let k = rest.indexOf("("), depth = 0;
    do { if (rest[k] === "(") depth++; else if (rest[k] === ")") depth--; k++; } while (depth && k < rest.length);
    start += k;
  }
  let stop = sentSrc.indexOf("\n", start); if (stop < 0) stop = sentSrc.length;
  const item = { key: "", line: 0, from: start, to: stop, out: "", failed: true, rewrites: 0 };
  live.push({ item, start, stop, view: { key: "", errors: [{ kind: "error", start, stop, text }], echo: "", term: null, sort: "", raw: "", warnings: [] } });
  running = false; stopped = { src: sentSrc };
  boot();
  show(true);
}

setInterval(() => {
  if (!running || !ready) return;
  const t = performance.now();
  if (t - beat > TIME_LIMIT) halt("Stopped after 10 seconds. This reduction may never end.");
  else if (t - startedAt > 250) { status("Running…"); $("#stop").hidden = false; pending(); }
}, 200);

/* ---------- the language ---------- */
const { EditorView, EditorState, StateField, StateEffect, Decoration, WidgetType } = CM;
const words = (s) => new Set(s.split(" "));
// Words that count as keywords only where a statement or command begins,
// since any of them may also be somebody's operator.
const START = words("obj object th theory bth dth view end endo endth endv endb endm make open openr close protecting pr extending ex including inc using us sort sorts dsort dsorts subsort subsorts op ops op-as var vars vars-of eq cq ceq beq bq let dfn define mb reduce red cred parse show set select start apply in cobasis cob");
const HEAD = words("obj object th theory bth dth view make"), ENDS = words("end endo endth endv endb endm");
const ATTR = words("assoc comm idem id: idr: prec strat gather ncong"), IF = words("if then else fi");

const bobj = CM.StreamLanguage.define({
  name: "bobj",
  startState: () => ({ top: true, paren: 0, vars: {}, decl: 0, fresh: true, key: "", head: false, inner: 0, square: 0, attrs: false }),
  copyState: (s) => ({ ...s, vars: { ...s.vars } }),
  token(st, s) {
    if (s.paren) {
      if (s.top && st.sol() && st.match(/^\s+\d+\. .*/)) { s.top = false; return "heading"; }
      while (!st.eol() && s.paren) { const c = st.next(); if (c === "(") s.paren++; else if (c === ")") s.paren--; }
      return "comment";
    }
    if (st.eatSpace()) return null;
    if (st.match("***")) {
      if (st.match(/^\s*\(/)) { s.paren = 1; return "comment"; }
      const heading = st.column() < 4 && st.match(/^\s\d+\. /, false);
      st.skipToEnd();
      return heading ? "heading" : "comment";
    }
    if (st.eat("[")) { s.square++; s.attrs = /^(ops?|op-as)$/.test(s.key); s.fresh = false; return "bracket"; }
    if (st.eat("]")) { s.square = Math.max(0, s.square - 1); if (/^\[?$/.test(s.key)) s.fresh = true; return "bracket"; }
    if (st.match(/^[(){},]/)) return "bracket";
    const m = st.match(/^[^\s()[\]{},]+/);
    if (!m) { st.next(); return null; }
    const w = m[0];
    if (w === "." ) { s.fresh = true; s.key = ""; return "operator"; }
    if (ENDS.has(w)) { if (s.inner) s.inner--; else { s.fresh = true; s.head = false; s.key = ""; } return "keyword"; }
    if (s.fresh && START.has(w)) {
      s.key = w; s.fresh = w === "close"; s.square = 0; s.attrs = false; s.decl = /^vars?$/.test(w) ? 1 : 0; s.head = HEAD.has(w);
      if (HEAD.has(w) && w !== "make") s.vars = {};
      return "keyword";
    }
    if (w === "is" && s.head) { s.head = false; s.fresh = s.key !== "make"; return "keyword"; }
    if (w === "view") { s.inner++; return "keyword"; }                 // "view to M is ... end" inside of brackets
    if (s.inner && /^(is|to|from|op|sort|var|vars)$/.test(w)) return "keyword";
    if (s.key === "make" || s.head) return /^(from|to|is)$/.test(w) ? "keyword" : w === "::" ? "operator" : "namespace";
    if (/^(pr|protecting|ex|extending|inc|including|us|using)$/.test(s.key)) return w === "is" ? "keyword" : "namespace";
    if (s.key === "red" || s.key === "reduce" || s.key === "cred") { if (w === "in" && s.square === 0) { s.key = "in red"; return "keyword"; } }
    if (s.key === "in red") { if (w === ":") { s.key = "red"; return "operator"; } return "namespace"; }
    if (/^(op|sort)$/.test(s.key) && w === "to") return "keyword";
    if (s.key === "apply" && /^(with|at|within|top)$/.test(w)) return "keyword";
    if (s.decl === 1) { if (w === ":") { s.decl = 0; return "operator"; } s.vars[w] = 1; return "variableName"; }
    if (s.square && s.attrs && ATTR.has(w)) return "attributeName";
    if (s.vars[w]) return "variableName";
    if (IF.has(w)) return "keyword";
    if (/^\d+$/.test(w)) return "number";
    if (/^'./.test(w)) return "string";
    if (/^(=|==|=\/=|->|<|:|::)$/.test(w)) return "operator";
    return null;
  },
  languageData: { commentTokens: { line: "***" } },
});
const T = CM.tags;
const colours = CM.HighlightStyle.define([
  { tag: T.keyword, color: "var(--kw)", fontWeight: "600" }, { tag: T.attributeName, color: "var(--kw)" }, { tag: T.namespace, fontWeight: "600" },
  { tag: T.comment, color: "var(--prose)" }, { tag: T.heading, color: "var(--hot)", fontWeight: "700" },
  { tag: T.variableName, color: "var(--ok)" }, { tag: [T.number, T.string], color: "var(--lit)" }, { tag: [T.operator, T.bracket], color: "var(--mute)" },
]);

/* ---------- editor ---------- */
class Ghost extends WidgetType {
  constructor(text, cls) { super(); this.text = text; this.cls = cls; }
  eq(o) { return o.text === this.text && o.cls === this.cls; }
  toDOM() { const s = document.createElement("span"); s.className = "cm-ghost " + this.cls; s.textContent = this.text; return s; }
}
const setMarks = StateEffect.define(), marks = StateField.define({
  create: () => Decoration.none,
  update(v, tr) { v = v.map(tr.changes); for (const e of tr.effects) if (e.is(setMarks)) v = e.value; return v; },
  provide: (f) => EditorView.decorations.from(f),
});

// a line that is pointed out for a moment
const flash = StateEffect.define(), lit = StateField.define({
  create: () => Decoration.none,
  update(v, tr) { v = v.map(tr.changes); for (const e of tr.effects) if (e.is(flash)) v = e.value < 0 ? Decoration.none : Decoration.set([Decoration.line({ class: "cm-lit" }).range(e.value)]); return v; },
  provide: (f) => EditorView.decorations.from(f),
});

const SNIPS = [
  ["obj", "obj ${NAME} is\n  sort ${Sort} .\n  op ${c} : -> ${Sort} .\nend", "object"],
  ["th", "th ${NAME} is\n  sort ${Sort} .\nend", "theory"],
  ["view", "view ${V} from ${THEORY} to ${MODULE} is\n  sort ${Sort} to ${Nat} .\nend", "view"],
  ["open", "open ${MODULE} .\n  op ${x} : -> ${Nat} .\n  red ${x} .\nclose", "proof score"],
  ["op", "op ${name} : ${Sort} -> ${Sort} .", "operation"],
].map(([label, t, detail]) => CM.snippetCompletion(t, { label, detail, type: "text", boost: 1 }));
const complete = (cx) => {
  const w = cx.matchBefore(/[^\s()[\],{}_]+/);
  if (!w || (w.to - w.from < 2 && !cx.explicit)) return null;
  if (/^\s*\*\*\*/.test(cx.state.doc.lineAt(cx.pos).text)) return null;
  const names = new Map();
  for (const { item: { module: m } } of results) if (m) {
    names.set(m.name, "class");
    for (const s of m.sorts) names.set(s.n, "type");
    for (const o of m.ops) for (const t of o.n.split(/[\s_[\](),{}]+/)) if (t.length > 1) names.set(t, "function");
  }
  return { from: w.from, options: [...SNIPS, ...[...START, ...ATTR].filter((k) => !SNIPS.some((s) => s.label === k)).map((label) => ({ label, type: "keyword" })), ...[...names].map(([label, type]) => ({ label, type }))], validFor: /^[^\s()[\],{}_]*$/ };
};

let timer = 0;
const makeState = (doc) => EditorState.create({
  doc,
  extensions: [
    CM.lineNumbers(), CM.lintGutter(), CM.history(), CM.drawSelection(), CM.highlightActiveLine(), CM.highlightActiveLineGutter(),
    CM.bracketMatching(), CM.highlightSelectionMatches(), CM.autocompletion({ override: [complete] }),
    bobj, CM.syntaxHighlighting(colours), CM.indentUnit.of("  "), EditorView.lineWrapping, marks, lit,
    CM.keymap.of([...CM.completionKeymap, ...CM.searchKeymap, ...CM.historyKeymap, ...CM.lintKeymap, CM.indentWithTab, ...CM.defaultKeymap]),
    EditorView.contentAttributes.of({ "aria-label": "BOBJ source", autocapitalize: "off", autocorrect: "off", spellcheck: "false" }),
    EditorView.updateListener.of((u) => {
      if (u.docChanged) {
        const now = u.state.doc.toString(), was = saved(file) != null;
        store.set("doc:" + file, library.has(file) && now === library.get(file) ? null : now);
        if ((saved(file) != null) !== was) fillPicker();
        results = results.map((c) => shift(c, u.changes)); // keep positions honest until the new run lands
        clearTimeout(timer); timer = setTimeout(run, 80);
      }
      if (u.selectionSet || u.docChanged) renderHere();
    }),
  ],
});
const shift = (c, ch) => {
  const move = (o) => ({ ...o, start: ch.mapPos(Math.min(o.start, ch.length), 1), stop: ch.mapPos(Math.min(o.stop, ch.length), -1) });
  return { ...move(c), view: { ...c.view, errors: c.view.errors.map(move) } };
};
const view = new EditorView({ parent: $("#ed"), state: makeState("") });

/* ---------- output ---------- */
const status = (s) => { if ($("#status").textContent !== s) $("#status").textContent = s; };

function pending() {
  const doc = view.state.doc, from = Math.min(reached, doc.length), out = [];
  for (let n = doc.lineAt(from).number + (from ? 1 : 0); n <= doc.lines; n++) out.push(Decoration.line({ class: "cm-pending" }).range(doc.line(n).from));
  view.dispatch({ effects: setMarks.of(Decoration.set([...ghosts(), ...out], true)) });
}

function ghosts() {
  const doc = view.state.doc, out = [], used = new Set();
  for (const c of results) {
    const g = ghost(c.item, c.view); if (!g) continue;
    // an error stands where it is, a result after the command
    const line = doc.lineAt(Math.min(c.view.errors.length ? c.view.errors[0].stop : c.stop, doc.length));
    if (used.has(line.number)) continue;
    used.add(line.number);
    out.push(Decoration.widget({ widget: new Ghost(...g), side: 1 }).range(line.to));
  }
  return out;
}

function show(end) {
  if (view.state.doc.toString() !== sentSrc) return;
  results = live.slice();
  const errs = results.flatMap((c) => c.view.errors), bad = errs.filter((e) => e.kind === "error").length;
  const done = results.filter((c) => c.view.term != null).length;
  view.dispatch({ effects: setMarks.of(Decoration.set(ghosts(), true)) });
  view.dispatch(CM.setDiagnostics(view.state, errs.map((e) => ({ from: e.start, to: Math.max(e.stop, e.start), severity: e.kind, message: e.text }))));
  if (end) {
    $("#stop").hidden = true;
    status(bad ? plural(bad, "problem") : done ? `${plural(done, "result")}` : "Ready");
  } else pending();
  renderHere(); renderAll();
}

let hereKey = "";
function current() {
  const doc = view.state.doc, line = doc.lineAt(view.state.selection.main.head);
  // the command that touches the cursor's line, else the last one before it
  return results.find((c) => c.start <= line.to && c.stop >= line.from) || results.filter((c) => c.stop < line.from).pop() || null;
}
const lineText = (n) => (n <= view.state.doc.lines ? view.state.doc.line(n).text : "");
function renderHere() {
  const c = current(), n = c ? view.state.doc.lineAt(Math.min(c.start, view.state.doc.length)).number : 0;
  const html = `<h2>At the cursor<span>${c ? "line " + n : ""}</span></h2>` + (c ? render(c.item, c.view, { lineText }) : `<p class="meta">Nothing here yet. Put the cursor on a command, or on a module.</p>`);
  if (html !== hereKey) { $("#here").innerHTML = hereKey = html; if (!running) $("#info").scrollTop = 0; }
  const i = String(results.indexOf(c));
  for (const b of document.querySelectorAll("#all button[data-c]")) b.setAttribute("aria-current", b.dataset.c === i);
}
function renderAll() {
  const doc = view.state.doc, rows = [], text = doc.toString();
  const button = (pos, cls, body, c) => ({ pos, html: `<button ${c != null ? `data-c="${c}" ` : ""}data-pos="${pos}" class="${cls}"><span class="ln">${cls === "head" ? "" : doc.lineAt(pos).number}</span><span>${body}</span></button>` });
  for (const m of text.matchAll(/^\*\*\* (\d+\. .+)$/gm)) rows.push(button(m.index, "head", esc(m[1])));
  let count = 0;
  results.forEach((c, i) => {
    for (const e of c.view.errors) { rows.push(button(Math.min(e.start, doc.length), e.kind === "error" ? "bad" : "warn", esc(e.text), i)); count++; }
    const g = !c.view.errors.length && ghost(c.item, c.view);
    if (g) { rows.push(button(Math.min(c.start, doc.length), "", `${esc(clip(text.slice(c.start, c.stop).replace(/\s*\*\*\*.*$/gm, "").replace(/\s\.\s*$/, ""), 160))}\n<em>${esc(g[0])}</em>`, i)); count++; }
  });
  rows.sort((a, b) => a.pos - b.pos);
  $("#all").innerHTML = `<h2>All output<span>${count}</span></h2>` + (rows.map((r) => r.html).join("") || `<p class="meta">Add a line such as “red 1 + 1 .” to see a result.</p>`);
  renderHere();
}

/* ---------- controls ---------- */
const firstCommand = () => { const m = /^\s*(red|cred|make|parse) /m.exec(view.state.doc.toString()); return m ? m.index + /^\s*/.exec(m[0])[0].length : 0; };
function openFile(n) {
  file = n; store.set("file", n);
  history.replaceState(null, "", "#" + encodeURIComponent(n));
  results = []; stopped = null; hereKey = "";
  view.setState(makeState(textOf(n)));
  view.dispatch({ selection: { anchor: firstCommand() } });
  view.scrollDOM.scrollTop = 0;
  status("Running…"); fillPicker(); renderAll(); run();
}
$("#pick").onclick = () => { fillPicker(); $("#browse").showModal(); $("#parts [aria-current]")?.scrollIntoView({ block: "center" }); };
$("#shut").onclick = () => $("#browse").close();
$("#browse").onclick = (e) => { if (e.target === e.currentTarget || e.target.closest("a")) $("#browse").close(); };
$("#next").onclick = $("#prev").onclick = (e) => { location.hash = encodeURIComponent(e.currentTarget.dataset.file); };
$("#theme").onclick = () => {
  const dark = getComputedStyle(document.documentElement).colorScheme === "dark" || (!store.get("theme") && matchMedia("(prefers-color-scheme: dark)").matches);
  document.documentElement.style.colorScheme = dark ? "light" : "dark"; store.set("theme", dark ? "light" : "dark");
};
addEventListener("hashchange", () => { const n = decodeURIComponent(location.hash.slice(1)); if (n !== file && known(n)) openFile(n); });
$("#new").onclick = () => {
  let i = 1; while (scratch().includes("untitled-" + i)) i++;
  const n = "untitled-" + i;
  store.set("scratch", [...scratch(), n].join("\n"));
  if (!scratch().includes(n)) { status("This browser blocks saving, so new documents are off"); return; }
  store.set("doc:" + n, "obj HELLO is\n  sort Greeting .\n  ops hello world : -> Greeting .\n  op reply : Greeting -> Greeting .\n  eq reply(hello) = world .\nend\n\nred reply(hello) .\n");
  openFile(n); view.focus();
};
$("#reset").onclick = () => { // undoable, like any other edit
  view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: library.get(file) } }); view.focus();
};
$("#copy").onclick = async (e) => {
  const b = e.currentTarget;
  try { await navigator.clipboard.writeText(location.href.replace(/#.*/, "") + "#" + encodeURIComponent(file)); b.textContent = "Link copied"; } catch { b.textContent = "Copy blocked"; }
  setTimeout(() => (b.textContent = "Copy link"), 1400);
};
$("#stop").onclick = () => halt("Stopped.");
$("#all").onclick = (e) => {
  const b = e.target.closest("button"); if (!b) return;
  const pos = Math.min(+b.dataset.pos, view.state.doc.length);
  view.dispatch({ selection: { anchor: pos }, effects: EditorView.scrollIntoView(pos, { y: b.classList.contains("head") ? "start" : "center" }) });
  view.focus(); $("#info").scrollTop = 0;
};
$("#here").addEventListener("click", (e) => { // "SCHEME, line 29" shows that line
  const b = e.target.closest(".src"); if (!b) return;
  const line = view.state.doc.line(Math.min(+b.dataset.line, view.state.doc.lines));
  view.dispatch({ effects: [EditorView.scrollIntoView(line.from, { y: "center" }), flash.of(line.from)] });
  setTimeout(() => view.dispatch({ effects: flash.of(-1) }), 1600);
});
{
  const g = $("#grip"), m = $("main"), set = (p) => { p = Math.max(25, Math.min(75, p)); m.style.setProperty("--w", p + "%"); store.set("w", p); };
  if (+store.get("w")) set(+store.get("w"));
  g.onpointerdown = (e) => { g.setPointerCapture(e.pointerId); g.onpointermove = (v) => set((v.clientX / innerWidth) * 100); };
  g.onpointerup = g.onpointercancel = () => (g.onpointermove = null);
  g.onkeydown = (e) => { const d = { ArrowLeft: -3, ArrowRight: 3 }[e.key]; if (d) set((+store.get("w") || 56) + d); };
}

/* ---------- start ---------- */
async function bytes(url, label) {
  const r = await fetch(url); if (!r.ok) throw new Error(url + " " + r.status);
  const parts = []; let n = 0;
  for (const rd = r.body.getReader(); ;) { const { done, value } = await rd.read(); if (done) break; parts.push(value); n += value.length; status(`${label} ${(n / 1e6).toFixed(1)} MB`); }
  return new Uint8Array(await new Blob(parts).arrayBuffer());
}
(async () => {
  try {
    const data = await (await fetch("library.json")).json();
    groups = data.groups;
    for (const g of groups) for (const f of g.files) { library.set(f.name, f.text); title.set(f.name, f.title); }
    const wanted = decodeURIComponent(location.hash.slice(1)), last = store.get("file");
    openFile(known(wanted) ? wanted : last && known(last) ? last : "01-sorts");
    // The interpreter needs garbage collected objects in WebAssembly.
    if (!WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 3, 1, 95, 0]))) return status("BOBJ needs a newer browser: Chrome 119, Firefox 122 or Safari 18.2");
    status("Loading BOBJ…");
    wasm = await bytes("engine/bobj.wasm", "Loading BOBJ…");
    status("Starting…"); boot(); run();
  } catch (e) { console.error(e); status("Could not load the interpreter. Reload to try again."); }
})();
}
