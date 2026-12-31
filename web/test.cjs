#!/usr/bin/env node
/* Runs every lesson through the built interpreter in Node, and compares the
   answers with those of the original Java version, stored in tests/expected.

     node test.cjs [NAME ...]     after build.sh
     python3 oracle.py [NAME ...] stores the answers of the Java version anew

   Times, line breaks and the order of lines are not compared. */
const fs = require("fs"), path = require("path");
const here = (...p) => path.join(__dirname, ...p);
const Output = require("./site/output.js");
const library = JSON.parse(fs.readFileSync(here("dist/library.json"), "utf8"));
const names = process.argv.slice(2);
const files = library.groups.flatMap((g) => g.files).filter((f) => !names.length || names.includes(f.name));
// Items with an error on purpose: lesson, line, and what it must say.
const MISTAKES = { "01-sorts:53": /No parse/, "04-mixfix:52": /more than one way/, "12-parameters:46": /not in the LHS/,
  "08-termination:19": /endless/, "10-semantics:89": /more general/, "25-open-close:38": /Errors at the following token/, "35a-paper:128": /more general/ };

const same = (s) => s.replace(/^using cobasis[^]*?\n *-+\n/m, "").replace(/\n {4,}/g, " ").split("\n")
  // the Java version lists the observations of cred again for each file it reads
  .filter((l) => l.trim() && !/^(=====|Was expecting|of: |time: |parse time|(c-)?rewrite time)/.test(l))
  .map((l) => l.replace(/\s*-{10,}/g, "").replace(/\s+/g, " ").trim()).filter(Boolean).sort().join("\n");

process.on("unhandledRejection", (e) => { console.error(String(e?.stack || e)); process.exit(1); });

(async () => {
  const M = await require("./dist/engine/bobj.js")({ wasmBinary: fs.readFileSync(here("dist/engine/bobj.wasm")) });
  const source = (t) => M.ccall("w_source", "number", ["string"], [t]);
  const rest = () => { const a = []; for (let s; (s = M.ccall("w_step", "string", [], [])); ) a.push(s); return a; };
  // but for times and generated names
  const plain = (a) => a.join("\n").replace(/\d+ms/g, "ms").replace(/\bM\d+\b/g, "M");
  M.ccall("w_load", "number", [], []);
  if (!M.ccall("w_start", "number", ["number", "number"], [380, 300000])) throw new Error("no start");
  let failed = 0, total = 0;
  for (const f of files) {
    const t0 = Date.now(), problems = [], lines = f.text.split("\n");
    source("\n"); rest();
    source(f.text);
    const fresh = rest(), items = fresh.map((s) => JSON.parse(s)), ms = Date.now() - t0;
    // cut the document short, put the rest back: the answers must be the same
    for (const part of [0.3, 0.6, 0.9]) {
      source(lines.slice(0, Math.floor(lines.length * part)).join("\n")); rest();
      source(f.text);
      if (plain(rest()) !== plain(fresh)) problems.push(`other answers after an edit at ${part * 100}%`);
    }
    for (const item of items) {
      const v = Output.parse(item), at = `${f.name}:${item.line}`, e = v.errors[0];
      if (e ? !MISTAKES[at]?.test(e.text) : MISTAKES[at]) problems.push(`line ${item.line}: ${e ? e.text : "an error was expected"}`);
      const html = Output.render(item, v, { lineText: (n) => lines[n - 1] || "" });
      if (/undefined|NaN|\[object/.test(html)) problems.push(`line ${item.line}: bad HTML`);
      if (/^c?red$/.test(item.key) && !e && (v.term == null || !v.echo || !Output.ghost(item, v))) problems.push(`line ${item.line}: no result shown`);
      if (item.key === "red" && item.rewrites && !item.steps?.length) problems.push(`line ${item.line}: no steps`);
    }
    const want = JSON.parse(fs.readFileSync(here("tests/expected", f.name + ".json"), "utf8"));
    if (want.length !== items.length) problems.push(`${items.length} items, but Java had ${want.length}`);
    else want.forEach((w, i) => { if (same(w.out) !== same(items[i].out)) problems.push(`line ${w.line}: Java said\n${w.out}\n     and here it is\n${items[i].out}`); });
    console.log(`${problems.length ? "FAIL" : "ok  "} ${f.name}: ${items.length} items, ${ms} ms`);
    for (const p of problems) console.log("     " + p);
    failed += problems.length; total += items.length;
  }
  // The induction scheme: the three copies of the claim must be reported.
  if (!names.length) {
    source(files.find((f) => f.name === "35-sum-proof").text);
    const made = rest().map((s) => JSON.parse(s)).find((i) => i.key === "make").insts.at(-1), got = made.parts.filter((p) => p.a).map((p) => p.a + ": " + p.maps.map((m) => m[2]).join(" = ")).join("; ");
    const want = "B: sum(0) + sum(0) = 0 * (s 0); H: sum(x) + sum(x) = x * (s x); C: sum(s x) + sum(s x) = (s x) * (s (s x))";
    if (got !== want) { failed++; console.log("FAIL the copies made by SCHEME: " + got); }
    // Names given by the first argument must show in all three, not only in the first.
    source(files.find((f) => f.name === "35a-paper").text);
    const terms = rest().map((s) => JSON.parse(s)).find((i) => i.key === "make").insts.at(-1).parts.filter((p) => p.a)
      .map((p) => p.maps.find((m) => m[1] === "Term")?.[2]).join(" ");
    if (terms !== "Nat Nat Nat") { failed++; console.log("FAIL the sort Term in the copies: " + terms); }
  }
  console.log(`${files.length} lessons, ${total} items, ${failed} problems`);
  process.exit(failed ? 1 : 0);
})();
