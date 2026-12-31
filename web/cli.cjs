#!/usr/bin/env node
/* BOBJ at the command line, from the WebAssembly build. Needs only Node.

     node bobj.cjs [--json] [--depth N] [--rewrites N] [FILE ...]

   Reads standard input when there is no FILE, or for "-". Every file starts
   afresh. The status is 0 when all went well, 1 when BOBJ reported an error in
   the text, and 2 when the interpreter could not go on. That a test such as
   `red a == b .` gives false is a result, not an error. */
"use strict";
const fs = require("fs"), path = require("path");

const usage = `usage: node bobj.cjs [--json] [--depth N] [--rewrites N] [FILE ...]
Runs BOBJ files, or standard input, and prints what BOBJ answers.
  --json        one line of JSON for each item, with the steps of reductions
  --depth N     how deep reductions may nest (380; more may exhaust the stack)
  --rewrites N  how many rewrites a command may do (300000)
Status: 0 all went well, 1 BOBJ reported an error, 2 it could not run.`;

function die(text) { console.error("bobj: " + text); process.exit(2); }

const files = [], opt = { json: false, depth: 380, rewrites: 300000 };
for (let a = process.argv.slice(2); a.length; ) {
  const x = a.shift();
  if (x === "--help" || x === "-h") { console.log(usage); process.exit(0); }
  else if (x === "--json") opt.json = true;
  else if (x === "--depth" || x === "--rewrites") {
    const n = Number(a.shift());
    if (!Number.isInteger(n) || n < 1 || n > 0x7fffffff) die(`${x} needs a positive number`);
    opt[x.slice(2)] = n;
  } else if (x.startsWith("--")) die(`unknown option ${x}\n${usage}`);
  else files.push(x);
}
if (!files.length) files.push("-");

// Beside this file in a release, in dist/ after build.sh.
const find = (...places) => places.map((p) => path.join(__dirname, p)).find((p) => fs.existsSync(p)) || die("missing " + places[0] + "; run web/build.sh first");

(async () => {
  const engine = find("bobj.js", "dist/engine/bobj.js"), Output = require(find("output.js", "site/output.js"));
  const M = await require(engine)({ wasmBinary: fs.readFileSync(path.join(path.dirname(engine), "bobj.wasm")), print() {}, printErr() {} });
  if (!M.ccall("w_load", "number", [], []) || !M.ccall("w_start", "number", ["number", "number"], [opt.depth, opt.rewrites])) die("the interpreter did not start");
  let status = 0;
  for (const f of files) {
    let text;
    try { text = fs.readFileSync(f === "-" ? 0 : f, "utf8"); } catch (e) { die(e.message); }
    if (M.ccall("w_source", "number", ["string"], [text]) < 0) die("the document could not be read");
    for (let s; (s = M.ccall("w_step", "string", [], [])); ) {
      let item;
      try { item = JSON.parse(s); } catch { die(s); }
      const errors = Output.parse(item).errors;
      if (item.failed || errors.length) status = 1;
      // at once, since the next item may exhaust the stack
      fs.writeSync(1, opt.json ? JSON.stringify({ file: f, ...item, errors: errors.map((e) => e.text) }) + "\n" : item.out);
    }
  }
  process.exitCode = status;
})().catch((e) => {
  const text = String((e && e.message) || e);
  die(e instanceof RangeError || /stack|recursion|unreachable|memory access/i.test(text) ? "ran out of stack: this nests too deeply, or never ends" : text);
});
