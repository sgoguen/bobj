/* Make engine/bobj.js from the loader that wasm_of_ocaml writes.

     node wrap.cjs LOADER.js OUT.js

   The loader starts at once and reads the module from a file of its own
   choice. Here it becomes createBobj({ wasmBinary }), which the page's worker
   and the command line call with the bytes of bobj.wasm. */
"use strict";
const fs = require("fs");
const [, , from, to] = process.argv;
const parts = fs.readFileSync(from, "utf8").split("}(Object));(");
if (parts.length !== 2) throw new Error("the loader of this version of wasm_of_ocaml looks different");

fs.writeFileSync(to, `/* BOBJ, extracted from Rocq and compiled by wasm_of_ocaml. */
var createBobj = async ({ wasmBinary }) => {
  // The loader asks for its module here: with readFile in Node, with fetch in browsers.
  const load = async () => new Response(wasmBinary, { headers: { "Content-Type": "application/wasm" } });
  const node = typeof process === "object" && process.versions && process.versions.node ? require : null;
  await (function (fetch, require, module) {
${parts.join("}(Object));return (")}
  })(load, (name) => name === "node:fs/promises" ? { readFile: async () => wasmBinary } : node(name), { filename: "" });
  const dispatch = globalThis.bobjDispatch;
  delete globalThis.bobjDispatch;
  const ask = (x) => { const r = dispatch(x); if (r[0] === "!") throw new Error(r.slice(1)); return r; };
  return {
    /** Reductions may nest \`depth\` deep, a command may do \`rewrites\` rewrites. */
    start(depth, rewrites) { ask("I" + depth + " " + rewrites); },
    /** Load a document; gives how many leading items are still valid. */
    source(text) { return Number(ask("T" + text)); },
    /** The next item as JSON, or the empty text at the end. */
    step() { return ask("S"); },
  };
};
if (typeof module === "object") module.exports = createBobj;
`);
