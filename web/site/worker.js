// Runs the Lean interpreter off the main thread, one item at a time.
importScripts("engine/bobj.js");
// Browsers give WebAssembly little stack: about 500 nested reductions fit.
const DEPTH = 380, REWRITES = 300000;
let M = null, job = null;

onmessage = async ({ data }) => {
  try {
    if (data.type === "init") {
      M = await createBobj({ wasmBinary: data.wasm, print() {}, printErr() {} });
      if (!M.ccall("w_load", "number", [], []) || !M.ccall("w_start", "number", ["number", "number"], [DEPTH, REWRITES])) throw new Error("the interpreter did not start");
      postMessage({ type: "ready" });
    } else if (data.type === "run") {
      const idle = !job;
      job = { id: data.id, src: data.src, fresh: true };
      if (idle) pump();
    }
  } catch (e) { crash(e); }
};

function crash(e) {
  job = null;
  const deep = e instanceof RangeError || /stack|recursion|unreachable|memory access/i.test(String(e && e.message));
  postMessage({ type: "crash", text: deep ? "Ran out of stack: this nests too deeply, or never ends." : String((e && e.message) || e) });
}

// Work in slices of about 25 ms so that a newer document can take over.
function pump() {
  if (!job) return;
  const j = job;
  try {
    // Items before the first change are kept, and answered from memory.
    if (j.fresh) { if (M.ccall("w_source", "number", ["string"], [j.src]) < 0) throw new Error("the document could not be read"); j.fresh = false; }
    const t0 = performance.now();
    let end = false;
    do {
      const s = M.ccall("w_step", "string", [], []);
      if (!s) { end = true; break; }
      // at once, since the next item may never end
      postMessage({ type: "results", id: j.id, out: [JSON.parse(s)], end });
    } while (performance.now() - t0 < 25);
    if (end) postMessage({ type: "results", id: j.id, out: [], end });
    if (end && job === j) { job = null; return; }
  } catch (e) { crash(e); return; }
  setTimeout(pump, 0);
}
