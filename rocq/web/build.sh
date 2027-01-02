#!/bin/bash
# Compile the interpreter to WebAssembly: rocq/_build/web/bobj.js and bobj.wasm.
# Run through "make web", which extracts it first.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=$here/../_build
out=$build/web
for t in ocamlfind wasm_of_ocaml wasm-opt node curl; do
  command -v $t >/dev/null || { echo "missing: $t (see rocq/README.md)" >&2; exit 1; }
done
mkdir -p "$out"
cp "$here/../bin/host.ml" "$here/browser.ml" "$build/"
cd "$build"

# Zarith's operations for WebAssembly.
rev=24f48f7e3ac3b36e910ed13106cfac75be3cff29
fetch() {   # FILE SHA256
  [ -s "$1" ] || curl -fsSL "https://raw.githubusercontent.com/janestreet/zarith_stubs_js/$rev/$1" -o "$1"
  echo "$2  $1" | sha256sum -c --quiet
}
fetch runtime.js 62be27f9761d72638203d359bcc7acd84fbc8abffdf02422e770163ab27b4d9c
fetch runtime.wat 188be088bf3969b299607ff47e18282518ff77f996fb8d7fb44708e3cb598abd

ocamlfind ocamlc -w -a -package zarith,unix -linkpkg -no-check-prims \
  -I "$(ocamlfind printconf destdir)/stublibs" \
  bobj_core.mli bobj_core.ml host.ml browser.ml -o browser.byte
rm -rf loader.assets
# Continuation passing style takes a third more time, but needs hardly any of
# the small stack that browsers give to workers, where deep reductions would fail.
wasm_of_ocaml --effects=cps --opt=3 runtime.js runtime.wat browser.byte -o loader.js
cp loader.assets/code-*.wasm "$out/bobj.wasm"
node "$here/wrap.cjs" loader.js "$out/bobj.js"
echo "Built rocq/_build/web: $(wc -c < "$out/bobj.wasm") bytes of WebAssembly"
