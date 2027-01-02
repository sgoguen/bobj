#!/bin/bash
# Build the live editor into web/dist.  See README.md for what it needs.
#
#   web/build.sh           build everything (about two minutes)
#   web/build.sh serve     build, then serve it at http://localhost:8000
set -euo pipefail
web=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$web")
for t in rocq make npm python3; do
  command -v $t >/dev/null || { echo "missing: $t (see web/README.md)" >&2; exit 1; }
done
mkdir -p "$web"/dist/{engine,vendor}

echo "1/2 Interpreter"
make -C "$root/rocq" -j"${JOBS:-$(getconf _NPROCESSORS_ONLN)}" web
cp "$root"/rocq/_build/web/bobj.{js,wasm} "$web/dist/engine/"

echo "2/2 Page"
(cd "$web/editor" && npm install --silent --no-audit --no-fund && npm run --silent build -- --outfile="$web/dist/vendor/codemirror.js")
python3 "$web/library.py" "$web/examples" "$web/dist/library.json"
cp "$web"/site/* "$web/dist/"
echo "Built $web/dist"
if [ "${1:-}" = serve ]; then cd "$web/dist" && python3 -m http.server 8000; fi
