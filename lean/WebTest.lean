/-
  Runs documents through the entry points of the browser version, natively:
  `webtest FILE ...` prints one line of JSON for each item.
-/
import Bobj.Web
open Bobj.Web

partial def items : IO (Array String) := do
  let mut r := #[]
  repeat
    let j ← step
    if j.isEmpty then break
    r := r.push j
  return r

def main (files : List String) : IO UInt32 := do
  let out ← IO.getStdout
  init 400 300000
  for f in files do
    let src ← IO.FS.readFile f
    let _ ← setSource src
    for j in ← items do out.putStrLn j
  return 0
