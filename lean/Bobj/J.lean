/-
  A tiny JSON writer for the web front end.  (`Lean.Json` would pull the
  whole compiler library into the WebAssembly binary.)
-/
namespace Bobj

inductive J where
  | s (v : String)
  | n (v : Nat)
  | b (v : Bool)
  | a (v : List J)
  | o (v : List (String × J))
  | null
  deriving Inhabited

namespace J

def hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def esc (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n" else if c == '\r' then acc ++ "\\r"
    else if c == '\t' then acc ++ "\\t"
    else if c.toNat < 32 then
      (((acc ++ "\\u00").push (hex (c.toNat / 16))).push (hex (c.toNat % 16)))
    else acc.push c) ""

partial def render : J → String
  | s v => "\"" ++ esc v ++ "\""
  | n v => toString v
  | b v => if v then "true" else "false"
  | null => "null"
  | a vs => "[" ++ ",".intercalate (vs.map render) ++ "]"
  | o kvs => "{" ++ ",".intercalate (kvs.map fun (k, v) => "\"" ++ esc k ++ "\":" ++ render v) ++ "}"

end J

end Bobj
