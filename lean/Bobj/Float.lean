/-! # Java's text form of `double` values -/

namespace Bobj

/-- `Double.parseDouble` for the literals of the term parser. -/
def parseFloat (s : String) : Float :=
  let (neg, s) := if s.startsWith "-" then (true, s.drop 1)
    else if s.startsWith "+" then (false, s.drop 1) else (false, s)
  let s := (s.map fun c => if c == 'E' then 'e' else c)
  if s == "NaN" then 0.0/0.0 else
  if s == "Infinity" then (if neg then -1.0/0.0 else 1.0/0.0) else
  let s := if s.endsWith "f" || s.endsWith "d" || s.endsWith "F" || s.endsWith "D" then s.dropRight 1 else s
  let (m, e) := match s.splitOn "e" with | [m, e] => (m, e) | _ => (s, "0")
  let (a, b) := match m.splitOn "." with | [a, b] => (a, b) | _ => (m, "")
  let n := (a ++ b).toNat?.getD 0
  let ex : Int := (if e.startsWith "-" then -((e.drop 1).toNat?.getD 0 : Int)
    else ((if e.startsWith "+" then e.drop 1 else e).toNat?.getD 0 : Int)) - b.length
  let f := if ex < 0 then Float.ofScientific n true ex.natAbs else Float.ofScientific n false ex.natAbs
  if neg then -f else f

private def parts (f : Float) : Nat × Int :=
  let b : Nat := f.toBits.toNat
  let e : Nat := (b / 2 ^ 52) % 2048
  let m : Nat := b % 2 ^ 52
  if e == 0 then (m, -1074) else (m + 2 ^ 52, Int.ofNat e - 1075)

/-- The shortest decimal `d.ddd × 10^e` that reads back as `f > 0`. -/
private def shortest (f : Float) : Nat × Int := Id.run do
  let (m, e) := parts f
  let num := if e ≥ 0 then m * 2 ^ e.toNat else m
  let den := if e ≥ 0 then 1 else 2 ^ (-e).toNat
  -- decimal exponent
  let mut k : Int := (Nat.repr num).length - (Nat.repr den).length
  let ge (k : Int) := if k ≥ 0 then num ≥ den * 10 ^ k.toNat else num * 10 ^ (-k).toNat ≥ den
  if !ge k then k := k - 1
  if ge (k + 1) then k := k + 1
  for p in [1:18] do
    let s : Int := (p : Int) - 1 - k
    let (a, b) := if s ≥ 0 then (num * 10 ^ s.toNat, den) else (num, den * 10 ^ (-s).toNat)
    let r := (2 * a + b) / (2 * b)
    if Float.ofScientific r (s > 0) s.natAbs == f then
      return if r == 10 ^ p then (1, k + 1) else (r, k)
  return (num, 0)
/-- `String.valueOf(double)` -/
def javaDouble (f : Float) : String :=
  if f.isNaN then "NaN" else
  if f.isInf then (if f < 0 then "-Infinity" else "Infinity") else
  if f == 0 then (if (1.0 / f) < 0 then "-0.0" else "0.0") else
  let sgn := if f < 0 then "-" else ""
  let (n, k) := shortest f.abs
  let ds := ((toString n).dropRightWhile (· == '0'))
  let frac (s : String) := if s.isEmpty then "0" else s
  sgn ++ if k ≥ -3 && k < 7 then
    if k ≥ 0 then
      let i := k.toNat + 1
      let ds := ds ++ "".pushn '0' (i - ds.length)
      ds.take i ++ "." ++ frac (ds.drop i)
    else "0." ++ "".pushn '0' ((-k).toNat - 1) ++ ds
  else ds.take 1 ++ "." ++ frac (ds.drop 1) ++ "E" ++ toString k

end Bobj
