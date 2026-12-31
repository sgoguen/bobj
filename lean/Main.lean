import Bobj

def usage : String := "usage: bobj [FILE ...]
Runs the files, then reads commands from standard input; `in FILE` runs a file and `q` leaves."

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then
    IO.println usage
    return 0
  -- matching and reduction are recursive: run again with a larger stack
  if (← IO.getEnv "BOBJ_LEAN_CHILD").isNone then
    let exe ← IO.appPath
    let child ← IO.Process.spawn {
      cmd := "/bin/sh"
      args := #["-c", "ulimit -s unlimited 2>/dev/null || ulimit -s $(ulimit -H -s) 2>/dev/null; exec \"$0\" \"$@\"", exe.toString] ++ args.toArray
      env := #[("BOBJ_LEAN_CHILD", some "1")] }
    return ← child.wait
  let stdin ← IO.getStdin
  let more : IO (Option String) := do
    let l ← stdin.getLine
    return if l.isEmpty then none else some l
  let tty ← stdin.isTty
  if tty then IO.println "BOBJ in Lean. End commands with a period; `q` leaves."
  Bobj.runAll args more tty
  return 0
