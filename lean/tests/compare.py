#!/usr/bin/env python3
"""Run the demos in the original BOBJ (Java) and in the Lean port, and compare.

    python3 lean/tests/compare.py [-v] [-j N] [--save DIR] [DEMO ...]

Without DEMO, all files in demos/*/ and lean/tests/extra/ are run. The Java version needs
target/bobj-0.9.jar; its transcripts are kept in DIR if given.
Times, the banner and the prompt are left out of the comparison.
"""
import argparse, difflib, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEMOS = os.path.join(ROOT, "demos")
EXTRA = os.path.join(ROOT, "lean", "tests", "extra")
JAR = os.path.join(ROOT, "target", "bobj-0.9.jar")
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "bobj")


def run(cmd, path, limit):
    try:
        p = subprocess.run(cmd, input=f"in {os.path.basename(path)}\n".encode(),
                           cwd=os.path.dirname(path), capture_output=True, timeout=limit)
        return p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as e:
        return (e.stdout or b"").decode(errors="replace") + "\nTIMEOUT\n"


def clean(text):
    # the banner of the original ends at its first prompt, and the end of the
    # input is reported there as a syntax error
    text = text.split("BOBJ> ", 1)[-1]
    text = re.split(r'(?:BOBJ> )?Encountered "<EOF>" at line 1, column 0', text)[0]
    text = re.sub(r"\d+ms", "Nms", text).replace(DEMOS, "DEMOS")
    return [l.rstrip() for l in text.splitlines()]


def results(lines):
    """The lines that carry an answer."""
    return [l for l in lines if re.match(r"\s*(result\b|\S.*\bresult\b)", l)]


def one(path, args):
    rel = os.path.relpath(path, ROOT)
    saved = args.save and os.path.join(args.save, rel.replace("/", "_") + ".out")
    if saved and os.path.exists(saved):
        java = open(saved, errors="replace").read()
    else:
        java = run(["java", "-Xss256m", "-jar", JAR], path, args.timeout)
        if saved:
            os.makedirs(args.save, exist_ok=True)
            open(saved, "w").write(java)
    a, b = clean(java), clean(run([LEAN], path, args.timeout))
    return rel, a, b


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("demos", nargs="*")
    ap.add_argument("-v", action="store_true", help="show the differences")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--save", help="folder for the transcripts of the original")
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()
    files = [os.path.abspath(d) if os.path.exists(d) else os.path.join(ROOT, d) for d in args.demos] or sorted(
        os.path.join(d, f) for top in (DEMOS, EXTRA) for d, _, fs in os.walk(top) for f in fs if d != DEMOS)
    same = total = agree = 0
    with ThreadPoolExecutor(args.j) as ex:
        for rel, a, b in ex.map(lambda f: one(f, args), files):
            ra, rb = results(a), results(b)
            m = sum(t.size for t in difflib.SequenceMatcher(None, ra, rb, autojunk=False).get_matching_blocks())
            total += len(ra)
            agree += m
            same += a == b
            print(f"{'same' if a == b else 'DIFF'}  {rel}  results {m}/{len(ra)}", flush=True)
            if args.v and a != b:
                print("\n".join(difflib.unified_diff(a, b, "java", "lean", lineterm="", n=1)))
    print(f"{same} of {len(files)} files print the same text; {agree} of {total} results agree")
    return 0 if same == len(files) else 1


if __name__ == "__main__":
    sys.exit(main())
