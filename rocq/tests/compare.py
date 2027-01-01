#!/usr/bin/env python3
"""Run the demos in the original BOBJ (Java) and in the Rocq port, and compare.

    python3 rocq/tests/compare.py [-v] [-j N] [--save DIR] [DEMO ...]

Without DEMO, all files in demos/*/ and lean/tests/extra/ are run. The Java
version is target/bobj-0.9.jar; its transcripts are kept in DIR if given.
Exit status 1 if a file differs that is not in KNOWN, or an answer is missing.
The comparison itself is that of lean/tests/compare.py.
"""
import argparse, difflib, importlib.util, os, re, sys
from concurrent.futures import ThreadPoolExecutor

ROCQ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(ROCQ)
spec = importlib.util.spec_from_file_location(
    "lean_compare", os.path.join(ROOT, "lean", "tests", "compare.py"))
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.LEAN = os.path.join(ROCQ, "_build", "bobj")  # the program to compare with Java

# Java prints some constants and renamings of these files in the order of a hash
# table, which changes from one run of Java to the next.
KNOWN = {"lean/tests/extra/modules.bob", "lean/tests/extra/paper.bob"}


# Java's answer to a file can change from run to run (demos/view/map.bob has an
# equation that it parses only in some runs).  A file is the same if one of
# this many runs of Java prints what the port prints.
RUNS = 12


def compare(path, args):
    rel, a, b = c.one(path, args)
    for _ in range(RUNS - 1):
        if a == b or rel in KNOWN:
            break
        a = c.clean(c.run(["java", "-Xss256m", "-jar", c.JAR], path, args.timeout))
    return rel, a, b


def words(lines):
    """All words of the output, in no particular order."""
    return sorted(re.findall(r"[^\s(),]+", "\n".join(lines)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("demos", nargs="*")
    ap.add_argument("-v", action="store_true", help="show the differences")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--save", help="folder for the transcripts of the original")
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()
    files = [os.path.abspath(d) for d in args.demos] or sorted(
        os.path.join(d, f) for top in (c.DEMOS, c.EXTRA) for d, _, fs in os.walk(top)
        for f in fs if d != c.DEMOS)
    same = total = agree = 0
    bad = []
    with ThreadPoolExecutor(args.j) as ex:
        for rel, a, b in ex.map(lambda f: compare(f, args), files):
            ra, rb = c.results(a), c.results(b)
            m = sum(t.size for t in difflib.SequenceMatcher(None, ra, rb, autojunk=False).get_matching_blocks())
            total, agree, same = total + len(ra), agree + m, same + (a == b)
            known = rel in KNOWN and words(a) == words(b)
            if a != b and not known:
                bad.append(rel)
            print(f"{'same ' if a == b else 'order' if known else 'DIFF '}  {rel}  results {m}/{len(ra)}", flush=True)
            if args.v and a != b:
                print("\n".join(difflib.unified_diff(a, b, "java", "rocq", lineterm="", n=1)))
    print(f"{same} of {len(files)} files print the same text; {agree} of {total} results agree")
    return 1 if bad or agree != total else 0


if __name__ == "__main__":
    sys.exit(main())
