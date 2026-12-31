# BOBJ live editor

A browser editor for BOBJ with live output beside the code, and a course for
programmers who have never met algebraic specification. It runs the Lean 4
version of BOBJ in `../lean`, compiled to WebAssembly, so nothing is sent to a
server.

    web/build.sh          # writes web/dist, a static site
    web/build.sh serve    # and serves it at http://localhost:8000
    node web/test.cjs     # runs every lesson and compares it with Java BOBJ

- Results appear beside each command as you type. The state after every module
  and command is kept, so only what follows the edit runs again.
- A command that runs for ten seconds is stopped, and "Stop" does it earlier.
- `#name` in the address opens a lesson, for example `#35-sum-proof`.

## What the panel shows

Put the cursor on a line. Everything comes from what the interpreter did, and
nothing in the page knows about particular lessons.

- **A reduction**: each equation that was used, where it stands in the document,
  the values of its variables, and the steps nested as they were made.
- **A module**: sorts, subsorts, operations, equations with their origin,
  imports and parameters.
- **An instance** (`make M is G[A, V] end`): which argument went where, what the
  views change, which parameters are still open, and the equations that came
  out. When an argument is itself a parameterized module, all its uses stand
  side by side. For the induction scheme of lesson 35 these are the base case,
  the hypothesis and the conclusion.
- **A view**: what was given, and what was found by name.
- **`cred`**: the hypotheses and the observations, step by step.

## Lessons

Ordinary BOBJ files in `examples/`: 44 lessons in six parts, in the order of
`index.json`. The title of a lesson is the second line of its file, and a
comment such as `*** 2. Title` is a heading.

Part V builds the induction scheme of Goguen and Lin. What works in which
version, and how it relates to the published text, is in
[INDUCTION.md](INDUCTION.md).

`tests/expected` holds the answers of the original Java version, one for each
item of each lesson. After changing a lesson, record them again:

    python3 web/oracle.py [NAME ...]     # needs java

## What the lessons claim

`red` rewrites with the given equations. A proof score is a script of such
reductions, and the argument why they are enough is in the comments, or in a
module like `SCHEME`. BOBJ does not check that argument. That the interpreter
is written in Lean changes nothing about it: Lean is the programming language
here, and its kernel has not checked the interpreter or any proof in the
lessons. Lesson 30 is about this difference.

## At the command line

The same WebAssembly runs in Node, without Lean or a browser:

    curl -sSfL https://github.com/sgoguen/bobj/releases/download/cli-latest/bobj-cli.tar.gz | tar xz
    node bobj-cli/bobj.cjs file.bob          # or standard input
    node bobj-cli/bobj.cjs --json file.bob   # with every rewriting step

The status is 0 when all went well, 1 when BOBJ reported an error and 2 when it
could not run. The workflow replaces this release with every build of `master`.
Here, `web/pack.sh` makes the archive after `web/build.sh`, and
`web/cli-test.sh` tries it. The limits below hold here too; the native program
in `../lean` nests deeper.

## Building

It needs Lean, at the version in `lean/lean-toolchain`, Emscripten 4.0.9 or
near it, Node with npm, Python 3 and git. The first build compiles the parts of
Lean's core library and runtime that are used, which takes several minutes.
Intermediate files go to `web/.work`, or to `$BOBJ_WEB_WORK`.

| File | Contents |
|------|----------|
| `../lean/Bobj/Web.lean` | entry points: load a document, run the next item, return JSON |
| `glue.c` | C functions that JavaScript calls |
| `lean-runtime.patch`, `uv_stub.h` | small changes that let Lean's runtime build without libuv and threads, and on 32 bits |
| `modules.py` | lists the core modules to compile |
| `library.py` | packs the lessons into `library.json` |
| `oracle.py` | records the answers of the Java version |
| `cli.cjs`, `pack.sh`, `cli-test.sh` | the command line version, its archive and its test |
| `site/` | the page, its script, the output panel and the worker that runs the interpreter |
| `editor/` | the CodeMirror 6 bundle |

`.github/workflows/web.yml` builds and tests every pull request, and publishes
`master` on GitHub Pages. For that, set Settings > Pages > Source to "GitHub
Actions" once.

## Limits

What the Lean version leaves out is listed in `../lean/README.md`. In the
browser, reductions may nest 380 deep and use 300,000 rewrites, since browsers
give WebAssembly a small stack. `in FILE` is not available.
