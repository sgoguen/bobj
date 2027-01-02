# BOBJ in Rocq

The core of BOBJ, ported to [Rocq](https://rocq-prover.org) (formerly Coq):
modules, parameterized modules and views, order sorted rewriting modulo
associativity, commutativity and identity, `apply`, and circular
coinductive rewriting (`cred`). The interpreter is a pure function in
Rocq. It is extracted to OCaml and compiled to a command line program that
prints the same text as the Java version.

The port follows `../lean/`, which was made from the Java sources, and it
has the same scope.

## Build and run

Needs Rocq 9 with its standard library, OCaml, `ocamlfind` and `zarith`.
Developed with Rocq 9.3.1, Stdlib 9.2.0 and OCaml 4.14.1.

```sh
opam install rocq-core rocq-stdlib zarith ocamlfind
cd rocq
make                                  # _build/bobj
./_build/bobj ../demos/view/ind.bob   # then reads commands; `q` leaves
make test                             # needs Java
make web                              # _build/web, for browsers and Node
```

`make web` compiles the same extracted program to WebAssembly for the live
editor in `../web/`. It also needs `wasm_of_ocaml` (developed with 6.5.0),
Binaryen, Node and, once, the network for Zarith's WebAssembly functions.

## Results

`make test` runs all 56 demos and the 10 files in `../lean/tests/extra/` in
the Java version and in this one. All 877 results agree, and 64 of the 66
files print the same text (times aside). One of them, `map.bob`, has an
equation that Java parses in some runs and rejects in others; the port
always accepts it, and the test repeats Java until the two agree, up to 12
times. In the other two files,
`modules.bob` and `paper.bob`, Java prints some constants and renamings in
the order of a hash table, which changes from one run of Java to the next.
For these the test only checks that the words of the output are the same.
The output is the same as that of the Lean port for all 66 files.

All 66 files take about 12 seconds in total here and about 4 in the Lean
port, one after the other. The state is made of persistent trees instead of
mutable arrays, which is part of the difference.

## What is proved, and what is not

A reduction that gives `true` and a proof score that passes are runs of a
program. They are not theorems of Rocq, and this port does not change that.

Proved, without axioms:

- The interpreter is total. Recursion that was not shown to end counts down
  from a bound, and running out of it is an error like Java's stack
  overflow. The program uses the largest OCaml integer as the bound.
- Adding a declaration to the subsort table keeps it a strict partial
  order, and a declaration that would close a cycle is refused
  (`Laws.v`). This is about the function that adds a pair of two different
  sorts. Tables made by renaming sorts are not covered.
- The trees that hold the state behave like arrays (end of `Util.v`).
- Reading a module name inside of a term leaves the input and the session
  as they were; fatal errors are never swallowed (`Laws.v`).

`tests/Smoke.v` runs a small module and a reduction inside Rocq itself, so
that one result does not depend on extraction.

Not proved: that matching finds the right substitutions, that a reduction
only uses equations of the module, or that `cred` is sound. The agreement
with Java is tested, not proved.

Trusted for the program: Rocq's extraction, the replacements in
`theories/Extract.v` (`nat` as `int`, strings, lists), the OCaml compiler,
and `bin/`. For the browser version also `wasm_of_ocaml`, Binaryen, the
WebAssembly functions for Zarith, and `web/`.

## Files

| File | Contents |
| --- | --- |
| `Util.v` | lists, strings, numbers, arrays |
| `Names.v` | module names, sorts, the subsort table, operations |
| `Float.v` | Java's floating point numbers as text |
| `State.v` | the state, the monad, the `Host` record |
| `Signature.v`, `Term.v` | operations, terms, substitution, printing |
| `Simplify.v` | built-in arithmetic |
| `Engine.v`, `Apply.v` | matching and rewriting; `apply` |
| `TermParser.v` | the parser for terms |
| `Module.v`, `Builtin.v`, `View.v` | modules, `BOOL`, `NAT`, ...; views and instances |
| `Cred.v` | circular coinductive rewriting |
| `Lexer.v`, `Syntax.v`, `Commands.v` | tokens, declarations, commands |
| `Web.v` | the browser version: a document, item by item, as JSON |
| `Laws.v` | theorems |
| `Extract.v` | extraction to OCaml |
| `bin/` | files, standard input, clock, `exp`, `log`, `sin`, `cos`, `atan` |
| `web/` | the same program for JavaScript: glue, loader, build |

`Host` is how the interpreter gets at files, input, output and the clock.
These are functions, with counters in the state, so the model assumes that
a file does not change during a run.

## Left out

The same as in the Lean port: a cobasis declared by the user,
`set cobasis of`, `cases`, `cred with`, `cred` with a condition or several
goals, products of modules (`||`, `nTUPLE`), `morph`, `use` and
`do restore`.
