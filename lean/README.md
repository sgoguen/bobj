# BOBJ in Lean 4

An interpreter for the central part of BOBJ, written in Lean 4 without Mathlib
or other packages.  It reads the same files as the Java version in `src/` and
prints the same text, apart from times.

## Build and run

    cd lean
    lake build                      # Lean 4.25.0, see lean-toolchain
    .lake/build/bin/bobj            # the REPL
    .lake/build/bin/bobj file.bob   # run a file, then the REPL

    BOBJ> in ../demos/behavior/blink
    BOBJ> red in NAT : 2 + 3 .
    BOBJ> q

## What is there

* `obj`, `th`, `dth` and `bth` modules, order-sorted signatures with mixfix
  operations, precedence, gathering, overloading and retracts;
* parameterized modules, also of second order and with dependent parameters,
  views (named, local, parameterized, to operations), sums, renaming, `make`;
* rewriting modulo associativity, commutativity and identity, with identity
  completion, conditions, `strat`, idempotence and sort constraints (`mb`);
* `red`, `cred` (circular coinductive rewriting with a generated cobasis),
  `parse`, `start` and `apply`, `open`, `openr`, `close`, `select`,
  `call-that`, `mask`, `show`, `set`, tracing, and declarations in an open
  module;
* the built-in modules `TRUTH-VALUE`, `TRUTH`, `BOOL`, `IDENTICAL`, `QID`,
  `QIDL`, `NZNAT`, `NAT`, `INT`, `FLOAT` and `TRIV`.

## What is not

Declarations of a cobasis (`cobasis`, `set cobasis`), case analysis (`cases`,
`cred with`), `cred` with a condition or several goals, products of modules
(`||` and the `nTUPLE` modules), `morph`, `use` and `do restore`.  Most of these end with a message.
No properties have been proved: this is a program in Lean, not a verified one.

## Known differences

* Syntax errors are reported as `Encountered "x" at line N, column M.` without
  the list of expected tokens, and sometimes at a later token.
* A reduction is stopped as endless when it is nested 4000 deep.  The Java
  version stops when its stack is full.
* The Java version prints some lists in the order of a hash table.  The Lean
  version uses the order of declaration, so `show` can list constants in
  another order (the one difference in `modules.bob` and `paper.bob` in `tests/extra`).

## Comparison with the Java version

    python3 lean/tests/compare.py        # all demos and lean/tests/extra
    python3 lean/tests/compare.py -v demos/tp/fol.bob   # with differences

| files | same text | results that agree |
|:------|----------:|-------------------:|
| the 56 files in `demos/` | 56 | 766 of 766 |
| the 10 files in `tests/extra/` | 8 | 111 of 111 |

The Java version is run from `target/bobj-0.9.jar`.  A result is a line such as `result Nat: 5`.  The comparison leaves out times,
the banner, spaces at the end of lines, and the message that Java prints at
the end of the input.  Eight of the demos have no results: they only define
modules, or stop at an error.  `demos/behavior/stack.bob`, for example, stops
early in both versions with the same parse error.

The 44 lessons of the editor in `../web` are compared item by item as well, by
`../web/test.cjs`. The induction scheme, and how it differs from version to
version, is described in `../web/INDUCTION.md`.

## Files

| file | contents |
|:-----|:---------|
| `Bobj/Base.lean` | names of modules, sorts, operations, the state |
| `Bobj/Signature.lean`, `Bobj/Term.lean` | signatures, terms |
| `Bobj/TermParser.lean` | the parser for mixfix terms |
| `Bobj/Engine.lean`, `Bobj/Float.lean` | matching, rewriting, `apply` |
| `Bobj/Module.lean`, `Bobj/View.lean` | modules, views, instantiation |
| `Bobj/Builtin.lean` | the built-in modules |
| `Bobj/Cred.lean` | cobases and coinduction |
| `Bobj/Web.lean`, `Bobj/J.lean` | entry points and JSON for the editor in `../web` |
| `WebTest.lean` | prints what the editor gets: `webtest FILE...` |
| `Bobj/Lexer.lean`, `Bobj/Syntax.lean`, `Bobj/Commands.lean` | tokens, declarations, commands |
