# The induction scheme in Java BOBJ and in the Lean version

`lean/tests/extra/induction.bob` and lesson 35 (`examples/35-sum-proof.bob`)
hold the scheme with `NIND`, `TERM`, `GOAL`, `SCHEME`, `NINDV`, `SUMV` and
`SUM-PROOF`. In both versions `red proof .` gives `true`, and `show SUM-PROOF .`
gives the same text. The Lean version has no code that knows the example.
`lean/tests/extra/schemes.bob` uses several schemes and claims in one file.

The oracle is `target/bobj-0.9.jar`, which calls itself 0.9.78.

## Forms that this Java version accepts

    th TERM[N :: NIND] is ... end
    th GOAL[N :: NIND][X :: TERM[N]] is ... end
    th SCHEME[N :: NIND, G :: GOAL[N]] is
      pr TERM[N] .
      pr B is G[view to TERM[N] is op x to 0 . end] .
      ...
    make SUM-PROOF is SCHEME[NINDV, SUMV] end

`demos/view/ind.bob`, which is distributed with BOBJ, has the simpler form with
the numbers built in. There the short notation `G[(s x).TERM]` works.

## Forms that it does not accept

These fail in both versions.

| Written | What happens | Instead |
|---------|--------------|---------|
| `G[(s x).TERM[N]]` | syntax error: the short notation takes only a plain module name | `G[view to TERM[N] is op x to s x . end]` |
| `SCHEME[N :: NIND][G :: GOAL[N]]` | unknown module `(G:GOAL...)` | one group: `SCHEME[N :: NIND, G :: GOAL[N]]` |
| a short name for `TERM[N]`, with views to that name | an operation or sort is not found | repeat `TERM[N]` in the views |

## Forms that are accepted and do something else

Both versions behave the same way here, so the lessons avoid these forms.

- `op r to x`, a lone constant on the right, stays `x` in all three copies. The
  substitution reaches expressions only. `op r to 0 + x` works.
- `F[A][view to T is ... end]` at the top level, with a local view for the
  second group, does not rename. A named view does.
- After `make`, `red l.C .` answers `l`. The view replaces `l` in equations and
  leaves the constant itself alone. `let left = l` in the scheme shows it.
- `pr NAT` inside of a parameterized theory which is itself used as a parameter
  stops the matching of sorts, with an error in Java.
- Numerals of the built-in `NAT` in a view between parameterized modules can
  fail with "Unknown sort: sort Zero.NAT". A named constant works.

## What had to be fixed in the Lean version

All are general parts of instantiation, and each showed up with the scheme:

1. When an argument was itself a parameterized module, the change made by the
   inner view was lost. The step then compared the hypothesis with itself, and
   gave `true` for false claims.
2. Sorts of an `obj` were treated like sorts of a parameter if the module was
   defined after the scheme.
3. The short names `B`, `H`, `C` of one scheme were found again in a second one
   in the same file, without the substitution.
4. The names of the parameters of a view were not looked up when it had more
   than one, and a later one depended on an earlier.

## Where the answers differ

- Java leaves out a substitution when both parameters of a module become the
  same sort and use the same operation name: `PAIR[PLUS, TIMES]` over `Nat`
  multiplies nowhere. The Lean version keeps them apart.
- With `F :: FORMULA[NUM]`, a parameter whose theory is already instantiated,
  and a local view as its argument, Java stops with an internal error
  ("Cannot read field name"). The Lean version goes on, but does not always
  substitute. Write the first parameter out, as `SCHEME` does.

## The published text

The scheme here was put together from the description in the paper by Goguen
and Lin, "Specifying, Programming and Verifying with Equational Logic", and from
the examples on the BOBJ site and in `demos/view`. It has not been compared with
the listings in the paper line by line.
