# WantedExt

Target statements: established results awaiting Lean proofs, and open problems.
They live apart so that no proved library can pick one up through an import.
[Library roles](../../docs/contributing/code-style.md#library-roles) says what
WantedExt may import, and what may import it.

## Stating a target

- `theorem_wanted` states a proposition, without proving or assuming it.
  `def_wanted` stands for missing data or a missing construction.
- A module that uses either must import `Batteries.Util.ProofWanted` directly.
- Reuse the proved models' definitions rather than copying them here.
- Don't use `sorry`, `sorryAx`, `admit`, custom axioms or `native_decide`.
- A name ending in `_holds` or `_refuted` gives the target, not its status: a
  `*_refuted` target is the negation of the named proposition, and neither ending
  says that anything has been proved or refuted. A docstring that gives a status
  attributes it to a source and that source's date.

## Retiring a proved target

When you prove a `theorem_wanted`, retire it in the same pull request, even if your proof
has a different name:

1. Delete the `theorem_wanted`.
2. In the module that proves it, put a theorem with the target's full name, statement and
   docstring, so that its graph page stays linked. If your proof has another name, use it
   to prove this theorem.
3. Delete each `WantedExt` module that no remaining target needs, after moving what it
   proves to a proved library.

`scripts/checks/check_wanted_modules.py` flags modules that declare nothing or
that no target needs, and targets already proved under the same full name.

## Splitting an NP-completeness proof

These names are in `Cslib.Complexity`. `NPHard X` says that every language in NP
has a polynomial-time many-one reduction *to* `X`, not that `X` is in NP;
`NPComplete X` needs both. For a fixed language `X`, state two targets:

1. `X ∈ NP`: a polynomially bounded certificate, and a verifier that runs in
   polynomial time on the actual encoding.
2. `PolyManyOneRed S X`, from a named language `S` already proved NP-complete. It
   must preserve the answer on every input, malformed encodings included. For
   CONNECTED DOMINATING SET, reduce from VERTEX COVER, not to it.

`NPHard.of_polyManyOneRed` and `NPComplete.mk` then combine them. Don't add a third
ready `theorem_wanted` for the combined result: the graph keeps the original
NP-completeness page, with both targets as proof prerequisites.

If the claim is that *some fixed grammar* has an NP-complete membership language,
both targets must be about the same grammar. Construct it with its reduction, then
show that its language is in NP: two separate existence claims could be about
different grammars.
