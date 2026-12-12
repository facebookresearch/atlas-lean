# Polynomial bridge from framed CNF words to native three-SAT

There is a total map from every raw binary word to the native finite-variable three-CNF formula representation such that the word belongs to the [canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md) if and only if the resulting native formula is satisfiable.

On a well-formed input, the map preserves the decoded clause list while replacing sparse natural-number variable names by finite labels. On a malformed input, it returns one fixed unsatisfiable formula. One deterministic finite-alphabet multi-stack machine computes the native formula's established bit encoding in time polynomial in the original raw word length.

## Depends on

- [Canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md)
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed total parsing, unsatisfiable fallback, and satisfiability-equivalence proof at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`totalRename` and `totalRename_satisfiable_iff`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryParsingLemmas.lean#L228-L257).
- Checked polynomial reduction and finite-alphabet certificate at the same commit: [`BinaryInputReduction.reduction` and `reduction_finiteAlphabet`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryInputReductionLemmas.lean#L36-L51).
