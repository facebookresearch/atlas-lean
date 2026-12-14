# Polynomial-time reduction from framed three-slot CNF words to three-CNF

There is a total map $R$ from binary words to [finite-variable three-CNF formulas](finite-variable-three-cnf-bit-code.md) such that, for every word $w$, the formula $R(w)$ is satisfiable if and only if $w$ belongs to the [canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md).

On a valid word encoding a source formula $F$ with $m$ clauses, list its $3m$ variable-name occurrences in clause and literal order. The target has $n=3m$ variable slots, and a source name is replaced by the first position where that name occurs in the list; signs and clause order are unchanged. Repeated names may therefore leave unused target slots. The result has exactly $m$ clauses and is satisfiable exactly when $F$ is.

A deterministic finite-alphabet multi-stack machine computes the bit code $\langle R(w)\rangle$ in time polynomial in $|w|$. Thus $w\mapsto\langle R(w)\rangle$ is a [polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) between the two encoded decision problems.

## Depends on

- [Canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md)
- [Finite-variable three-CNF formulas and their bit code](finite-variable-three-cnf-bit-code.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

None.

## Sources

- Fixed occurrence-preserving renaming and satisfiability proof at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`BinaryOccurrenceRename.renamed`, `renamed_clause_count`, `renamed_variable_count`, and `renamed_satisfiable_iff`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryFormulaLemmas.lean#L427-L497).
- Fixed total parsing, unsatisfiable fallback, and satisfiability-equivalence proof at the same commit: [`rejectFormula`, `reject_unsatisfiable`, `totalRename`, `totalRename_satisfiable_iff`, and `totalRename_encoded`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryParsingLemmas.lean#L228-L257).
- Polynomial-time computation and finite-alphabet certificate at the same commit: [`BinaryInputReduction.computation` and `computation_finiteAlphabet`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryInputReductionLemmas.lean#L28-L41).
