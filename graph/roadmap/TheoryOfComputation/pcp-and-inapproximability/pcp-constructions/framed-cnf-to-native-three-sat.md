# Polynomial bridge from framed CNF words to native three-SAT

A target three-CNF formula has a natural-number variable count $n$ and a finite list of clauses. Each literal has a variable index in $[n]$ and a sign bit, each clause has exactly three literal slots, and the formula is satisfiable when an assignment $[n]\to\{0,1\}$ makes every clause true. Its target bit code, `Complexity.formulaBits`, applies the existing self-delimiting natural-number code to the variable count, clause count, and then the variable index and sign of each of the three literals in every clause.

There is a total map `totalRename` from raw binary words to these target formulas. For every word, the target formula is satisfiable if and only if the word belongs to the [canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md). If decoding fails, the map returns the fixed target formula `rejectFormula`, which is unsatisfiable. If a word is the canonical encoding of a source formula $F$, the result is `renamed F`: this maps the attached source clause list one-for-one to target clauses, replaces its natural-number variable names by finite indices, preserves the clause count, and preserves satisfiability.

One deterministic finite-alphabet multi-stack machine computes `Complexity.formulaBits (totalRename input)` in time polynomial in the original raw word length.

The declarations above lie in the dependency closure of `theorem11`. This library's maintainers [recorded an independent check of that closure](binary-3sat-gap-reduction-to-simple-translation-unique-games.md) on 9 December 2026 using Comparator with only the three standard axioms, a kernel replay, and a second independent kernel.

## Depends on

- [Canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md)
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed target-formula and satisfiability definitions at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`Target.Literal`, `Target.Clause`, `Target.Formula`, and `Target.Formula.Satisfiable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Foundations/PinskerLemmas.lean#L490-L513).
- Fixed self-delimiting natural-number code at the same commit: [`encodeWord` and `encodeWords`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Model.lean#L145-L153).
- Fixed target bit-code definition at the same commit: [`literalWords`, `clauseWords`, `formulaWords`, and `formulaBits`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineSubroutineLemmas.lean#L363-L375).
- Fixed occurrence-preserving renaming and satisfiability proof at the same commit: [`BinaryOccurrenceRename.renamed`, `renamed_clause_count`, and `renamed_satisfiable_iff`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryFormulaLemmas.lean#L427-L497).
- Fixed total parsing, unsatisfiable fallback, and satisfiability-equivalence proof at the same commit: [`rejectFormula`, `reject_unsatisfiable`, `totalRename`, `totalRename_satisfiable_iff`, and `totalRename_encoded`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryParsingLemmas.lean#L228-L257).
- Polynomial-time computation and finite-alphabet certificate at the same commit: [`BinaryInputReduction.computation` and `computation_finiteAlphabet`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineBinaryInputReductionLemmas.lean#L28-L41).
