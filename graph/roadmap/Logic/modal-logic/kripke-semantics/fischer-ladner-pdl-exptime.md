# Fischer–Ladner and Pratt: PDL satisfiability is EXPTIME-complete

Satisfiability of propositional dynamic logic of regular programs is complete for deterministic exponential time, and every satisfiable formula has a model of exponential size built from its Fischer–Ladner closure.

**Theorem (Fischer and Ladner, 1979; Pratt, 1980).** Let PDL be propositional dynamic logic over infinite sets of atomic programs and of proposition letters, of which each formula uses finitely many, with programs built by composition, nondeterministic choice, iteration and tests. The length of a formula counts all its symbols, those inside programs and tests included. Every satisfiable PDL formula $\varphi$ of length $n$ is satisfiable in a Kripke model with at most $2^{n}$ states (small model property), obtained by filtration through the Fischer–Ladner closure of $\varphi$. Satisfiability of PDL is $\mathrm{EXPTIME}$-hard (Fischer and Ladner) and decidable in deterministic time $2^{O(n)}$ (Pratt), hence $\mathrm{EXPTIME}$-complete.

## Expansion

Filtration through the Fischer–Ladner closure, a set of at most linearly many subformulas closed under unfolding of program modalities, yields a model whose states are subsets of the closure; correctness requires the closure rules for iteration. Hardness encodes alternating polynomial-space Turing machines. It needs atomic programs: without them every program is built from tests and denotes a part of the identity relation, so a formula is satisfiable if and only if it holds in a model with one state, and satisfiability is in $\mathrm{NP}$. Pratt's upper bound eliminates, from the set of all Hintikka sets over the closure, those whose diamond formulas are unfulfilled, an iteration that terminates in exponentially many rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The Fischer–Ladner closure of a PDL formula and filtration through it
- Elimination of Hintikka sets with unfulfilled eventualities, in the style of Pratt's method

## Depends on

- [Fischer–Ladner closure for PDL](../propositional-dynamic-logic/fischer-ladner-closure.md)

## Proof depends on

- [Fischer–Ladner closure for PDL](../propositional-dynamic-logic/fischer-ladner-closure.md)

## Sources

- M. J. Fischer and R. E. Ladner, "Propositional dynamic logic of regular programs", Journal of Computer and System Sciences 18(2) (1979), 194–211, [doi:10.1016/0022-0000(79)90046-1](https://doi.org/10.1016/0022-0000%2879%2990046-1) (main theorems).
- V. R. Pratt, "A near-optimal method for reasoning about action", Journal of Computer and System Sciences 20(2) (1980), 231–254, [doi:10.1016/0022-0000(80)90061-6](https://doi.org/10.1016/0022-0000%2880%2990061-6) (main theorem).
