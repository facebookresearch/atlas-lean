# Randomized hardness of MOCSP

In the Minimum Oracle Circuit Size Problem (MOCSP), the oracle truth table is part of the input and circuit size counts wires. Ilango reduces Set Cover to MOCSP by giving each set a row of a random truth table: the row shows the bits at positions labeled by that set and is zero elsewhere. Taking the OR of the rows of any cover recovers the entire table. Its wire upper bound holds for every choice of the random bits, whereas the lower bound holds with high probability.

## From Set Cover to MOCSP

- [The masked truth-table oracle of a set system](set-cover-oracle.md)
- [A set cover gives a wire upper bound](cover-wire-upper-bound.md)
- [The oracle with one truth-table position hidden](zeroed-column-oracle.md)
- [The masked oracle gives a wire lower bound with high probability](random-wire-lower-bound.md)
- [A one-sided reduction from factor-six Set Cover to MOCSP](six-set-cover-reduction.md)
- [MOCSP is NP-hard under one-sided randomized many-one reductions](one-sided-many-one-hardness.md)
- [Set Cover search reduces to Set Cover decision](set-cover-search-to-decision.md)
- [MOCSP is NP-hard under zero-error randomized Turing reductions](zero-error-turing-hardness.md)

Ilango writes $\mathrm{NP}\le_m^{\mathrm{RP}}\mathrm{MOCSP}$ for the many-one result and $\mathrm{NP}\le_T^{\mathrm{ZPP}}\mathrm{MOCSP}$ for the Turing result. The many-one reduction never loses a yes-instance; its only possible error is to turn a no-instance into a yes-instance. The zero-error reduction may ask several adaptive questions and uses the search-to-decision reduction for Set Cover to check a purported cover.

## What deterministic truth-table hardness would imply

Ilango adapts the circuit argument of Murray and Williams to MOCSP. The oracle queries in a truth-table reduction are all fixed before any answers arrive. The resulting separation of EXP from ZPP is conditional on deterministic truth-table hardness, not a consequence of either randomized hardness theorem.

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [Circuit complexity of a substring](substring-circuit-bound.md)
- [Nondeterministic time hierarchy for constructible time bounds](nondeterministic-time-hierarchy.md)
- [Nondeterministic exponential time is not contained in NP](nexp-not-contained-in-np.md)
- [Truth-table hardness and small circuits for EXP imply EXP = NEXP](small-circuits-collapse.md)
- [Truth-table hardness of MOCSP separates EXP from NP ∩ P/poly](exp-versus-np-with-small-circuits.md)
- [Truth-table hardness of MOCSP separates EXP from ZPP](exp-versus-zpp.md)

The [linear-versus-quadratic case](../../../../hierarchy-theorems-and-barriers/nondet-time-hierarchy.md) is another instance of the nondeterministic time hierarchy; Appendix B uses the separation of polynomial from exponential nondeterministic time.

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorems 1.1, 1.2 and 3.1, Corollaries 3.4 and 3.5, and Appendix B.
- Cody D. Murray and R. Ryan Williams, [“On the (Non) NP-Hardness of Computing Circuit Complexity”](https://theoryofcomputing.org/articles/v013a004/v013a004.pdf), *Theory of Computing* 13(4), 2017, Lemma 2.3.
