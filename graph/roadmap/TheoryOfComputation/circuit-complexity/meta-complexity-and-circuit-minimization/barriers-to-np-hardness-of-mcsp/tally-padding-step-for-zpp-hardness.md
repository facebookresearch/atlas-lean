# The tally padding step in Fu’s ZPP-hardness argument

Fu’s proof of the ZPP-hardness separation starts with a tally language decidable in zero-error time $2^{O(n)}$ but not in $\mathrm{ZPP}$. It uses padded unary inputs $1^{2^n+n}$ and a language recording bits of the nonadaptive MCSP queries on those inputs.

## Expansion

Isolate the tally-language separation and padding used in Fu’s Theorem 18 and its tally specialization. Under the temporary assumption $\mathrm{EXP}=\mathrm{ZPP}$, track why the bit language for the queries has polynomial-size circuits, how this bounds the thresholds requiring exhaustive search, and how the simulation contradicts hardness of the original tally language. State the density and gap hypotheses for the tally family used in the specialization.

## Depends on

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [ZPP is contained in RP](../../../complexity-classes/time-and-space-complexity-classes/zpp-subset-rp.md)
- [RP is contained in BPP](../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-bpp.md)
- [Adleman's theorem: BPP is contained in P/poly](../../../randomized-and-quantum-complexity/adleman.md)

## Sources

- Bin Fu, [“Hardness of Sparse Sets and Minimal Circuit Size Problem”](https://doi.org/10.1007/978-3-030-58150-3_39), COCOON 2020, pp. 484–495.
- [Full version, arXiv:2003.00669v2](https://arxiv.org/abs/2003.00669v2), Section 5, Lemma 17, proof of Theorem 18, and Corollaries 19–21.
