# ZPP-hardness of MCSP separates EXP from ZPP

If every language in $\mathrm{ZPP}$ has a polynomial-time truth-table reduction to MCSP, then $\mathrm{EXP}\ne\mathrm{ZPP}$. The hypothesis is **hardness** for $\mathrm{ZPP}$: it does not require MCSP itself to belong to $\mathrm{ZPP}$.

Fu obtains the separation already from hardness for an appropriate subclass of tally languages in $\mathrm{ZPP}$; the statement here assumes hardness for the whole class.

## Depends on

- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [The tally padding step in Fu’s ZPP-hardness argument](tally-padding-step-for-zpp-hardness.md)

## Sources

- Bin Fu, [“Hardness of Sparse Sets and Minimal Circuit Size Problem”](https://doi.org/10.1007/978-3-030-58150-3_39), COCOON 2020, pp. 484–495, abstract.
- [Full version, arXiv:2003.00669v2](https://arxiv.org/abs/2003.00669v2), Section 5, Corollary 21; see Theorem 18 and Corollary 20 for the tally argument.
