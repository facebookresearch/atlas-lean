# Polylog-Turing completeness of MCSP separates EXP from ZPP

If MCSP is polylog-Turing complete for $\mathrm{NP}$, then $\mathrm{EXP}\ne\mathrm{ZPP}$, and for some constant $\varepsilon>0$,

$$
\mathrm{EXP}\ne\mathrm{NP}\cap\mathrm{SIZE}\!\left(2^{n^{\varepsilon}}\right).
$$

Here completeness means that MCSP is in $\mathrm{NP}$ and every language in $\mathrm{NP}$ reduces to it by a deterministic polynomial-time oracle computation making at most $(\log n)^{O(1)}$ queries on inputs of length $n$. Unlike a truth-table reduction, these queries may be adaptive. The size bound is on the nonuniform Boolean circuits for a language at input length $n$.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time Turing (Cook) reduction](../../../randomized-and-quantum-complexity/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [The adaptive-query step for the MCSP separations](adaptive-query-proof-for-mcsp.md)

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Theorem 4.5, p. 244.
