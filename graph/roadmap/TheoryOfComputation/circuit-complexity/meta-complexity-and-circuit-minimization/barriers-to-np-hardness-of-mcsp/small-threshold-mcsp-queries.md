# Exhaustive search for small-threshold MCSP queries

Fix $\delta>0$. Consider the MCSP queries produced on an input of length $n$ by a fixed polynomial-time truth-table reduction to MCSP. For a well-formed query $(x,k)$, where $x$ is a binary truth table of power-of-two length and $0\le k<n^{\delta}$, exhaustive circuit search decides membership in MCSP in time $2^{O(n^{\delta}\log n)}$.

## Proof sketch

The search enumerates Boolean circuits of size at most $k$ and checks whether any of them computes the truth table $x$. The reduction's polynomial running time bounds the length of $x$ by a polynomial in $n$. The circuit enumeration gives the stated bound; it is not necessary to enumerate circuits up to the threshold of a large query.

## Depends on

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, proof of Claim 4.1.1, p. 242, and brute-force step in the proof of Claim 4.3.1, p. 243.
