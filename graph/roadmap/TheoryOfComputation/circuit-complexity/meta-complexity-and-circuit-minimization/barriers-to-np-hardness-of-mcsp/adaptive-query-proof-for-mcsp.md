# The adaptive-query step for the MCSP separations

In a Turing reduction the next MCSP query can depend on earlier answers. For the polylog-Turing result, the proof must therefore treat an adaptive computation rather than a list of queries computed from the input in advance.

## Expansion

Specify the adaptive reduction and its polylogarithmic query bound, and give the argument that carries the two EXP separations through with that bound. Account for how the proof obtains the needed queries when their generation depends on the oracle answers. This is the proof obligation for the polylog-Turing case, not an assumption that a nonadaptive list is available.

## Depends on

- [Polynomial-time Turing (Cook) reduction](../../../randomized-and-quantum-complexity/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, comparison of the two reduction types, p. 238, and Theorem 4.5, p. 244.
