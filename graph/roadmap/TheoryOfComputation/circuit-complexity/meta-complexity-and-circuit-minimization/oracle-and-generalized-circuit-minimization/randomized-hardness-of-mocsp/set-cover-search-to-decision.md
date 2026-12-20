# Set Cover search reduces to Set Cover decision

Given subsets $S_1,\ldots,S_t$ covering $[n]$ and a bound $1\le c\le n$, a deterministic polynomial-time algorithm with an oracle for Set Cover decision can find a cover of size at most $c$ whenever one exists. Its output in that case is a set of at most $c$ indices whose corresponding subsets have union $[n]$.

## Depends on

- [The SET COVER decision problem](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-dec.md)
- [Feasible set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-feasible.md)
- [Polynomial-time Turing (Cook) reduction](../../../../randomized-and-quantum-complexity/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Definition 2.5 and the search-to-decision reduction invoked in §1.4 and immediately before Corollary 3.5, pp. 34:9, 34:13 and 34:16.
