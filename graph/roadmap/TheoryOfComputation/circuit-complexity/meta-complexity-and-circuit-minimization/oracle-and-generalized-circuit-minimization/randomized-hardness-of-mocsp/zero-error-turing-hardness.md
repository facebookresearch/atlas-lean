# MOCSP is NP-hard under zero-error randomized Turing reductions

For every language $L\in\mathrm{NP}$ there is a probabilistic polynomial-time oracle Turing machine with oracle MOCSP. On each input $x$ it returns the correct membership bit for $L$ or reports “don’t know.” It never returns an incorrect bit, and on each input the probability of “don’t know” is at most $1/2$. The machine may make adaptive oracle queries.

## Depends on

- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)
- [ZPP](../../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Polynomial-time Turing (Cook) reduction](../../../../randomized-and-quantum-complexity/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)

## Proof depends on

- [MOCSP is NP-hard under one-sided randomized many-one reductions](one-sided-many-one-hardness.md)
- [Set Cover search reduces to Set Cover decision](set-cover-search-to-decision.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorem 1.1, §2 (Turing reductions), and Corollary 3.5, pp. 34:4, 34:12 and 34:16.
