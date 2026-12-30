# Two-sided certificates for Max-Flow

Consider a directed network given by a list of $m$ arcs with nonnegative, polynomially bounded integer capacities and distinct terminals $s,t$. Vertex labels fit in $O(\log(2+m))$ bits. The oracle returns the maximum net outflow from $s$ subject to the capacity constraints and conservation away from $s,t$.

Carmosino et al. (ITCS 2016, §§1 and 5) state that the exact value has nondeterministic certificates in $\widetilde O(m)$ time.

**Derived here:** For a polynomially bounded integer threshold $K$, both the test that the value is at least $K$ and its complement admit nondeterministic algorithms in $O(m\log^d(2+m))$ time for some constant $d\ge 0$.

## Depends on

- [Feasible flow on an arc network](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/is-arc-feasible.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

- [Integral max-flow min-cut for arc networks](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/integral-flows-in-arc-networks/exists-nat-arc-max-flow-min-cut.md)

## Expansion

- Encodings of feasible flows and terminal cuts.
- Verification cost for capacity constraints and flow conservation on arc lists.
- Verification cost for flow values and cut capacities on arc lists.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
