# The NSETH barrier for Max-Flow

Carmosino et al. (ITCS 2016, §§1 and 5) state that under NSETH, for every $\gamma>0$ there is no deterministic or zero-error fine-grained $(2^n,b)$-reduction from CNF-SAT on $n$ variables to Max-Flow at scale $b(m)=m^{1+\gamma}$. The oracle gives the maximum flow value between distinct terminals in a directed network of $m$ arcs with polynomially bounded nonnegative integer capacities and logarithmic-length vertex labels.

## Depends on

- [The nondeterministic strong exponential time hypothesis](nondeterministic-strong-exponential-time-hypothesis.md)
- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [Feasible flow on an arc network](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/is-arc-feasible.md)

## Proof depends on

- [The NSETH barrier for certifiable oracles](nseth-barrier-for-certifiable-oracles.md)
- [Two-sided certificates for Max-Flow](two-sided-certificates-for-max-flow.md)

## Expansion

- Fixed exponent saving for flow-value certification at scale $m^{1+\gamma}$ on networks with $m$ arcs.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
