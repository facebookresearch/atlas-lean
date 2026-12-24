# Eleven-ninths maximin share approximation for chores

Let $n$ agents have additive cost functions $c_i(S) = \sum_{e \in S} c_i(e)$ with $c_i(e) \ge 0$ on a finite set $M$ of chores. The maximin share of agent $i$ is $\mu_i = \min_{(P_1, \dots, P_n)} \max_k c_i(P_k)$ over partitions of $M$ into $n$ bundles. There always exists a complete allocation $X$ with $c_i(X_i) \le \tfrac{11}{9}\, \mu_i$ for every agent.

## Remarks

The source's claims beyond the statement above. For each fixed $\varepsilon > 0$, Huang and Lu describe a polynomial-time method that gives every agent a bundle costing at most $(\tfrac{11}{9} + \varepsilon)\, \mu_i$. It uses a scheduling approximation scheme to estimate each maximin share before running the allocation procedure (arXiv:1907.04505v4, p. 12, after the proof of Theorem 1). Feige, Sapir and Tauber give a three-agent, nine-chore instance in which every allocation leaves some agent with a cost of at least $\tfrac{44}{43}\, \mu_i$. Their account adapts the argument for goods without giving the details (arXiv:2104.04977v2, Theorem 5 and Section 6, pp. 23–24).

## Proof sketch

After reduction to ordered instances, the algorithm builds bundles one at a time with a first-fit-decreasing procedure: the next bundle is filled with the largest chores that fit within $\tfrac{11}{9}$ of some agent's maximin share, and that agent takes it. The analysis mirrors the classical $\tfrac{11}{9}$ bound for first-fit-decreasing bin packing, comparing with each agent's own maximin partition.

## Proof depends on

- [Reduction to ordered instances for the maximin share](../ordered-instance-reduction/ordered-instance-reduction.md)

## Sources

- X. Huang, P. Lu, "An Algorithmic Framework for Approximating Maximin Share Allocation of Chores", EC 2021, arXiv:1907.04505.
- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, arXiv:2104.04977.
