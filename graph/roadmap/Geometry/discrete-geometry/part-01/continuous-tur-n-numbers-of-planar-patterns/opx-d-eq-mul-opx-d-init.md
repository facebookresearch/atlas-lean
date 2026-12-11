# Patterns with a constant last coordinate

Let $P \subseteq \mathbb{R}^{d+1}$ be a set
whose points all have the same last coordinate, and let $\mathrm{Pr}(P) \subseteq \mathbb{R}^d$ be
the set obtained by deleting the last coordinate of each point of $P$. Then for every real number
$n$, $\mathrm{opx}(n, P, d + 1) = n \cdot \mathrm{opx}(n, \mathrm{Pr}(P), d)$.

## Remarks

**The source's version.** Geneson writes, "For any subset $P \subseteq \mathbb{R}^d$ and $n \in \mathbb{R}^+$, define $\mathrm{opx}(n,P,d)$ as the supremum of $\mu_d(S)$ over all open $P$-free subsets $S \subseteq [0, n]^d$", and "Given a subset $P \subseteq \mathbb{R}^{d+1}$, let $\mathrm{Pr}(P)$ denote the subset of points in $\mathbb{R}^d$ for which $(x_1,\ldots,x_d) \in \mathrm{Pr}(P)$ if and only if there exists $x_{d+1}$ such that $(x_1,\ldots,x_d,x_{d+1}) \in P$", and states: "Proposition 5.6. If all elements of $P \subseteq \mathbb{R}^{d+1}$ have the same last coordinate, then $\mathrm{opx}(n,P,d + 1) = n\,\mathrm{opx}(n,\mathrm{Pr}(P),d)$" (Section 5).

## Sources

- Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Proposition 5.6.
