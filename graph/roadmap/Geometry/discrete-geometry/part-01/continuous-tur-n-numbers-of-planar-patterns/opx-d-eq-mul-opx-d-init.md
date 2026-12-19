# Patterns with a constant last coordinate

Let $P \subseteq \mathbb{R}^{d+1}$ be a set
whose points all have the same last coordinate, and let $\mathrm{Pr}(P) \subseteq \mathbb{R}^d$ be
the set obtained by deleting the last coordinate of each point of $P$. Then for every real number
$n$, $\mathrm{opx}(n, P, d + 1) = n \cdot \mathrm{opx}(n, \mathrm{Pr}(P), d)$.

## Remarks

**The source's version.** Geneson defines, for $P \subseteq \mathbb{R}^d$ and $n \in \mathbb{R}^+$, $\mathrm{opx}(n,P,d)$ as the supremum of $\mu_d(S)$ taken over the open subsets $S \subseteq [0, n]^d$ that are $P$-free, and, for $P \subseteq \mathbb{R}^{d+1}$, $\mathrm{Pr}(P)$ as the set of points $(x_1,\ldots,x_d) \in \mathbb{R}^d$ for which some $x_{d+1}$ gives $(x_1,\ldots,x_d,x_{d+1}) \in P$; his Proposition 5.6 states that when all elements of $P \subseteq \mathbb{R}^{d+1}$ share their last coordinate, $\mathrm{opx}(n,P,d + 1) = n\,\mathrm{opx}(n,\mathrm{Pr}(P),d)$ (Section 5).

## Sources

- Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Proposition 5.6.
