# An optimal martingale plan from a continuous law splitting in three points

For the cost $c(x, y) = (y - x)^4$, there are probability measures $\mu \preceq_C \nu$ with finite first moment, $\mu$ without atoms and concentrated on $]0, 1/5[$, and an optimal martingale transport plan $\pi$ from $\mu$ to $\nu$ such that $\pi_x$ has exactly three support points for $\mu$-almost every $x$. So the bound $k = 3$ of the theorem on [splitting in at most $k$ points](optimal-martingale-plans-split-in-at-most-k-points.md) is attained for this cost, whose derivative $4z^3$ meets affine functions in at most three points.

## Depends on

- [Optimal martingale plans split mass in at most k points](optimal-martingale-plans-split-in-at-most-k-points.md)

## Proof depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof route

The proof builds a dual certificate: with $F(x, y) = 4x (y + x/2)(y + 1 - x)(y - 1 - x)$ and $\psi(y) = y^4 - \max_{x \in [0, 1/2]} F(x, y)$, the inequality $(y - x)^4 \ge a_3(x) + b_3(x) y + \psi(y)$ holds on $[0, 1/2] \times \mathbb R$ for explicit polynomials $a_3, b_3$, with equality exactly where $x$ maximizes $F(\cdot, y)$, so any martingale plan concentrated on the equality set is optimal for its marginals. It then uses that for $x \in\, ]0, 1/5[$ exactly three $y$ in $]-1, 0[ \cup\, ]1, 2[$ have $x$ as their maximizer, near $-1$, $0$ and $1$, from sign checks on $\partial_x F$, and takes a martingale plan with three-point conditional laws on those points. A proof must establish: the polynomial sign claims, including those at $x = 1/2$; the choice of $\mu$; and the conditional weights (a one-parameter family for each $x$) and their measurability.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.3.2, the construction (20)–(22) and Figure 4.
