# Cartan formula for Steenrod operations

Steenrod squares and odd-prime reduced powers satisfy the multiplicative Cartan formula on cup products and cross products: the total Steenrod operation $\operatorname{Sq} = \sum_{k \ge 0} \operatorname{Sq}^k$ (at $p = 2$) and $P = \sum_{k \ge 0} P^k$ (at odd prime $p$) are ring homomorphisms on mod-$p$ cohomology.

Let $(X; A, B)$ be an excisive CW triad, and let $x \in H^r(X, A; \mathbb{F}_p)$ and $y \in H^s(X, B; \mathbb{F}_p)$.

1. For $p = 2$ and every integer $k \ge 0$,

$$
\operatorname{Sq}^k(x \smile y) = \sum_{i+j=k} \operatorname{Sq}^i(x) \smile \operatorname{Sq}^j(y),
$$

with the identical formula holding for external cross products $\operatorname{Sq}^k(x \times y) = \sum_{i+j=k} \operatorname{Sq}^i(x) \times \operatorname{Sq}^j(y)$. In particular, for any degree-$1$ class $u \in H^1(X; \mathbb{F}_2)$ and any $m \ge 1$, $\operatorname{Sq}^k(u^m) = \binom{m}{k} u^{m+k} \pmod 2$.
2. For an odd prime $p$ and every integer $k \ge 0$,

$$
P^k(x \smile y) = \sum_{i+j=k} P^i(x) \smile P^j(y), \qquad \beta(x \smile y) = \beta(x) \smile y + (-1)^r x \smile \beta(y),
$$

where $\beta$ is the mod-$p$ Bockstein homomorphism. For any degree-$2$ class $v \in H^2(X; \mathbb{F}_p)$ and any $m \ge 1$, $P^k(v^m) = \binom{m}{k} v^{m+k(p-1)} \pmod p$.

## Depends on

- [Mod-2 Steenrod squares](steenrod-squares.md)
- [Odd-prime Steenrod reduced powers and Adem relations](steenrod-reduced-powers-odd-prime.md)
- [The cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)

## Proof depends on

- [Mod-2 Steenrod squares](steenrod-squares.md)
- [Odd-prime Steenrod reduced powers and Adem relations](steenrod-reduced-powers-odd-prime.md)
- [The cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Graded commutativity of the cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product-graded-commutativity.md)

## Sources

- N. E. Steenrod and D. B. A. Epstein, [*Cohomology Operations*](https://doi.org/10.1515/9781400881734), Annals of Mathematics Studies **50**, Princeton University Press, 1962, Chapter I, Section 1, Axiom 5, and Chapter VI, Section 1.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.L, pp. 489–492.
