# Enclosing a finite convex hull by a disk

Let $P$ be the convex hull of a nonempty finite set $V\subseteq\mathbb R^2$, and let $\bar B(o,R)$ be the closed disk of radius $R\ge 0$ centered at $o$. The disk contains $P$ if and only if

$$
\|v-o\|^2\le R^2 \qquad\text{for every }v\in V.
$$

The condition uses any finite generating set of the convex hull; it does not require the center to coincide with the center of an inscribed disk.

## Depends on

## Proof depends on

## Sources

- Stephen Boyd and Lieven Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press (2004), §8.4.1, pp. 410–411, “Minimum volume ellipsoid covering a finite set,” immediately before and after (8.11). Apply its containment equivalence to disks and use the squared norm constraints there; the radius-zero case is containment in a singleton.
