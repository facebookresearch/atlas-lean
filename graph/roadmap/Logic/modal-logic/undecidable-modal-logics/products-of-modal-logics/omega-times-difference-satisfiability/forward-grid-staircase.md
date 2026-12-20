# The forward grid formula yields a staircase of immediate successors

Let $\mathfrak F_0 = \langle W_0, R_0\rangle$ be a [strict linear order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), $\mathfrak F_1 = \langle W_1, \neq\rangle$ a [difference frame](../products-of-linear-orders-and-difference-frames.md), and $\mathfrak M$ a model based on the product $\mathfrak F_0 \times \mathfrak F_1$, whose points are the pairs $\langle x, y\rangle$ with $x \in W_0$ and $y \in W_1$. For $x, x' \in W_0$, call $x'$ the *immediate $R_0$-successor* of $x$ if $x \mathrel{R_0} x'$ and there is no $z \in W_0$ with $x \mathrel{R_0} z$ and $z \mathrel{R_0} x'$. If the [forward grid formula](forward-grid-formula.md) $\mathsf{grid}^{fw}$ is true in $\mathfrak M$ at a point $\langle r_0, r_1\rangle$, then there are sequences $\langle a_k \in W_0 : k < \omega\rangle$ and $\langle b_k \in W_1 : k < \omega\rangle$ such that, for every $k < \omega$:

- (i) $a_0 = r_0$, and $a_k$ is the immediate $R_0$-successor of $a_{k-1}$ whenever $k > 0$;
- (ii) $b_0 = r_1$, and $b_k \neq r_1$ whenever $k > 0$;
- (iii) $c$ is true at $\langle a_k, b_k\rangle$;
- (iv) if $k > 0$, then $d$ is true at $\langle a_{k-1}, b_k\rangle$.

## Remarks

The thesis states this as its Lemma 8.9 (Section 8.3.1, p. 117), for a rooted product model on the product of a strict linear order and a frame for the logic of difference frames, with the formula true at the point $\langle r_h, r_v\rangle$ and (ii) reading $r_v R_v b_k$. The page states it for a difference frame as second component and for any point of the model.

## Depends on

- [Strict total order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The forward grid formula](forward-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, p. 115, strict linear orders and immediate successors; p. 116, the setting of Theorem 8.8; p. 117, Lemma 8.9 and its proof.
