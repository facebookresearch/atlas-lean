# The counter formulas mark where a variable starts to hold

Let $\mathfrak F_0 = \langle W_0, R_0\rangle$ be a [strict linear order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), $\mathfrak F_1 = \langle W_1, \neq\rangle$ a [difference frame](../products-of-linear-orders-and-difference-frames.md), and $\mathfrak M$ a model based on the product $\mathfrak F_0 \times \mathfrak F_1$. Let $p$ be one of the variables $p_i$ and $q_i$ of the [counter formulas](counter-formulas.md), and suppose that $\mathsf{counter}(p)$ is true in $\mathfrak M$ at a point $\langle r_0, r_1\rangle$. Let $x, x' \in W_0$ and $y \in W_1$ be such that $x = r_0$ or $r_0 \mathrel{R_0} x$, and $x'$ is the immediate $R_0$-successor of $x$: $x \mathrel{R_0} x'$ and there is no $z \in W_0$ with $x \mathrel{R_0} z$ and $z \mathrel{R_0} x'$. Then:

- (i) if $\mathsf{start}(p)$ is true at $\langle x, y\rangle$, then $p$ is false at $\langle x, y\rangle$ and true at $\langle x', y\rangle$;
- (ii) if $\mathsf{start}(p)$ is false at $\langle x, y\rangle$, then $p$ is true at $\langle x, y\rangle$ if and only if it is true at $\langle x', y\rangle$.

## Remarks

The thesis states this as its Lemma 8.10 (Section 8.3.1, p. 118), for a rooted product model on the product of a strict linear order and a frame for the logic of difference frames, with the further condition $r_v R^+_v y$ on $y$. The page states it for a difference frame as second component, where every $y$ meets that condition, and for any point of the model.

## Depends on

- [Strict total order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The counter formulas](counter-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, p. 116, the setting of Theorem 8.8; p. 118, Lemma 8.10 and its proof.
