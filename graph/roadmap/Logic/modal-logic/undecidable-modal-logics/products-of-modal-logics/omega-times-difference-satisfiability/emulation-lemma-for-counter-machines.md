# A model of the grid, counter and machine formulas yields a non-terminating computation

Let $\mathfrak F_0 = \langle W_0, R_0\rangle$ be a [strict linear order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), $\mathfrak F_1 = \langle W_1, \neq\rangle$ a [difference frame](../products-of-linear-orders-and-difference-frames.md), and $\mathfrak M$ a model based on the product $\mathfrak F_0 \times \mathfrak F_1$. Let $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ be a [counter machine](counter-machines-given-by-labelled-transitions.md), and suppose that the conjunction $\mathsf{grid}^{fw} \wedge \mathsf{counter} \wedge \varphi_{\mathcal M}$ of the [forward grid formula](forward-grid-formula.md), the [counter formulas](counter-formulas.md) for the $n$ counters of $\mathcal M$ and the [formula $\varphi_{\mathcal M}$](emulation-formula-of-a-counter-machine.md) is true in $\mathfrak M$ at a point $\langle r_0, r_1\rangle$. Let $\langle a_k : k < \omega\rangle$ and $\langle b_k : k < \omega\rangle$ be any sequences satisfying conditions (i)–(iv) of [the staircase lemma](forward-grid-staircase.md). Then $\mathcal M$ has a non-terminating [reliable computation](reliable-computations-of-a-counter-machine.md) $\langle (q_k, v_k) : k < \omega\rangle$ such that $\widehat S_{q_k}$ is true at $\langle a_k, b_k\rangle$ for every $k < \omega$.

## Remarks

The thesis states this as its Lemma 8.12, the Emulation Lemma (Section 8.3.1, pp. 121–122), for a rooted product model on the product of a strict linear order and a frame for the logic of difference frames. Its proof builds the computation with $v_k(i) = |\Sigma_i(a_k)|$, the number of points $y \in W_1$ at which $p_i \wedge \neg q_i$ is true at $\langle a_k, y\rangle$. The page states it for a difference frame as second component and for any point of the model.

## Depends on

- [Strict total order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [The forward grid formula](forward-grid-formula.md)
- [The counter formulas](counter-formulas.md)
- [The formula φ of a counter machine](emulation-formula-of-a-counter-machine.md)
- [The forward grid formula yields a staircase of immediate successors](forward-grid-staircase.md)

## Proof depends on

- [Counting lemma for the counter operation formulas](counting-lemma-for-counter-operations.md)

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, pp. 121–122, Lemma 8.12 and its proof.
