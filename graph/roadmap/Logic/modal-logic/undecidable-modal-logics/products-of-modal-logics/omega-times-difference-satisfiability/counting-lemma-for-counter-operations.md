# Counting lemma for the counter operation formulas

Let $\mathfrak F_0 = \langle W_0, R_0\rangle$ be a [strict linear order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), $\mathfrak F_1 = \langle W_1, \neq\rangle$ a [difference frame](../products-of-linear-orders-and-difference-frames.md), and $\mathfrak M$ a model based on the product $\mathfrak F_0 \times \mathfrak F_1$. Fix $n < \omega$, and suppose that the conjunction $\mathsf{grid}^{fw} \wedge \mathsf{counter}$ of the [forward grid formula](forward-grid-formula.md) and the [counter formulas](counter-formulas.md) for $n$ counters is true in $\mathfrak M$ at a point $\langle r_0, r_1\rangle$. Let $\langle a_k : k < \omega\rangle$ and $\langle b_k : k < \omega\rangle$ be sequences satisfying conditions (i)–(iv) of [the staircase lemma](forward-grid-staircase.md), which exist by that lemma. For $x \in W_0$ and $i < n$ let

$$
\Sigma_i(x) := \{y \in W_1 : p_i \wedge \neg q_i \text{ is true at } \langle x, y\rangle\}.
$$

Then, for every $k < \omega$ and $i < n$, with the [counter operation formulas](counter-operation-formulas.md):

- (i) if $\mathsf{fix}_i$ is true at $\langle a_k, r_1\rangle$, then $\Sigma_i(a_{k+1}) = \Sigma_i(a_k)$;
- (ii) if $\mathsf{inc}_i$ is true at $\langle a_k, r_1\rangle$, then $\Sigma_i(a_{k+1}) = \Sigma_i(a_k) \cup \{z\}$ for some $z \notin \Sigma_i(a_k)$;
- (iii) if $\mathsf{dec}_i$ is true at $\langle a_k, r_1\rangle$, then $\Sigma_i(a_{k+1}) = \Sigma_i(a_k) - \{z\}$ for some $z \in \Sigma_i(a_k)$.

## Remarks

The thesis states this as its Lemma 8.11 (Section 8.3.1, pp. 119–120), for the sequence $\langle a_k\rangle$ of its Lemma 8.9 and a rooted product model on the product of a strict linear order and a frame for the logic of difference frames; its set $\Sigma_i(x)$, formula (8.9) (p. 117), also asks $r_v R^+_v y$. The page states it for a difference frame as second component, where every $y$ meets that condition, for any point of the model and any sequences satisfying (i)–(iv) of the staircase lemma.

## Depends on

- [Strict total order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The forward grid formula](forward-grid-formula.md)
- [The counter formulas](counter-formulas.md)
- [The counter operation formulas](counter-operation-formulas.md)
- [The forward grid formula yields a staircase of immediate successors](forward-grid-staircase.md)

## Proof depends on

- [The counter formulas mark where a variable starts to hold](counter-formulas-mark-starts.md)

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, p. 117, the sets $\Sigma_i(x)$, formula (8.9); pp. 119–120, Lemma 8.11 and its proof.
