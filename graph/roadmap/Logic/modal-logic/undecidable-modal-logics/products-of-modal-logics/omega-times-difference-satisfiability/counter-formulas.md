# The counter formulas

Fix $n < \omega$ and propositional variables $p_i$, $q_i$, $\mathsf{start}(p_i)$ and $\mathsf{start}(q_i)$ for $i < n$, distinct from one another and from the variables $c$ and $d$ of the [forward grid formula](forward-grid-formula.md). With the abbreviations of the [forward grid formula](forward-grid-formula.md), for each $p \in \{p_i, q_i : i < n\}$ let $\mathsf{counter}(p)$ be the conjunction of the two formulas

$$
\Box_0^+\Box_1^+\bigl(\mathsf{start}(p) \leftrightarrow (\neg p \wedge \Box_0 p)\bigr)
\qquad\text{and}\qquad
\Box_0^+\Box_1^+(p \to \Box_0 p),
$$

and let $\mathsf{counter}$ denote the conjunction of the formulas $\mathsf{counter}(p)$ for all $p \in \{p_i, q_i : i < n\}$ together with the formulas

$$
\Box_0^+\Box_1^+(q_i \to p_i) \qquad (i < n).
$$

For $n = 0$ the conjunction $\mathsf{counter}$ is empty; the page reads an empty conjunction as $\top$.

## Remarks

The thesis introduces $p_i$ to mark where counter $i$ is incremented, true from then on, $q_i$ to mark, by covering $p_i$, where it is later decremented, and $\mathsf{start}(p_i)$ and $\mathsf{start}(q_i)$ to mark where $p_i$ and $q_i$ first hold (Section 8.3.1, pp. 117–118). It writes the formulas with $\Box^+_h$ and $\Box^+_v$ for $\Box_0^+$ and $\Box_1^+$, as (8.10), (8.11) and (8.12) (p. 118). The page adds that the variables are distinct from one another and from $c$ and $d$, and the reading of the empty conjunction.

## Depends on

- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The forward grid formula](forward-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, pp. 117–118, the variables $p_i$, $q_i$, $\mathsf{start}(p_i)$ and $\mathsf{start}(q_i)$, the formulas $\mathsf{counter}(p)$, (8.10) and (8.11), and $\mathsf{counter}$, with (8.12).
