# The radius-2 sentence of a domino system

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md). Read each domino $\delta \in D$ as a unary predicate and add three further unary predicates $\mathsf h, \mathsf v, \mathsf d$. The *radius-$2$ sentence of $\mathcal D$* is the sentence

$$
\varphi^{2\text{-}\mathrm{loc}}_{\mathcal D} = \forall x.\, \langle\!\langle \psi_{\mathcal D}(x) \rangle\!\rangle^2_x
$$

of [$2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, D \uplus \{\mathsf h, \mathsf v, \mathsf d\}, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\}]$](../local-first-order-logic-with-data.md), where $\psi_{\mathcal D}(x)$ is the conjunction of the following formulas; $\mathsf p$ stands for $\mathsf h$ and for $\mathsf v$ in turn.

1. Exactly one of $\mathsf h, \mathsf v, \mathsf d$ and exactly one $\delta \in D$ holds at $x$.
2. $\exists y.\,(x \mathrel{{}_1{\sim}_1} y \wedge \mathsf h(y))$, $\exists y.\,(x \mathrel{{}_1{\sim}_1} y \wedge \mathsf v(y))$ and $\exists y.\,(x \mathrel{{}_1{\sim}_1} y \wedge \mathsf d(y))$.
3. $\forall y.\,\forall z.\,\bigl((x \mathrel{{}_1{\sim}_1} y \wedge x \mathrel{{}_1{\sim}_1} z \wedge \mathsf p(y) \wedge \mathsf p(z)) \to y \mathrel{{}_2{\sim}_2} z\bigr)$.
4. $\exists y.\,(x \mathrel{{}_1{\sim}_2} y \wedge \mathsf p(y))$.
5. $\mathsf d(x) \to \forall y.\,\bigl((x \mathrel{{}_1{\sim}_1} y \wedge \mathsf h(y)) \to \exists z.\,(\mathsf v(z) \wedge z \mathrel{{}_1{\sim}_2} y \wedge z \mathrel{{}_2{\sim}_2} x)\bigr)$, and the same formula with $\mathsf h$ and $\mathsf v$ exchanged.
6. $\forall y.\,\bigl(x \mathrel{{}_1{\sim}_1} y \to \bigwedge_{\delta \in D} (\delta(x) \leftrightarrow \delta(y))\bigr)$.
7. $\forall y.\,\bigl((x \mathrel{{}_1{\sim}_2} y \wedge \mathsf h(y)) \to \bigvee_{(\delta, \delta') \in D_H} (\delta(y) \wedge \delta'(x))\bigr)$, and the same formula with $\mathsf v$ and $D_V$ instead of $\mathsf h$ and $D_H$.

The intended models have the positions of a grid as data values. A node with data values $(p, q)$ labelled $\mathsf h$, $\mathsf v$ or $\mathsf d$ says that $q$ is the horizontal, the vertical or the diagonal neighbour of $p$, and its domino is the one placed at $p$.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Expansion

- Compare this sentence with the radius-$2$ grid sentence in Section 3.2.3
  of Bollig, Sangnier and Stietel, including what the nodes label and how
  the diagonal comparison is used.

## Sources

- ATLAS, [Local first-order logic with data](../local-first-order-logic-with-data.md) and [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), for the logic and for domino systems. The sentence is defined here.

## Related topics

- [The radius-3 sentence of a domino system](radius-3-domino-sentence.md), where the nodes are the positions of the grid and the diagonal comparison is not used.
