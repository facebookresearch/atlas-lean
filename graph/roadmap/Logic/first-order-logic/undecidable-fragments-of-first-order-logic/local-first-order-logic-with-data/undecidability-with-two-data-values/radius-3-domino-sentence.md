# The radius-3 sentence of a domino system

Let $\mathcal D = (D, H_D, V_D)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md): a finite set $D$ of dominoes with relations $H_D, V_D \subseteq D \times D$. Read each domino $d \in D$ as a unary predicate, with $D$ disjoint from $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$. The *radius-$3$ sentence of $\mathcal D$* is the sentence of [$3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{\mathrm{grid}} \uplus D, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$](../local-first-order-logic-with-data.md)

$$
\begin{aligned}
\varphi_{\mathcal D} = {} & \forall x.\,\Big\langle\!\Big\langle \bigvee_{d \in D} d(x) \wedge \bigwedge_{d \ne d' \in D} \neg (d(x) \wedge d'(x)) \Big\rangle\!\Big\rangle^3_x\\
& \wedge \forall x.\,\Big\langle\!\Big\langle \forall y.\,\varphi_H(x, y) \to \bigvee_{(d, d') \in H_D} d(x) \wedge d'(y) \Big\rangle\!\Big\rangle^3_x\\
& \wedge \forall x.\,\Big\langle\!\Big\langle \forall y.\,\varphi_V(x, y) \to \bigvee_{(d, d') \in V_D} d(x) \wedge d'(y) \Big\rangle\!\Big\rangle^3_x,
\end{aligned}
$$

where $\varphi_H$ and $\varphi_V$ are the [grid formulas](horizontal-and-vertical-grid-formulas.md) and the $3$-views are computed with the comparison symbols $\{{}_1{\sim}_1, {}_2{\sim}_2\}$.

## Remarks

The source introduces "a formula $\varphi_{\mathcal D}$ from the logic $3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, D, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ that guarantees that, if a data structure corresponding to a grid satisfies $\varphi_{\mathcal D}$, then it can be embedded into $\mathcal D$" (p. 1:27), and uses it as a formula of "$3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{grid} \uplus D, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$" in Proposition 3.25 (p. 1:27). The page takes the set of unary predicates to be $\Sigma_{\mathrm{grid}} \uplus D$, since $\varphi_H$ and $\varphi_V$ use the predicates of $\Sigma_{\mathrm{grid}}$.

## Depends on

- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The horizontal and vertical grid formulas over two data values](horizontal-and-vertical-grid-formulas.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.2, the definition of $\varphi_{\mathcal D}$ (p. 1:27).
