# A domino system tiles some square torus exactly when its radius-3 sentence with the grid sentence is satisfiable

Let $\mathcal D = (D, H_D, V_D)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), with its dominoes read as unary predicates disjoint from $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$. Then the following are equivalent:

1. $\mathcal D$ admits a periodic tiling: for some $m \ge 1$ there is a [tiling](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md) of $\mathbb Z_m \times \mathbb Z_m$ by $\mathcal D$;
2. the sentence $\varphi^{3\text{-}\mathrm{loc}}_{\mathrm{grid}} \wedge \varphi_{\mathcal D}$ of $3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{\mathrm{grid}} \uplus D, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$, the conjunction of the [radius-$3$ grid sentence](radius-3-grid-sentence.md) and the [radius-$3$ sentence of $\mathcal D$](radius-3-domino-sentence.md), is satisfied by some [$2$-data structure](../local-first-order-logic-with-data.md) over $\Sigma_{\mathrm{grid}} \uplus D$.

## Remarks

The source states: "Proposition 3.25. Given $\mathcal D = (D, H_D, V_D)$ a domino system, $\mathcal D$ admits a periodic tiling iff the $3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{grid} \uplus D, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ formula $\varphi^{3\text{-}loc}_{grid} \wedge \varphi_{\mathcal D}$ is satisfiable." (p. 1:27), where "For a domino system $\mathcal D$, a periodic tiling is a morphism $\tau : \mathcal G_m \to \mathcal D$ for some $m$ and we say that $\mathcal D$ admits a periodic tiling if there exists a periodic tiling of $\mathcal D$." (p. 1:23).

## Depends on

- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The radius-3 grid sentence](radius-3-grid-sentence.md)
- [The radius-3 sentence of a domino system](radius-3-domino-sentence.md)

## Proof depends on

- [The grid formulas recover the torus grid from the grid data structure](grid-formulas-recover-the-torus-grid.md)
- [The grid data structure satisfies the radius-3 grid sentence](grid-data-structure-satisfies-radius-3-grid-sentence.md)
- [Models of the radius-3 grid sentence are grid-like](models-of-radius-3-grid-sentence-are-grid-like.md)

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1, the definition of periodic tilings (p. 1:23), and Section 3.2.2, Proposition 3.25 and its proof (p. 1:27).
