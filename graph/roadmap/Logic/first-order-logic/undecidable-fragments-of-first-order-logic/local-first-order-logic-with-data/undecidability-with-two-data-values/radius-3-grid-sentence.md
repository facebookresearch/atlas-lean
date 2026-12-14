# The radius-3 grid sentence

The *radius-$3$ grid sentence* $\varphi^{3\text{-}\mathrm{loc}}_{\mathrm{grid}}$ is the following sentence of [$3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{\mathrm{grid}}, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$](../local-first-order-logic-with-data.md), built from the [grid formulas](horizontal-and-vertical-grid-formulas.md) $\varphi_H$ and $\varphi_V$ over $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$, with $\forall$, $\wedge$, $\to$ and exclusive or $\oplus$ as the usual abbreviations:

$$
\begin{aligned}
\varphi^{3\text{-}\mathrm{loc}}_{\mathrm{complete}} &= \forall x.\,\langle\!\langle \forall y.\,\forall x'.\,\forall y'.\,(\varphi_H(x, y) \wedge \varphi_V(x, x') \wedge \varphi_V(y, y')) \to \varphi_H(x', y') \rangle\!\rangle^3_x,\\
\varphi^{3\text{-}\mathrm{loc}}_{\mathrm{progress}} &= \forall x.\,\langle\!\langle \exists y.\,\varphi_H(x, y) \wedge \exists y.\,\varphi_V(x, y) \rangle\!\rangle^3_x,\\
\varphi^{3\text{-}\mathrm{loc}}_{\mathrm{grid}} &= \varphi^{3\text{-}\mathrm{loc}}_{\mathrm{complete}} \wedge \varphi^{3\text{-}\mathrm{loc}}_{\mathrm{progress}} \wedge \forall x.\,\langle\!\langle (X_0(x) \oplus X_1(x)) \wedge (Y_0(x) \oplus Y_1(x)) \rangle\!\rangle^3_x.
\end{aligned}
$$

Each local modality $\langle\!\langle \psi \rangle\!\rangle^3_x$ evaluates $\psi$ in the $3$-view of the node assigned to $x$, computed with the comparison symbols $\{{}_1{\sim}_1, {}_2{\sim}_2\}$.

## Remarks

The source defines "the formula $\varphi^{3\text{-}loc}_{grid} \in 3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma_{grid}, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ to check that a data structure corresponds to a grid ($\oplus$ stands for exclusive or)" (p. 1:25) by the three displayed formulas, printing the first as "$\varphi^{3\text{-}loc}_{complete} = \forall x.\langle\!\langle \forall y.\forall x'.\forall y'.\varphi_H(x, y) \wedge \varphi_V(x, x') \wedge \varphi_V(y, y') \to \varphi_H(x', y') \rangle\!\rangle^3_x$" (p. 1:25); the page brackets the premise of the implication.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The horizontal and vertical grid formulas over two data values](horizontal-and-vertical-grid-formulas.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.2, the definition of $\varphi^{3\text{-}loc}_{grid}$ (p. 1:25).
