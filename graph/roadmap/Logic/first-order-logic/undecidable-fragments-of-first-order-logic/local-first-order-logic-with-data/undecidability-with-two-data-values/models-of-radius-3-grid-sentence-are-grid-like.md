# Models of the radius-3 grid sentence are grid-like

Let $\mathfrak A = (A, (P_\sigma)_{\sigma \in \Sigma_{\mathrm{grid}}}, f_1, f_2)$ be a [$2$-data structure](../local-first-order-logic-with-data.md) over $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$. If $\mathfrak A$ satisfies the [radius-$3$ grid sentence](radius-3-grid-sentence.md), with $3$-views computed with the comparison symbols $\{{}_1{\sim}_1, {}_2{\sim}_2\}$, then the bi-binary structure $(A, [\![\varphi_H]\!]^{\mathfrak A}, [\![\varphi_V]\!]^{\mathfrak A})$ given by the [grid formulas](horizontal-and-vertical-grid-formulas.md) is [grid-like](grid-like-bi-binary-structures.md): some [torus grid](torus-grid.md) $\mathcal G_m$ with $m \ge 1$ is homomorphically embeddable into it.

## Remarks

The source states: "Moreover, for all $\mathfrak A = (A, (P_\sigma), f_1, f_2)$ in $\mathrm{Data}[2, \Sigma_{grid}]$, if $\mathfrak A \models \varphi^{3\text{-}loc}_{grid}$, then $(A, [\![\varphi_H]\!]_{\mathfrak A}, [\![\varphi_V]\!]_{\mathfrak A})$ is grid-like." (Lemma 3.24, p. 1:25), and its proof begins: "By Lemma 3.21, we just have to prove that $(A, [\![\varphi_H]\!]_{\mathfrak A}, [\![\varphi_V]\!]_{\mathfrak A})$ satisfies $\varphi_{complete}$ and $\varphi_{progress}$." (p. 1:26).

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The torus grid](torus-grid.md)
- [Grid-like bi-binary structures](grid-like-bi-binary-structures.md)
- [The horizontal and vertical grid formulas over two data values](horizontal-and-vertical-grid-formulas.md)
- [The radius-3 grid sentence](radius-3-grid-sentence.md)

## Proof depends on

- [A bi-binary structure with successors and complete horizontal adjacency is grid-like](completeness-and-progress-imply-grid-like.md)

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.2, Lemma 3.24, second claim, and its proof (pp. 1:25–1:27).
