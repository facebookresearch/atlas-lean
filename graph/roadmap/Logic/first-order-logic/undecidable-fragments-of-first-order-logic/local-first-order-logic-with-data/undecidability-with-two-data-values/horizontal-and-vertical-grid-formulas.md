# The horizontal and vertical grid formulas over two data values

Let $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$ be four unary predicates. The *grid formulas* are the quantifier-free formulas $\varphi_H(x, y)$ and $\varphi_V(x, y)$ of [$\mathrm{dFO}[2, \Sigma_{\mathrm{grid}}, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$](../local-first-order-logic-with-data.md), with the two free variables $x$ and $y$,

$$
\varphi_H = \varphi_H^{00} \vee \varphi_H^{10} \vee \varphi_H^{01} \vee \varphi_H^{11}, \qquad \varphi_V = \varphi_V^{00} \vee \varphi_V^{10} \vee \varphi_V^{01} \vee \varphi_V^{11},
$$

where

$$
\begin{aligned}
\varphi_H^{00} &= X_0(x) \wedge X_1(y) \wedge Y_0(x) \wedge Y_0(y) \wedge x \mathrel{{}_1{\sim}_1} y, &
\varphi_V^{00} &= X_0(x) \wedge X_0(y) \wedge Y_0(x) \wedge Y_1(y) \wedge x \mathrel{{}_1{\sim}_1} y,\\
\varphi_H^{10} &= X_1(x) \wedge X_0(y) \wedge Y_0(x) \wedge Y_0(y) \wedge x \mathrel{{}_2{\sim}_2} y, &
\varphi_V^{10} &= X_1(x) \wedge X_1(y) \wedge Y_0(x) \wedge Y_1(y) \wedge x \mathrel{{}_1{\sim}_1} y,\\
\varphi_H^{01} &= X_0(x) \wedge X_1(y) \wedge Y_1(x) \wedge Y_1(y) \wedge x \mathrel{{}_1{\sim}_1} y, &
\varphi_V^{01} &= X_0(x) \wedge X_0(y) \wedge Y_1(x) \wedge Y_0(y) \wedge x \mathrel{{}_2{\sim}_2} y,\\
\varphi_H^{11} &= X_1(x) \wedge X_0(y) \wedge Y_1(x) \wedge Y_1(y) \wedge x \mathrel{{}_2{\sim}_2} y, &
\varphi_V^{11} &= X_1(x) \wedge X_1(y) \wedge Y_1(x) \wedge Y_0(y) \wedge x \mathrel{{}_2{\sim}_2} y.
\end{aligned}
$$

For a $2$-data structure $\mathfrak A$ with universe $A$ over a finite set $\Sigma \supseteq \Sigma_{\mathrm{grid}}$ and a formula $\varphi(x, y)$ with free variables among $x$ and $y$, write $[\![\varphi]\!]^{\mathfrak A} = \{(a, b) \in A \times A : \mathfrak A \models \varphi(a, b)\}$. Thus $(A, [\![\varphi_H]\!]^{\mathfrak A}, [\![\varphi_V]\!]^{\mathfrak A})$ is a [bi-binary structure](torus-grid.md).

## Remarks

The source introduces these formulas as "quantifier free formulas $\varphi_H(x, y)$ and $\varphi_V(x, y)$ from the logic $\mathrm{dFO}[2, \Sigma_{\mathrm{grid}}, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ with two free variables" (p. 1:23) and defines "the binary relation $[\![\varphi]\!]_{\mathfrak A} = \{(a, b) \in A \times A \mid \mathfrak A \models_{I[x/a][y/b]} \varphi(x, y)$ for some interpretation function $I\}$" (p. 1:23). The page defines $[\![\varphi]\!]^{\mathfrak A}$ for every finite $\Sigma \supseteq \Sigma_{\mathrm{grid}}$, since the proof of Proposition 3.25 applies it over $\Sigma_{\mathrm{grid}} \uplus D$ (p. 1:27).

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The torus grid](torus-grid.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1, the definitions of $[\![\varphi]\!]_{\mathfrak A}$, $\varphi_H$ and $\varphi_V$ (pp. 1:23–1:24).
