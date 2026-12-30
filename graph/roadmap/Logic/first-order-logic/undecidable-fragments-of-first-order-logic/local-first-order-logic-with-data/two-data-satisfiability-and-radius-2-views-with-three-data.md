# A two-data formula is satisfiable exactly when its radius-2 localization over three data values is

Let $\Sigma$ be a finite set of unary predicates and let $\varphi$ be a formula of $\mathrm{dFO}[2, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ (first-order logic over [data structures](local-first-order-logic-with-data.md)) whose free variables are among $\{x\}$. Every such formula is also a formula of $\mathrm{dFO}[3, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\}]$ that never mentions the third data value; over $3$-data structures, $2$-views are taken in the data graph of the comparison symbols $\{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\}$. Then the following are equivalent:

1. some $2$-data structure $\mathfrak A$ over $\Sigma$ satisfies $\varphi$, that is, $\mathfrak A \models_I \varphi$ for some interpretation $I$ of the variables;
2. some $3$-data structure $\mathfrak B$ over $\Sigma$ satisfies the sentence $\exists x.\langle\!\langle\varphi\rangle\!\rangle^2_x$ of the existential local fragment $\exists\text{-}2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[3, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\}]$: for some node $b$ of $\mathfrak B$, the $2$-view $\mathfrak B|^2_b$ satisfies $\varphi$ when $x$ is interpreted as $b$.

The universes of data structures are finite and nonempty by definition.

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 2.3, data graphs and views (pp. 1:5–1:6), and Section 4.3.2, Lemma 4.14 and its proof (p. 1:40).
