# Local first-order logic of radius 2 with two data values and one diagonal comparison is undecidable

Satisfiability of local first-order logic over data structures with two data values per node is undecidable at radius 2 once the one diagonal comparison ${}_1{\sim}_2$ is allowed besides ${}_1{\sim}_1$ and ${}_2{\sim}_2$.

**Theorem (Bollig, Sangnier and Stietel, Theorem 3.30).** For [local first-order logic with data](../local-first-order-logic-with-data.md), $\mathrm{DataSat}(2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\})$ is undecidable: there is no algorithm that decides, given a finite set $\Sigma$ and a sentence of the local logic of radius $2$ over finite $2$-data structures with the comparison symbols ${}_1{\sim}_1$, ${}_2{\sim}_2$ and ${}_1{\sim}_2$, whether some finite $2$-data structure over $\Sigma$ satisfies it.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A bi-binary structure with successors and complete horizontal adjacency is grid-like](completeness-and-progress-imply-grid-like.md)
- [The horizontal and vertical grid formulas over two data values](horizontal-and-vertical-grid-formulas.md)
- [The grid data structure on a torus of even side](grid-data-structure.md)
- [The grid formulas recover the torus grid from the grid data structure](grid-formulas-recover-the-torus-grid.md)
- [The square-torus domino problem is undecidable](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source reduces the periodic tiling problem, as for [radius 3](radius-3-local-logic-with-two-data-values-is-undecidable.md), with a radius-$2$ grid sentence $\varphi^{2\text{-}loc}_{grid}$ that uses the diagonal formula $\varphi_W(x, y)$, built from $x \mathrel{{}_1{\sim}_2} y$, to state completeness in two steps (Lemma 3.27, Lemma 3.28 and Proposition 3.29). The printed proof of Lemma 3.28(2), that every model of $\varphi^{2\text{-}loc}_{grid}$ is grid-like, does not hold: for a node $x$ labelled $X_1 Y_0$, the premise $\varphi_H(x, y) \wedge \varphi_V(y, y')$ of the first completeness conjunct needs the first data value of $y'$, which can lie at distance $3$ from $x$ in the data graph and then is replaced by a fresh value in the $2$-view of $x$. A finite model of $\varphi^{2\text{-}loc}_{grid}$ whose grid relations embed no torus grid refutes the lemma and the "if" direction of Proposition 3.29; the issue "Local first-order logic with two data values: readings, gaps and clauses left out" gives it. The conference version, B. Bollig, A. Sangnier and O. Stietel, "Local First-Order Logic with Two Data Values", FSTTCS 2021, LIPIcs 213, pp. 39:1–39:15, <https://doi.org/10.4230/LIPIcs.FSTTCS.2021.39>, states the theorem as Theorem 29 without a proof. Its full version on HAL (hal-03353214v1, Lemma 35, Proposition 36 and Theorem 37, pp. 27–28) and O. Stietel's doctoral thesis (Université Paris Cité, 2023, HAL tel-04874802v1, Lemma 4.3.7, Proposition 4.3.8 and Theorem 4.3.9, pp. 90–91) print the same grid sentence with only a sketch of the proof of the lemma. A good expansion links a settled proof of the theorem: a corrected radius-$2$ grid sentence with proofs that the grid data structure satisfies it and that its models are grid-like, or another reduction.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.3: Lemmas 3.27 and 3.28, Proposition 3.29 and Theorem 3.30 (pp. 1:27–1:29).
