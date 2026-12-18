# Local first-order logic of radius 3 with two data values is undecidable

The satisfiability problem $\mathrm{DataSat}(3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2\})$ of [local first-order logic with data](../local-first-order-logic-with-data.md) is undecidable: no algorithm decides, given a finite set $\Sigma$ of unary predicates and a sentence $\varphi$ of $3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$, whether some $2$-data structure over $\Sigma$, whose universe is finite and nonempty by definition, satisfies $\varphi$. The radius $3$, the number $2$ of data values and the comparison symbols ${}_1{\sim}_1$ and ${}_2{\sim}_2$ are fixed; the input is $\Sigma$ and $\varphi$.

The page assumes that unary predicates and variables are drawn from fixed countably infinite sets, that finite sets $\Sigma$ and sentences are coded by natural numbers through a Gödel numbering that is computable in both directions, and that an input $(\Sigma, \varphi)$ is coded by the pair of the codes under a computable pairing of natural numbers; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source derives Theorem 3.26 as a corollary of Proposition 3.25 (p. 1:27). The problem it reduces from is Tiles, the periodic tiling problem, which asks whether a given domino system admits a periodic tiling; the source calls it well known to be undecidable, with a reference to the book of Börger, Grädel and Gurevich [BGG97b] (p. 1:23). The source fixes no coding of inputs; the page adds the coding.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A domino system tiles some square torus exactly when its radius-3 sentence with the grid sentence is satisfiable](domino-tiling-of-a-torus-iff-radius-3-sentence-satisfiable.md)
- [The square-torus domino problem is undecidable](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1, the problem Tiles (p. 1:23), and Section 3.2.2, Theorem 3.26 (p. 1:27).
