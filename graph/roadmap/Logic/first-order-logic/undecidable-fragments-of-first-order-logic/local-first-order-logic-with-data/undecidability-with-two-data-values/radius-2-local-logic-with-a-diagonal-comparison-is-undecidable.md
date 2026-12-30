# Local first-order logic of radius 2 with two data values and one diagonal comparison is undecidable

The satisfiability problem $\mathrm{DataSat}(2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\})$ of [local first-order logic with data](../local-first-order-logic-with-data.md) is undecidable: no algorithm decides, given a finite set $\Sigma$ of unary predicates and a sentence $\varphi$ of $2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[2, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\}]$, whether some $2$-data structure over $\Sigma$, whose universe is finite and nonempty by definition, satisfies $\varphi$. This holds already for the sentences of the form $\forall x.\, \langle\!\langle \psi(x) \rangle\!\rangle^2_x$, with a single quantifier outside a single local modality.

Finite sets $\Sigma$ and sentences are coded by natural numbers through a Gödel numbering that is computable in both directions; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The radius-2 sentence of a domino system](radius-2-domino-sentence.md)
- [A domino system tiles some square torus exactly when its radius-2 sentence is satisfiable](domino-tiling-of-a-torus-iff-radius-2-sentence-satisfiable.md)
- [The square-torus domino problem is undecidable](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion first compares the statement with Theorem 3.30 of the paper of Bollig, Sangnier and Stietel, which is proved there with another sentence, and checks the step in the proof of Lemma 3.28(2) that concerns a data value outside the $2$-view.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, *On the Satisfiability of Local First-Order Logics with Data*, Logical Methods in Computer Science 20(3) (2024), paper 1, 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>, Section 3.2.3, Theorem 3.30 (not read; unverified), for the undecidability of the problem.

The reduction used here, and the statement for sentences with one quantifier outside one local modality, are derived here.
