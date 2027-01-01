# Existential local first-order logic of radius 2 with three data values is undecidable

The satisfiability problem $\mathrm{DataSat}(\exists\text{-}2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 3, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\})$ of the existential fragment of [local first-order logic with data](local-first-order-logic-with-data.md) is undecidable: no algorithm decides, given a finite set $\Sigma$ of unary predicates and a sentence $\varphi$ of $\exists\text{-}2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}[3, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\}]$, whether some $3$-data structure over $\Sigma$, whose universe is finite and nonempty by definition, satisfies $\varphi$. The radius $2$, the number $3$ of data values and the comparison symbols ${}_1{\sim}_1$, ${}_2{\sim}_2$ and ${}_3{\sim}_3$ are fixed; the input is $\Sigma$ and $\varphi$.

The page assumes that unary predicates and variables are drawn from fixed countably infinite sets, that finite sets $\Sigma$ and sentences are coded by natural numbers through a Gödel numbering that is computable in both directions, and that an input $(\Sigma, \varphi)$ is coded by the pair of the codes under a computable pairing of natural numbers; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. With two data values and all four comparison symbols $\Gamma_2 = \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2, {}_2{\sim}_1\}$, the satisfiability problem $\mathrm{DataSat}(\exists\text{-}2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 2, \Gamma_2)$ of the existential fragment of radius $2$ is N2EXP-complete (Theorem 4.7, p. 1:36).

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A two-data formula is satisfiable exactly when its radius-2 localization over three data values is](two-data-satisfiability-and-radius-2-views-with-three-data.md)
- [Satisfiability of first-order logic with two data values is undecidable](satisfiability-of-fo-with-two-data-values-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Theorem 4.7 (p. 1:36), and Section 4.3.2 with Theorem 4.15 (pp. 1:39–1:40).
- B. Bollig, A. Sangnier and O. Stietel, "On the existential fragments of local first-order logics with data", in *Proceedings of GandALF 2022*, Electronic Proceedings in Theoretical Computer Science 370, 2022, pp. 1–16, doi:10.4204/EPTCS.370.1 (an earlier conference version, Theorem 7 of arXiv:2209.10309v1, whose logic is defined without the comparison set $\Gamma$: its data graph joins the data values of one node and equal data values, so it does not state the $\Gamma$ forms above).
