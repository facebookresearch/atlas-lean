# Existential local first-order logic of radius 3 with two data values is undecidable

Satisfiability of existential local first-order sentences of radius $3$ over finite structures whose nodes carry two data values is undecidable, although radius $2$ with two data values is decidable.

**Theorem (Bollig, Sangnier and Stietel).** The problem $\mathrm{DataSat}(\exists\text{-}3\text{-}\mathrm{Loc}\text{-}\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2\})$ is undecidable: no algorithm decides, given a finite set $\Sigma$ of unary predicates and a sentence of the [existential local fragment of radius 3](local-first-order-logic-with-data.md) over $2$-data structures with the comparison symbols $\{{}_1{\sim}_1, {}_2{\sim}_2\}$, whether some finite $2$-data structure over $\Sigma$ satisfies it (Theorem 4.13 of the source).

The radius is fixed at $3$ and the number of data values at $2$; the input is the set $\Sigma$ and the sentence. For comparison, the source shows that the existential local fragment of radius $2$ with two data values and all comparison symbols is N2EXP-complete (Theorem 4.7) and that of radius $1$ is NEXP-complete for every number $Da \ge 1$ of data values (Theorem 4.10).

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Radius-3 views of the pair extension](radius-3-views-of-the-pair-extension.md)
- [Satisfaction under the guarded translation](satisfaction-under-the-guarded-translation.md)

## Expansion

- Prove that the satisfiability problem $\mathrm{DataSat}(\mathrm{dFO},2,\{{}_1{\sim}_1,{}_2{\sim}_2\})$ for first-order logic over $2$-data structures is undecidable, even when $\Sigma=\emptyset$ (used without proof in Bollig–Sangnier–Stietel, Theorem 2.2, citing Janiczak, Theorem 1).
- Prove that a sentence $\varphi$ of $\mathrm{dFO}[2,\Sigma]$ is satisfiable if and only if $\exists x.\langle\!\langle\neg\mathsf{ge}(x)\wedge T(\varphi)\rangle\!\rangle^3_x$ is satisfiable, for the [guarded translation](satisfaction-under-the-guarded-translation.md) $T$ (not covered in Bollig–Sangnier–Stietel, Section 4.3.1).

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; numbers from arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>: Theorem 2.2, Theorems 4.7 and 4.10, and Section 4.3.1 with Lemmas 4.11 and 4.12 and Theorem 4.13.
- B. Bollig, A. Sangnier and O. Stietel, "On the existential fragments of local first-order logics with data", in *Proceedings of GandALF 2022*, Electronic Proceedings in Theoretical Computer Science 370, 2022, pp. 1–16, doi:10.4204/EPTCS.370.1 (an earlier conference version, Theorem 6 of arXiv:2209.10309v1, whose logic is defined without the comparison set $\Gamma$: its data graph joins the data values of one node and equal data values, so it does not state the $\Gamma$ forms above).
