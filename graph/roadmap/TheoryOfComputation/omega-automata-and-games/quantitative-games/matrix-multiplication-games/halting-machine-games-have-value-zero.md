# Halting two-counter machines without self-loops give matrix games of value 0

Let $M$ be a [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with at least one instruction, together with
an initial label $q_0$, such that no instruction of $M$ continues at the label at which it starts. Suppose that $M$,
started at $q_0$ with both registers $0$, reaches a label without an instruction after finitely
many steps. Then the [matrix multiplication game of $(M,q_0)$](two-counter-machine-matrix-game.md)
is [determined with value](../determined-with-value.md) $0$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The matrix multiplication game of a two-counter machine](two-counter-machine-matrix-game.md)
- [Determinacy with a value](../determined-with-value.md)

## Proof depends on

- [Adam Strategy](../adam-strategy.md) and [Play](../play.md): Adam chooses each matrix from the earlier complete rounds, and each round is Adam's matrix followed by Eve's.
- [Play Prefix succ](../play-prefix-succ.md): the history before round $n+1$ is the history before round $n$ followed by round $n$.
- [Eve Strategy](../eve-strategy.md): the constant strategy playing one legal matrix.
- Rows of a product and the action of a product on row vectors (Mathlib, `Matrix.mul_apply`, `Matrix.vecMul_vecMul`).
- [Product](../product.md): the product after $n$ rounds is $A_1E_1A_2E_2\cdots A_nE_n$.
- [Root Value](../root-value.md) and [Payoff](../payoff.md): the payoff is the limsup of the roots of the entrywise one-norms of the products.
- [Adam Ensures](../adam-ensures.md) and [Eve Ensures](../eve-ensures.md): the two bounds in the value.
- Zero to a nonzero real power is zero (Mathlib, `Real.zero_rpow`), the extended real of $0$ is $0$ (Mathlib, `ENNReal.ofReal_zero`), and the limsup of an eventually zero sequence is zero (Mathlib, `Filter.limsup_congr`, `Filter.limsup_const`).

## Expansion

- Formalize that a halting two-counter machine without self-loops gives a matrix game of value $0$.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", arXiv:1506.04885v3 ([arXiv](https://arxiv.org/abs/1506.04885v3)), appendix, Lemma A.2, p. 17. Asarin, Cervelle, Degorre, Dima, Horn and Kozyakin supply the encoding (appendix, p. 16) and the strategy of Lemma A.2's proof sketch (pp. 17–18); the lemma with the added hypothesis, and its proof, are derived here. The arXiv listing states the paper was accepted to STACS 2016 (arXiv:1506.04885v3, listing read 2026-12-28); the appendix is not in the published version, *STACS 2016*, Leibniz International Proceedings in Informatics 47, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
