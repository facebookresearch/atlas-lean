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

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links three steps: under the
hypothesis, every move of Eve that does not follow the run of $M$ from $q_0$ with zero registers
leaves a negative label or counter coordinate in the image of the row vector with $1$ at $q_0$,
$\mathrm{One}$ and $\mathrm{E}$; after such a move, Adam's sequence $F_c$, then $A$ until
$\mathrm{Neg}=-1$, then $P$ and $\mathrm{Init}$ makes the product of the play the zero matrix; and
payoffs are never negative.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", arXiv:1506.04885v3 ([arXiv](https://arxiv.org/abs/1506.04885v3)), appendix, Lemma A.2, p. 17. Asarin, Cervelle, Degorre, Dima, Horn and Kozyakin supply the encoding (appendix, p. 16) and the strategy of Lemma A.2's proof sketch (pp. 17–18); the lemma with the added hypothesis, and its proof, are derived here. The arXiv listing states the paper was accepted to STACS 2016 (arXiv:1506.04885v3, listing read 2026-12-28); the appendix is not in the published version, *STACS 2016*, Leibniz International Proceedings in Informatics 47, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
