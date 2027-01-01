# Halting of two-counter machines reduces to values of integer matrix games

For every [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) $M$ and every label $q_0$ one can compute
finite sets $\mathcal A,\mathcal E$ of square integer matrices of one common size such that the
[matrix multiplication game](../arena.md) on $(\mathcal A,\mathcal E)$ is
[determined with value](../determined-with-value.md) $0$ if $M$, started at $q_0$ with both
registers $0$, reaches a label without an instruction, and with value $1$ otherwise.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Matrix multiplication game arena](../arena.md)
- [Determinacy with a value](../determined-with-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md):
  computing the two sets means that a multi-stack Turing machine maps an encoding of each
  program and label to an encoding of the two sets.

## Proof depends on

- [The matrix multiplication game of a two-counter machine](two-counter-machine-matrix-game.md): the two sets of matrices.
- [Two-counter machines that run forever give matrix games of value 1](non-halting-machine-games-have-value-one.md)
- [Halting two-counter machines without self-loops give matrix games of value 0](halting-machine-games-have-value-zero.md)

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the two steps that have no
page: a computable transformation of each program with an instruction into one in which no
instruction continues at the label at which it starts and which, started at $q_0$ with both
registers $0$, reaches a label without an instruction exactly when the original does; and a game
determined with value $0$ for a program without instructions.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", *33rd Symposium on Theoretical Aspects of Computer Science (STACS 2016)*, Leibniz International Proceedings in Informatics 47, 2016, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11); numbering and pages of arXiv:1506.04885v3: Lemma 3, p. 5. The source's halting lemma (Lemma A.2) needs programs in which no instruction continues at its own label. Asarin, Cervelle, Degorre, Dima, Horn and Kozyakin supply Lemma 3 (p. 5); its proof is derived here.
