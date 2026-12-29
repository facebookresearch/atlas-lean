# Two-counter machines that run forever give matrix games of value 1

Let $M$ be a [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with at least one instruction, together with
an initial label $q_0$. Suppose that $M$,
started at $q_0$ with both registers $0$, never reaches a label without an instruction. Then the
[matrix multiplication game of $(M,q_0)$](two-counter-machine-matrix-game.md) is
[determined with value](../determined-with-value.md) $1$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The matrix multiplication game of a two-counter machine](two-counter-machine-matrix-game.md)
- [Determinacy with a value](../determined-with-value.md)

## Proof depends on

None among the pages.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", arXiv:1506.04885v3 ([arXiv](https://arxiv.org/abs/1506.04885v3)), appendix, Lemma A.1 and its proof sketch, p. 17. The arXiv listing states the paper was accepted to STACS 2016 (arXiv:1506.04885v3, listing read 2026-12-28); the appendix is not in the published version, *STACS 2016*, Leibniz International Proceedings in Informatics 47, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
