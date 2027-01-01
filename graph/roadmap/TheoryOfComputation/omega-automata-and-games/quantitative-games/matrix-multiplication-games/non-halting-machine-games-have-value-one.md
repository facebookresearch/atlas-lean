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

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links two steps: Adam can ensure
payoff at most $1$ by always playing the identity; and Eve can ensure payoff at least $1$ by
following the run of $M$ from $q_0$ with zero registers, starting it again whenever Adam plays
$\mathrm{Init}$.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", arXiv:1506.04885v3 ([arXiv](https://arxiv.org/abs/1506.04885v3)), appendix, Lemma A.1, p. 17. Asarin, Cervelle, Degorre, Dima, Horn and Kozyakin supply the encoding (appendix, p. 16), the lemma and the two strategies of its proof sketch (Lemma A.1, p. 17); the proof of the lemma is derived here. The arXiv listing states the paper was accepted to STACS 2016 (arXiv:1506.04885v3, listing read 2026-12-28); the appendix is not in the published version, *STACS 2016*, Leibniz International Proceedings in Informatics 47, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
