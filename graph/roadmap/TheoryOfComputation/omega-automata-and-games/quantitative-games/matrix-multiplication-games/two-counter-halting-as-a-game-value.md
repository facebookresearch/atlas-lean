# Two-counter halting as an integer matrix game value

There is an algorithm that takes a deterministic two-counter machine $M$ and constructs finite nonempty sets $\mathcal A,\mathcal E$ of integer matrices for a determined matrix multiplication game. Its value is $0$ if $M$ halts from its initial instruction with both counters zero, and $1$ if that run is infinite.

The machine has a finite set of instruction labels. An instruction increments one counter and jumps, tests one counter and chooses between a zero branch and a decrement-and-jump branch, or stops. In the game Adam chooses from $\mathcal A$ first in each round and Eve then chooses from $\mathcal E$. Determinacy with value $v$ means that Adam can keep the payoff at most $v$ against every Eve strategy and Eve can keep it at least $v$ against every Adam strategy.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Matrix multiplication games](matrix-multiplication-games.md)
- [Determination with a value](../determined-with-value.md)

## Proof depends on

- [Strategy bounds in the integer-matrix simulation](integer-simulation-strategy-bounds.md)

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, [“Entropy Games and Matrix Multiplication Games,” *STACS 2016*](https://doi.org/10.4230/LIPIcs.STACS.2016.11), §3.3, p. 11:6, Lemma 3; [full version, arXiv:1506.04885v3](https://arxiv.org/abs/1506.04885v3), appendix, “Proof of Lemmas 3 and 4,” pp. 16–18, for the machine instructions and the two determinacy cases.
