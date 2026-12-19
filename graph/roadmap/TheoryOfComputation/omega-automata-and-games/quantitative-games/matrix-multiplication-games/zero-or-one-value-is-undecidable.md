# Distinguishing matrix game values zero and one is undecidable

There is no algorithm that decides which of $0$ and $1$ is the value of a determined matrix multiplication game promised to have one of those two values. The input consists of finite nonempty sets $\mathcal A$ of $m\times n$ integer matrices and $\mathcal E$ of $n\times m$ integer matrices. The algorithm need only halt and answer correctly on inputs satisfying the promise: Adam can ensure payoff at most $V$ and Eve can ensure payoff at least $V$ for some $V\in\{0,1\}$.

Here Adam and Eve alternately choose $A_i\in\mathcal A$ and $E_i\in\mathcal E$, in that order. The payoff is the limit superior of $\lVert A_1E_1\cdots A_kE_k\rVert^{1/k}$ as the number $k$ of rounds tends to infinity. Here the norm is the entrywise $1$-norm, the sum of the absolute values of all entries of the product matrix. Each player's guarantee is against every strategy of the other player.

In particular the value on determined games with finite integer move sets is not computable as a real-valued function of the matrices: no algorithm takes such a game and any requested rational error $\varepsilon>0$ and always returns a rational approximation within $\varepsilon$ of its value.

## Depends on

- [Matrix multiplication games](matrix-multiplication-games.md)
- [Determination with a value](../determined-with-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter halting as an integer matrix game value](two-counter-halting-as-a-game-value.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof sketch

The reduction produces a determined game with value $0$ for a halting run and $1$ for an infinite run. A procedure distinguishing those values would decide whether a two-counter machine halts from zero counters.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, [“Entropy Games and Matrix Multiplication Games,” *STACS 2016*](https://doi.org/10.4230/LIPIcs.STACS.2016.11), §2.1, p. 11:2 (norm convention), and §§3.2–3.3, pp. 11:5–11:6, Lemma 3, Theorem 5 and the sentence following it on approximation in computable analysis.
