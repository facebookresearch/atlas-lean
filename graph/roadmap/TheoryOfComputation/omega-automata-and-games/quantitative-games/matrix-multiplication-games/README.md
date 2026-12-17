# Matrix multiplication games

In a matrix multiplication game (MMG), the [arena](../arena.md) gives Adam a nonempty set $\mathcal{A}$ of $M \times N$ real matrices and Eve a nonempty set $\mathcal{E}$ of $N \times M$ real matrices. In each [round](../round.md) $i$, [Adam's strategy](../adam-strategy.md) $\sigma$ chooses $A_i \in \mathcal{A}$ given the [history](../history.md) of completed rounds. [Eve's strategy](../eve-strategy.md) $\tau$ also sees $A_i$ before choosing $E_i \in \mathcal{E}$.

The pair $(\sigma, \tau)$ determines a unique infinite [play](../play.md): each [prefix](../play-prefix.md), starting with the empty one, [extends](../play-prefix-succ.md) by the [next round](../step-3.md). Adam pays Eve the [payoff](../payoff.md)

$$
P(\sigma, \tau) = \limsup_{k \to \infty} \Big\lVert \prod_{i=1}^{k} A_i E_i \Big\rVert^{1/k},
$$

where $\lVert\cdot\rVert$ is the entrywise $1$-norm. The [product](../product.md) is in play order, and the [root](../root-value.md) has order $k$, the number of rounds. The payoff lies in $[0,\infty]$.

A player *ensures* a bound if some strategy of theirs guarantees it against every strategy of the opponent. The game is [determined with value $V$](../determined-with-value.md) if [Adam can ensure $P \le V$](../adam-ensures.md) and [Eve can ensure $P \ge V$](../eve-ensures.md). See also the [comparison of bounds](../le-of-ensures.md) and [uniqueness of the value](../determined-with-value-unique.md).

## Undecidability

- [The matrix multiplication game of a two-counter machine](two-counter-machine-matrix-game.md)
- [Two-counter machines that run forever give matrix games of value 1](non-halting-machine-games-have-value-one.md)
- [Halting two-counter machines without self-loops give matrix games of value 0](halting-machine-games-have-value-zero.md)
- [Halting of two-counter machines reduces to values of integer matrix games](two-counter-machines-reduce-to-matrix-game-values.md)
- [The value of matrix multiplication games is not computable](matrix-game-values-are-not-computable.md)
- [Whether the payoff Eve can ensure is below 2 in non-negative matrix multiplication games is undecidable](eve-ensuring-payoff-2-in-matrix-games-is.md)
- [Paired exponential encoding of a counter](paired-counter-encoding.md)
- [Reset matrices for the non-negative counter simulation](nonnegative-simulation-resets.md)
- [An invalid counter branch reduces the next reset scale](false-counter-branch-loses-growth.md)
- [A state reset annihilates a product with zero state columns](state-reset-zero-state-columns.md)

## Remarks

The source's claims beyond the statement above.

The payoff uses the $1$-norm (any other norm gives the same growth rate).

When Adam's set is $\{I\}$ and Eve's set $\mathcal{E}$ is nonempty and compact, the value is the joint spectral radius $\hat\rho(\mathcal{E}) = \lim_{n \to \infty} \sup \{ \lVert E_1 \cdots E_n \rVert^{1/n} : E_i \in \mathcal{E} \}$. MMGs whose sets are compact sets of non-negative matrices with independent row uncertainty are determined, with optimal strategies that always play the same matrix (Theorem 13 of the source), and each entropy game of the same source takes its value and optimal positional strategies from the MMG of its arena (Section 3.4, Lemma 15 and Theorem 16).

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", *33rd Symposium on Theoretical Aspects of Computer Science (STACS 2016)*, Leibniz International Proceedings in Informatics 47, 2016, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11); numbering of arXiv:1506.04885v3: the definition of matrix multiplication games and their payoff in Section 3 (the two games), the notion of determinacy with a value in the proofs of Lemmas 3 and 4, and the joint spectral radius in Section 2.
