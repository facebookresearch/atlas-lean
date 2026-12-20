# Matrix multiplication games

Games in which two players alternately choose matrices whose product determines the payoff, and the uncomputability of their values.

- [Matrix multiplication games](matrix-multiplication-games.md)
- [Strategy bounds in the integer-matrix simulation](integer-simulation-strategy-bounds.md)
- [Two-counter halting as an integer matrix game value](two-counter-halting-as-a-game-value.md)
- [Distinguishing matrix game values zero and one is undecidable](zero-or-one-value-is-undecidable.md)
- [Whether the payoff Eve can ensure is below 2 in non-negative matrix multiplication games is undecidable](eve-ensuring-payoff-2-in-matrix-games-is.md)

## Comparison with the joint spectral radius

When Adam can choose only the identity matrix and Eve's move set $\mathcal E$ is finite and nonempty, the game value is the joint spectral radius of $\mathcal E$. Already for finite sets of non-negative rational square matrices, Blondel and Tsitsiklis proved that it is undecidable whether this radius is **at most** $1$. Thus even in this one-player case there is no algorithm for deciding $V\le\alpha$ given a positive rational threshold $\alpha$ and a game of value $V$. This is an exact comparison: the joint spectral radius can still be approximated to any prescribed positive error. Asarin and coauthors reported in 2016 that the decidability of the **strict** comparison with $1$ was unknown.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, [“Entropy Games and Matrix Multiplication Games,” *STACS 2016*](https://doi.org/10.4230/LIPIcs.STACS.2016.11), §3.3, pp. 11:5–11:6, Theorem 2 and its proof; Lemma 3 and Theorem 5 for the two-player contrast.
- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable,” *Systems & Control Letters* 41 (2000), 135–140](https://doi.org/10.1016/S0167-6911(00)00049-9), Theorem 2.
