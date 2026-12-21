# Optimal rows are exactly the stationary laws

In the zero-sum vertex game on $n+1$ vertices with nonnegative real weights $w$ (zero for absent
arcs), let $A$ be $w$ minus the diagonal of its outgoing totals. A maximizing probability
row $x$ is optimal exactly when $x^T A=0$. Equivalently, it is fixed under right multiplication
by $\exp(tA)$ for every real $t$; for $t\ge0$ these matrices are the continuous-time Markov
transitions with off-diagonal rates $w_{ij}$. This is stationarity, not detailed balance.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, asks for an equalizing row; the supplied minimax argument is in Appendix D, p. 350. The all-row characterization and its transition-matrix formulation are derived here, using the library's stationarity theorem for the latter.
