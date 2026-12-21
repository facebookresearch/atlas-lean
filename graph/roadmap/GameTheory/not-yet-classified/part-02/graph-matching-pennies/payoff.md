# Payoff matrix for vertex matching pennies

Index a finite directed graph by a vertex type with decidable equality. Write $w_{ij}$ for
its nonnegative real arc weights, using zero for a missing edge. Players simultaneously select
vertices $i$ (row) and $j$ (column). The row player maximizes and receives $w_{ij}$ if they
differ and $w_{ii}-\sum_k w_{ik}$ otherwise; the column player pays that amount. A loop weight
therefore cancels from the game. The matrix formula itself accepts arbitrary real entries.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, defines this payoff on a nonnegatively weighted digraph. The matrix representation here fills absent edges with zero.
