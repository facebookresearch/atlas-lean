# Optimal columns in graph matching pennies

Take a finite directed graph on $n+1$ vertices with nonnegative real arc weights $w$ (absent
arcs have weight zero), and let $A$ subtract the outgoing totals from the diagonal of $w$.
A minimizing probability column $y$ is optimal exactly when, at every vertex $i$, the weighted
sum $\sum_j w_{ij}(y_j-y_i)$ is nonpositive. With zero outgoing weight the condition is
vacuous. The row player maximizes the expected payoff in the zero-sum matrix game $A$.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, specifies the payoff. The solution in Appendix D, p. 350, tests a least-weight vertex against a column law. The criterion for all optimal columns is derived here.
