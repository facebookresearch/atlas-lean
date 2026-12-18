# Optimal rows put mass only in closed communicating classes

In the zero-sum vertex game on $n+1$ vertices with nonnegative real weights $w$, the row
maximizes the payoff given by $w$ minus the diagonal of its outgoing totals. Let $x$ be any
optimal probability row, and let $i$ have positive mass in $x$. For every vertex $j$
reachable from $i$ along positive-weight directed arcs, $x_j$ is positive and $j$ has a
positive-arc path back to $i$. Reachability includes the length-zero path. In particular
no positive arc leaves the communicating class of $i$.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, asks for a left null probability row, constructed via minimax in Appendix D, p. 350. The support and return-path assertion for every optimal row is proved here.
