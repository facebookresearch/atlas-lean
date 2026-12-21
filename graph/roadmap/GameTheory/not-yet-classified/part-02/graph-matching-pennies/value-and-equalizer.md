# Zero value and an equalizing row in graph matching pennies

On $n+1$ vertices ($n\ge0$), take any directed array of nonnegative real weights $w$, with
zero permitted for missing arcs and any loop weights. Both players mix independently over the
vertices. The row payoff matrix is $A=w-\operatorname{diag}(\sum_j w_{ij})$; the row maximizes
and the column minimizes the expected payoff. The value is zero, there is a maximizing
probability row $x$ with $x^T A=0$, and a minimizing distribution gives each vertex mass
$1/(n+1)$. No connectivity or positive-degree hypothesis is required.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, asks for the value and a left null probability vector. The supplied solution in Appendix D, p. 350, uses uniform column play, a reply at a minimum coordinate, minimax and the zero row sums. Here these conclusions use the library's optimality predicates.
