# Strong connectivity makes both optimal vertex laws unique

Let $w$ be a nonnegative real weight matrix on $n+1$ vertices. Assume every vertex reaches
every other along directed edges of strictly positive weight; paths of length zero are allowed.
The players independently randomize over vertices, with row payoff $A$ obtained by subtracting
outgoing totals from the diagonal of $w$. There is a unique optimal maximizing row law and a
unique optimal minimizing column law. Every coordinate of the optimal row is positive and all
coordinates of the optimal column are $1/(n+1)$.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 2.17, p. 53, asks for the value and one equalizer. Its Appendix D solution, p. 350, uses the uniform column. Uniqueness on both sides and full row support under strong connectivity are derived here.
