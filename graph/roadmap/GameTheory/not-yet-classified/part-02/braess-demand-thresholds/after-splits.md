# Unique equilibrium and optimum after adding the Braess shortcut

At nonnegative real demand $r$, add a free directed link joining the two load-dependent edges
into a third route. For $h=1,2$, put $z_h=\min(r,\max(0,h-r))$. Among feasible nonatomic
allocations the unique Wardrop flow puts $z_2$ on the shortcut route; the unique flow of least
total travel time puts $z_1$ there. In either case the remaining flow divides equally between
the original two routes. Both stated allocations meet demand, including at $r=0$.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1, Example 8.1.1 and Figure 8.2, p. 149 (unit-demand equilibrium and optimal routing). The clipped formulas, feasibility and uniqueness of both solutions for all nonnegative demands are proved here.
