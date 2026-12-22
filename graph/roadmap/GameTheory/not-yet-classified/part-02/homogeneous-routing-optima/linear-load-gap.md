# Excess cost bounds squared load differences for linear delays

Suppose each edge of a finite nonatomic network has delay $a_e x$ at nonnegative load $x$,
where $a_e\ge0$. For any feasible Wardrop flow $f$ and any other flow $g$ feasible for the
same commodity demands, the increase in total cost from $f$ to $g$ is at least the sum of
$a_e(g_e-f_e) ^ 2$ over all edges, with $f_e,g_e$ their respective edge loads. Edges with
positive slope therefore have identical loads whenever the two flows have the same cost.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 8.3, p. 166, asks for efficiency of a unit-demand equilibrium in a network with linear, zero-intercept delays. The multicommodity lower bound on excess cost and the conclusion about positive-slope edge loads are proved here.
