# One table for all qualifying thresholds under a finite budget

Assign each $1\le K\le N$, $1\le t\le M$ a nonnegative budget, with total strictly below one.
There is one table $G$ such that for every such size pair, every $t$-element target and every
integer hit threshold $h$ whose charge fits the budget, fewer than $K$ rows qualify. The
budget is paid once per size pair, not once per threshold: protect its least feasible $h$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Theorem 8.2, p. 287; The source uses 1/(4K²t²); here any nonnegative allocation totaling less than one suffices, charging only the least qualifying cutoff per pair.
