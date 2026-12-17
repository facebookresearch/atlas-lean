# The disjunctive sum with three subtraction menus

Given natural heap sizes $a,b,c$, a move changes one heap only. Its removal must fit the heap
and must lie in $\{1,3,4\}$, $\{2,4,6\}$ or $\{1,\ldots,20\}$ according to the chosen heap,
in that order. An empty heap is allowed and a player without a move loses.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.4, p. 32, supplies these three rules and asks who wins from one hundred per heap. Their composition using game sums is encoded here.
