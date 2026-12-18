# Move one coin to a lower slot

On a row of natural length $n$ with slots $0\le i\lt n$, the initial board $S$ is a finite
multiset of occupied indices: each coin contributes one occurrence. From a board $T$ one may
replace one occurrence of $i$ by $j$ for any $j\lt i$, even if $j$ is already occupied. The
player without a move loses. When $n=0$ only the empty multiset exists.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.3, p. 32, describes the rules and asks for the losing boards; the multiset game and empty-row extension are defined here.
