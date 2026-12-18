# A matching covering the left side supplies a winning reply on every turn

Let $M$ be a matching in a bipartite graph with finite remaining sets $A,B$ and decidable
label equality. If every left vertex of $A$ occurs in $M$, then for any legal left name
$x$ its partner $y$ is available on the right. After naming $y$ the second player can force
a win against any subsequent path of fresh adjacent names. More generally, second wins
from these sets for any restriction on the next left name, even when the sizes differ.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks for a second-player strategy on a balanced graph with a perfect matching. The finite reply strategy under left-side coverage alone and its arbitrary-continuation form are proved here.
