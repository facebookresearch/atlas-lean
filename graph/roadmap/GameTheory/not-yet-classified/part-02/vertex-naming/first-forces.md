# First-player forcing play

With finite unused vertex sets $A,B$, decidable equality on their labels and adjacency $E$,
the first player can force a finite win if some allowed $x\in A$ leaves a winning first
turn after every fresh adjacent reply $y\in B$. Both named vertices are then unavailable,
and the next left name must be adjacent to $y$. With no right reply the chosen $x$ wins
immediately. For the initial move every left vertex is allowed.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Exercise 3.5, p. 71, specifies the alternating path rules. The finite strategy tree with a restriction on the next name is defined here.
