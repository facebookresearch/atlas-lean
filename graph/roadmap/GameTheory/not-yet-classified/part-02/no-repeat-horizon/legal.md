# A legal continuation without repeated states

A state records a board position and
whose turn it is. A proposed move must satisfy the game's move rule and reach a state not
in the visited set. The turn changes even when the board position stays the same. The list
records the successive board positions after the current one.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §1.2, Lemma 1.2.3, p. 21, for the state repetition rule; dependence of allowable moves on the visited set is permitted here.
