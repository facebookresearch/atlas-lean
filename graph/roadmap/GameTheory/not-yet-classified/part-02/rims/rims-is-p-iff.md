# Nim-sum test for Rims

In heap coordinates, a Rims position is losing for the player to
move exactly when the bitwise exclusive or of its pile sizes is zero, including the empty list.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, The proof of Theorem 1.1.14, p. 19, uses exactly the zero nim-sum criterion. The fold over a finite list, with inert zero entries and the empty-list boundary, is verified here.
