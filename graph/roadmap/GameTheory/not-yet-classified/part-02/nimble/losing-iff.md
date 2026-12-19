# Losing boards in Nimble

Let $n$ be any natural number and $S$ any finite multiset of its slot indices. The first
player loses under optimal normal play exactly when the xor of the indices occurring with
odd multiplicity is zero. Two coins in the same slot cancel in this test, not in the rules:
either may still be moved if that slot is not zero.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.3, p. 32, asks for this classification; the odd-occupancy criterion is proved here.
