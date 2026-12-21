# Increasing enumeration of a natural-number predicate

For a predicate on the natural numbers and index $n$, the enumerator returns the element at position $n$ in increasing order among its solutions, starting at position zero. For a finite solution set with no such position it returns zero.

## Idea

The fallback value is also a possible solution, so it does not by itself distinguish a missing position from a genuine zero.

## Statements

- [Definition of increasing enumeration of a natural-number predicate (`Nat.nth`)](definition-of-increasing-enumeration-of-a-natura.md).
