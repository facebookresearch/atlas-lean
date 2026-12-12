# Search reductions

A search reduction from `R` to `R'` is a pair of polynomial-time maps:
`A` sends instances of `R` to instances of `R'`, and `B` sends a pair `(x, y')` to a string or
to the distinguished answer `no` (`none`), such that for every `x`: (1) if `A x` has no
`R'`-solution then `x` has no `R`-solution; (2) for every `y'` with `(A x, y') ∈ R'`, if `x` has
an `R`-solution then `(x, B (x, y')) ∈ R`, and if `x` has none then `B (x, y') = no`. When `R'`
is total, condition (1) is vacuous and the `no` answers of `B` certify the unsolvable instances
of `R`.

## Sources

- Megiddo–Papadimitriou 1991, §2, p. 322; Roughgarden, Stanford CS364A, Lecture 20, 2013.
