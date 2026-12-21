# Lexicographic comparison of tuples by head and tail

Let $n$ be a natural number. At each of the $n+1$ positions choose a type and a binary relation on its elements. Two tuples formed by prepending heads to tails compare lexicographically exactly when their heads are related, or their heads are equal and their tails compare lexicographically, using index order and the corresponding fibre relations.

## Sources

- Mathlib, [`Fin.pi_lex_lt_cons_cons`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Fin/Tuple.lean#L26 "Fin.pi_lex_lt_cons_cons").
