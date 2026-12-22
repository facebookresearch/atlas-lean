# Nonempty words as head and tail

For any set $A$, an element of its free semigroup is a nonempty finite word in $A$. Its data are a first letter in $A$ and a finite sequence of remaining letters; that sequence may be empty. Multiplication concatenates the two words in order.

Sources:

- [Mathlib, `FreeSemigroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Free.lean#L459 "FreeSemigroup").
- [Mathlib, `FreeSemigroup.mk_mul_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Free.lean#L482 "FreeSemigroup.mk_mul_mk").
