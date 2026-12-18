# Sign of a permutation

Let $X$ be a finite set with decidable equality. The sign is a homomorphism from the permutation group of $X$ to the units $\{1,-1\}$ of the integers. On numbering $X$, its value on a permutation is $(-1)^k$, where $k$ counts the pairs whose order the permutation reverses.

## Idea

Every swap reverses the sign. Two swap factorizations of the same permutation therefore need not have the same length, but [their lengths have the same parity](sign-of-a-product-of-transpositions.md).

Source: Mathlib, [`Equiv.Perm.sign`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L357 "Equiv.Perm.sign").

## Statements

- [Sign of a permutation of a finite set](sign-of-a-permutation.md)
- [A transposition has sign $-1$](sign-of-a-transposition.md) — evaluates the homomorphism on the swaps that generate the symmetric group.
- [The sign of a product of $k$ transpositions is $(-1)^k$](sign-of-a-product-of-transpositions.md) — uses multiplicativity to compute the sign from a swap factorization.
- [Sign of a cycle](sign-of-a-cycle.md) — evaluates the same homomorphism on a single cycle.
- [The sign homomorphism of a finite set with at least two elements is surjective](sign-is-surjective.md) — determines the image when at least two letters are available.
