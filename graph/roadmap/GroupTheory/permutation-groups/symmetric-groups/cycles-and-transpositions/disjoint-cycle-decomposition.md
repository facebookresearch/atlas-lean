# Every permutation of a finite set is a product of disjoint cycles in exactly one way

Let $X$ be a finite set and let $\sigma$ be a [permutation](../../../automorphisms/automorphism-groups/symmetric-group.md) of $X$. Call two [cycles](cycle.md) of $X$ *disjoint* if no element of $X$ is moved by both of them; disjoint cycles commute. There is a finite set $C(\sigma)$ of permutations of $X$, the cycle factors of $\sigma$, such that a finite set $C$ of permutations of $X$ equals $C(\sigma)$ if and only if the elements of $C$ are pairwise disjoint cycles whose product, taken in any order, is $\sigma$. So $\sigma$ is the product of a finite set of pairwise disjoint cycles, and that set is unique: every finite set of pairwise disjoint cycles of $X$ whose product is $\sigma$ equals $C(\sigma)$. For $\sigma$ the identity, $C(\sigma)$ is the empty set, whose product is the identity.

## Remarks

Mathlib's [`Equiv.Perm.cycleFactorsFinset_eq_finset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Factors.lean#L509 "Equiv.Perm.cycleFactorsFinset_eq_finset") states the result for a permutation of a finite type in the following form: a finite set of permutations is the set of cycle factors of $\sigma$ that Mathlib attaches to $\sigma$ if and only if its elements are cycles, pairwise disjoint, with product $\sigma$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Proposition 4.26, p. 66, for $X = \{1, \dots, n\}$. The proof specifies the conventions for uniqueness: one may only leave out cycles of length $1$, reorder the cycles, and write each cycle starting from another of its elements. With cycles taken as permutations of length at least $2$, as here, that is the uniqueness of the set $C$. That disjoint cycles commute is stated on the same page.
