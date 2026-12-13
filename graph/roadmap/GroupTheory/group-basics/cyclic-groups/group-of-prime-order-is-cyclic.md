# A group of prime order is cyclic

Let $p$ be a prime and let $G$ be a group with exactly $p$ elements. Then $G$ is [cyclic](cyclic-group.md); in fact any element other than $1$ generates $G$, by [Lagrange's theorem](../lagrange-theorem.md).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Example 1.28.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`isCyclic_of_prime_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean#L122 "isCyclic_of_prime_card"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the fact that every element other than $1$ generates the group: [`zpowers_eq_top_of_prime_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean#L96 "zpowers_eq_top_of_prime_card"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup`.
