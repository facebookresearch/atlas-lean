# An abelian group is simple exactly when its order is prime

Let $G$ be an abelian group. Then $G$ is a [simple group](../../group-basics/simple-group.md) if and only if its order $|G|$ is a prime number, with the convention that an infinite group has order $0$. A finite abelian simple group is therefore cyclic of prime order.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Solvable groups", p. 90 (a commutative group is simple if and only if it is cyclic of prime order).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CommGroup.is_simple_iff_prime_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L273 "CommGroup.is_simple_iff_prime_card").
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the final sentence: [`isCyclic_of_prime_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean#L122 "isCyclic_of_prime_card"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup`.
