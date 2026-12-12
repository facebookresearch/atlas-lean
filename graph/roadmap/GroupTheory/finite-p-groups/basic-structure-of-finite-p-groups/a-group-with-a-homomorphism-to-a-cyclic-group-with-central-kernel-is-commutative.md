# A group with a homomorphism to a cyclic group whose kernel is central is commutative

Let $G$ be a group, let $C$ be a [cyclic group](../../group-basics/cyclic-groups/cyclic-group.md) and let $f \colon G \to C$ be a [group homomorphism](../../semigroups-and-monoids/group-homomorphism.md) whose [kernel](../../group-basics/group-homomorphism-kernel.md) is contained in the [center](../../group-basics/group-center.md) $Z(G)$. Then $G$ is commutative: $ab = ba$ for all $a, b \in G$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Lemma 4.19, p. 63, in the case where $f$ is the quotient map $G \to G/H$ by a subgroup $H \subseteq Z(G)$ with $G/H$ cyclic.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L181 "MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center").
