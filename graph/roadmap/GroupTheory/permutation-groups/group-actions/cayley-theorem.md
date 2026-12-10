# Cayley's theorem: every group embeds in the symmetric group on itself

Let $G$ be a [group](../../group-basics/group.md), and for $a \in G$ let $a_L \colon G \to G$ be left multiplication by $a$, $a_L(x) = ax$. Then each $a_L$ is a permutation of $G$, and $a \mapsto a_L$ is an injective [group homomorphism](../../semigroups-and-monoids/group-homomorphism.md) from $G$ to the [symmetric group](../../automorphisms/automorphism-groups/symmetric-group.md) $\operatorname{Sym}(G)$. No finiteness of $G$ is assumed.

## Depends on

- [Group](../../group-basics/group.md)
- [Multiplication-preserving maps and group homomorphisms](../../semigroups-and-monoids/group-homomorphism.md)
- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md)

## Remarks

Mathlib states a general form for faithful actions: for a group $G$ acting [faithfully](faithful-action.md) on a set $X$, [`Equiv.Perm.subgroupOfMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Subgroup.lean#L72 "Equiv.Perm.subgroupOfMulAction") is an isomorphism from $G$ onto the image of the [homomorphism $G \to \operatorname{Sym}(X)$ of the action](action-as-homomorphism-to-symmetric-group.md). The action of $G$ on itself by left multiplication is faithful (Conrad, Example 2.18, p. 9).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Theorem 1.22 and its proof, p. 16.
- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 1.2 and its proof, pp. 1–2, for a finite group, and Example 2.18, p. 9.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the general form for faithful actions: [`Equiv.Perm.subgroupOfMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Subgroup.lean#L72 "Equiv.Perm.subgroupOfMulAction"), in `Mathlib.GroupTheory.Perm.Subgroup`.
