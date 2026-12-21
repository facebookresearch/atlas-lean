# Simplicity of alternating groups

Let $X$ be a finite set with decidable equality and at least five elements. Its alternating group, the group of even permutations of $X$, is nontrivial and has no normal subgroups other than the identity subgroup and the whole group.

## Idea

Start with a nonidentity normal subgroup. The first step is to find one 3-cycle in it. On at least five letters, [all 3-cycles are conjugate by even permutations](../three-cycles-are-conjugate-in-the-alternating-group.md), so normality puts every 3-cycle in the subgroup. Since [3-cycles generate the alternating group](../generating-sets/three-cycles-generate-the-alternating-group.md), there is no proper subgroup left as a possibility.

Source: Mathlib, [`alternatingGroup.isSimpleGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Simple.lean#L200 "alternatingGroup.isSimpleGroup").

## Statements

- [The alternating group on a finite set with at least five elements is simple](alternating-group-simple.md)
- [A nontrivial normal subgroup of the alternating group of degree at least five contains a 3-cycle](nontrivial-normal-subgroup-of-alternating-group-contains-a-three-cycle.md) — the first step finds a 3-cycle inside a nonidentity normal subgroup.
- [A normal subgroup of the alternating group of degree at least five that contains a 3-cycle is the whole group](normal-subgroup-of-alternating-group-containing-a-three-cycle.md) — the second step uses that one 3-cycle to recover the whole group.
