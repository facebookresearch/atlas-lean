# Reduced words and normal forms

Free groups through reduced words: the reduced-word normal form, the universal property and the uniqueness it gives, the solvable word problem, the size of generating sets compared with free bases, the rank of a free group, the free group on one generator, and surjections from free groups. Reduced words, word reduction and its confluence are linked in Mathlib below. Follows Milne, Chapter 2, and Löh, Sections 1.2 and 2.3.

- [Universal property of the free group on a set](universal-property-of-free-groups.md)
- [The free group on a set is unique up to a unique isomorphism](uniqueness-of-the-free-group.md)
- [Reduced-word normal form of an element of a free group](normal-form-for-free-groups.md)
- [Free groups of finite rank have solvable word problem](word-problem-for-free-groups.md)
- [Homomorphisms from a group are determined by a generating set](homomorphisms-determined-by-generators.md)
- [Cardinality of a free group on a nonempty set](cardinality-of-a-free-group.md)
- [A generating set of a free group is at least as large as a free basis](rank-of-a-free-group.md)
- [All free generating sets of a free group have the same cardinality](free-bases-have-the-same-cardinality.md)
- [Rank of a free group](free-group-rank.md)
- [Free groups on two sets are isomorphic exactly when the sets have the same cardinality](free-groups-isomorphic-iff-same-cardinality.md)
- [The free group on one generator is infinite cyclic](free-group-on-one-generator.md)
- [A homomorphism from a free group is onto exactly when the images of the generators generate](every-group-is-a-quotient-of-a-free-group.md)
- [A group is finitely generated exactly when it is a quotient of a free group on a finite set](finitely-generated-iff-quotient-of-free-group.md)

## Related topics

- [Free group](../free-group.md): the definition of a free group.
- [Free subgroups with arbitrarily large finite bases](../free-groups-and-actions-on-trees/free-groups-contain-free-subgroups-of-large-finite-rank.md): the distinction between generating a subgroup and generating the whole group.
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md): presentations by generators and relations.
- [Presentations of standard groups](../../presentations-and-decision-problems/presentations-of-standard-groups/README.md): presentations of cyclic, quaternion and infinite dihedral groups.

## In Mathlib

- [reduced words](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L374 "FreeGroup.IsReduced")
- [reduction of words](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L89 "FreeGroup.Red")
- [word reduction is confluent (Church–Rosser), so every word has exactly one reduced form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L198 "FreeGroup.Red.church_rosser")
