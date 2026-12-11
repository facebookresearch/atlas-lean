# Reduced words and normal forms

Free groups through reduced words: the reduced-word normal form, the universal property, the solvable word problem, the size of generating sets compared with free bases, and surjections from free groups. Reduced words, word reduction and its confluence are linked in Mathlib below. Follows Milne, Chapter 2, and Löh, Sections 1.2 and 2.3.

- [Universal property of the free group on a set](universal-property-of-free-groups.md)
- [Reduced-word normal form of an element of a free group](normal-form-for-free-groups.md)
- [Free groups of finite rank have solvable word problem](word-problem-for-free-groups.md)
- [A generating set of a free group is at least as large as a free basis](rank-of-a-free-group.md)
- [A homomorphism from a free group is onto exactly when the images of the generators generate](every-group-is-a-quotient-of-a-free-group.md)

## Related topics

- [Free group](../free-group.md): the definition of a free group.
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md): presentations by generators and relations.

## In Mathlib

- [reduced words](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L374 "FreeGroup.IsReduced")
- [reduction of words](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L89 "FreeGroup.Red")
- [word reduction is confluent (Church–Rosser), so every word has exactly one reduced form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L198 "FreeGroup.Red.church_rosser")
