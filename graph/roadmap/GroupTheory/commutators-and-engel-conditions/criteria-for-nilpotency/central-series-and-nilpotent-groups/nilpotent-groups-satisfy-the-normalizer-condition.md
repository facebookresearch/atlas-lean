# Nilpotent groups satisfy the normalizer condition

Let $G$ be a [nilpotent](../../nilpotent-group.md) group. Then every proper subgroup $H$ of $G$ is properly contained in its [normalizer](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md): if $H \ne G$, then $H \subsetneq N_G(H)$. When $G$ is trivial it has no proper subgroup, and the statement says nothing.

## Sources

- Keith Conrad, *Subgroup series I*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf> (copy read on 10 December 2026), Theorem 5.15(2), p. 18 (for nontrivial $G$).
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Lemma 6.20, p. 95 (for finite $G$).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Group.normalizerCondition_of_isNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L993 "Group.normalizerCondition_of_isNilpotent").
