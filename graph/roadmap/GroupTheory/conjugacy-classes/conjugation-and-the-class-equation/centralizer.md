# Centralizer of a subset of a group

Let $S$ be a subset of a group $G$. The *centralizer* of $S$ is the subgroup

$$
C_G(S) = \{g \in G : gs = sg \text{ for all } s \in S\}.
$$

**Remark (not part of the linked definition).** For $S = \{x\}$ it is the centralizer $C_G(x)$ of the element $x$, the [stabilizer](../../permutation-groups/group-actions/stabilizer-group-action.md) of $x$ for the conjugation action; for $S = G$ it is the [centre](../../group-basics/group-center.md).

## Sources

- At the Mathlib revision below, the two special cases are `ConjAct.stabilizer_eq_centralizer` and `Subgroup.centralizer_eq_comap_stabilizer` in `Mathlib.GroupTheory.GroupAction.ConjAct`, and `Subgroup.centralizer_univ` in `Mathlib.GroupTheory.Subgroup.Centralizer`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Example 4.5(a) (the centralizer of an element; the subset form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Subgroup/Centralizer.lean#L31 "Subgroup.centralizer"), in `Mathlib.GroupTheory.Subgroup.Centralizer`.
