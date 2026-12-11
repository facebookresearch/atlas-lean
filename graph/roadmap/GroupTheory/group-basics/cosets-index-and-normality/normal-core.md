# Normal core of a subgroup

Let $H$ be a subgroup of a group $G$. The *normal core* of $H$ is

$$
\operatorname{core}_G(H) = \{a \in G : bab^{-1} \in H \text{ for all } b \in G\} = \bigcap_{b \in G} b^{-1}Hb.
$$

**Properties (not part of the linked definition).** It is a [normal subgroup](../normal-subgroup.md) of $G$ contained in $H$, and it contains every normal subgroup of $G$ contained in $H$.

## Sources

- At the Mathlib revision below, the three properties in the last sentence are `Subgroup.normalCore_normal`, `Subgroup.normalCore_le` and `Subgroup.normal_le_normalCore` in `Mathlib.Algebra.Group.Subgroup.Basic`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Lemma 4.10.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.normalCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L724 "Subgroup.normalCore"), in `Mathlib.Algebra.Group.Subgroup.Basic`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the core as the largest normal subgroup contained in $H$: [`Subgroup.normalCore_eq_iSup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L750 "Subgroup.normalCore_eq_iSup"), in `Mathlib.Algebra.Group.Subgroup.Basic`.
