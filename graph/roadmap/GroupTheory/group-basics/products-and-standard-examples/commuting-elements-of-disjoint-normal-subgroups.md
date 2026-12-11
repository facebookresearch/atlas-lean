# Elements of two normal subgroups with trivial intersection commute

Let $H_1$ and $H_2$ be [normal subgroups](../normal-subgroup.md) of a group $G$ with $H_1 \cap H_2 = \{1\}$. Then $xy = yx$ for all $x \in H_1$ and $y \in H_2$: the commutator $xyx^{-1}y^{-1}$ lies in $H_1$ because $H_1$ is normal and in $H_2$ because $H_2$ is normal, so it is $1$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, proof of Proposition 1.51.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.commute_of_normal_of_disjoint`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L1100 "Subgroup.commute_of_normal_of_disjoint"), in `Mathlib.Algebra.Group.Subgroup.Basic`.
