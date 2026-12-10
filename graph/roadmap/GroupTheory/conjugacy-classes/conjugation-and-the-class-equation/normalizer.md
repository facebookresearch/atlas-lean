# Normalizer of a subset of a group

Let $S$ be a subset of a group $G$. The *normalizer* of $S$ is the subgroup

$$
N_G(S) = \{g \in G : \text{for all } n \in G,\ n \in S \iff gng^{-1} \in S\},
$$

the set of $g$ with $gSg^{-1} = S$.

Not part of the definition: when $S = H$ is a subgroup, $N_G(H)$ is the largest subgroup of $G$ containing $H$ as a [normal subgroup](../../group-basics/normal-subgroup.md), and it is the stabilizer of $H$ for the action of $G$ on its subgroups by conjugation (Milne, Example 4.6).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Example 4.6 (the normalizer of a subgroup; the subset form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.normalizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Defs.lean#L658 "Subgroup.normalizer"), in `Mathlib.Algebra.Group.Subgroup.Defs`.
