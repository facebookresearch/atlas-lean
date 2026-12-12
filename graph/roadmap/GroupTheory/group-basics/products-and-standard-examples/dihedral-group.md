# Dihedral group

For a natural number $n$, the *dihedral group* $D_n$ has the $2n$ elements $r_i$ and $s_i$ for $i \in \mathbb{Z}/n\mathbb{Z}$ (infinitely many when $n = 0$, where $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$), with multiplication

$$
r_i r_j = r_{i+j}, \quad r_i s_j = s_{j-i}, \quad s_i r_j = s_{i+j}, \quad s_i s_j = r_{j-i},
$$

identity $r_0$, and inverses $r_i^{-1} = r_{-i}$ and $s_i^{-1} = s_i$.

Not part of the definition: for $n \ge 3$ it is the symmetry group of a regular $n$-gon: $r_i$ is the rotation by $2\pi i/n$ and $s_i$ are the reflections. Writing $r = r_1$ and $s = s_0$, one has $r^n = 1$, $s^2 = 1$ and $srs^{-1} = r^{-1}$. Some authors write $D_{2n}$ for this group; $D_0$ is the infinite dihedral group.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Example 1.17.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`DihedralGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L31 "DihedralGroup"), in `Mathlib.GroupTheory.SpecificGroups.Dihedral`.
