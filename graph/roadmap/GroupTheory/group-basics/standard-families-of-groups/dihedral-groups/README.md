# Dihedral groups

For a nonnegative integer $n$, write the elements of the dihedral group $D_n$ as $r_i$ and $s_i$. The index $i$ is taken modulo $n$ for $n>0$ and ranges over all integers for $n=0$. The identity is $r_0$. Multiplication is given by

$$
\begin{aligned}
r_i r_j &= r_{i+j},  &r_i s_j &= s_{j-i},\\
s_i r_j &= s_{i+j},  &s_i s_j &= r_{j-i}.
\end{aligned}
$$

The inverses are $r_i^{-1}=r_{-i}$ and $s_i^{-1}=s_i$.

## Idea

The two kinds of elements distinguish rotations from reflections. Each reflection is its own inverse, while undoing a rotation reverses its index.

## Statements

- [Dihedral group](dihedral-group.md) — `DihedralGroup`.
- [The abelian members of the dihedral family](the-abelian-members-of-the-dihedral-family.md)
- [The cyclic member of the dihedral family](the-cyclic-member-of-the-dihedral-family.md)
