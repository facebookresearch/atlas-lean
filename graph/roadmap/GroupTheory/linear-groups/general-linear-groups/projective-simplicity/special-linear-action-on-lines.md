# The special linear action on projective points in degree at least three

Let $F$ be a field and $n\ge 3$, and let $\mathrm{SL}_n(F)$ act on the one-dimensional subspaces of $F^n$ (column vectors) by $A\cdot Fv=F(Av)$. This action is doubly transitive: it is transitive on ordered pairs of distinct such subspaces. Its kernel is the center of $\mathrm{SL}_n(F)$. The stabilizer of the line spanned by the first standard basis vector contains the abelian normal subgroup

$$
U=\left\{\begin{pmatrix}1&v\\0&I_{n-1}\end{pmatrix}:v\in F^{1\times(n-1)}\right\},
$$

where $I_{n-1}$ denotes the identity matrix.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Projective space of a vector space over a division ring](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [Kernel of a homomorphism from a group](../../../group-basics/group-homomorphism-kernel.md)
- [Transitive action](../../../permutation-groups/group-actions/transitive-action.md)
- [Center of a group](../../../group-basics/group-center.md)
- [Stabilizer of a point under a group action](../../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)

## Proof depends on

- [Center of the general linear group and its action on lines](../centers-and-orders/general-linear-center.md)
- [Center of the special linear group](../centers-and-orders/special-linear-center.md)
- [The kernel of a homomorphism from a group is a normal subgroup](../../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [Extending a linearly independent set within a larger set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Expansion

- Prove that if $v_1,\dots,v_n$ and $w_1,\dots,w_n$ are bases of $F^n$ and $L$ is the [linear map](../../../../Algebra/modules/linear-map.md) with $Lv_i=w_i$, then the linear map sending $v_i\mapsto w_i$ for $i<n$ and $v_n\mapsto(\det L)^{-1}w_n$ has determinant $1$ (stated without proof in Conrad, 2024, proof of Theorem 4.1, p. 5).
- Prove that this linear map sends each line $Fv_i$ to $Fw_i$ (stated without proof in Conrad, 2024, proof of Theorem 4.1, p. 5).
- Prove that the stabilizer of the line $Fe_1$ in $\mathrm{SL}_n(F)$ consists of the matrices $\begin{pmatrix}a&*\\0&M\end{pmatrix}$ with $M\in\mathrm{GL}_{n-1}(F)$, $*$ a row vector of length $n-1$, and $a=(\det M)^{-1}$ (stated without proof in Conrad, 2024, proof of Theorem 4.1, p. 6).
- Find a source showing that $\begin{pmatrix}a&*\\0&M\end{pmatrix}\mapsto M$ is a [group homomorphism](../../../semigroups-and-monoids/group-homomorphism.md) from that stabilizer to $\mathrm{GL}_{n-1}(F)$; Conrad (proof of Theorem 4.1, p. 6) states only that this projection has abelian kernel $U$.
- Prove that the kernel of that projection is $U$ (stated without proof in Conrad, 2024, proof of Theorem 4.1, p. 6).
- Prove that $\begin{pmatrix}1&v\\0&I_{n-1}\end{pmatrix}\mapsto v$ is an isomorphism from $U$ onto the additive group $F^{1\times(n-1)}$ (stated without proof in Conrad, 2024, proof of Theorem 4.1, p. 6, (4.1)).

## Sources

- Keith Conrad, [*Simplicity of $\mathrm{PSL}_n(F)$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf), §4, Theorem 4.1 and the subgroup in (4.1), pp. 5–6, for the action on lines by left multiplication on column vectors.
- Keith Conrad, *Simplicity of $\mathrm{PSL}_n(F)$*, read in the author's PDF of 23 November 2024 (SHA-256 b335ab29380680aa34a2e06ed9023feeff80ebe659bb94f339620338dea1a3d4): §4, proof of Theorem 4.1 and (4.1), pp. 5–6.
