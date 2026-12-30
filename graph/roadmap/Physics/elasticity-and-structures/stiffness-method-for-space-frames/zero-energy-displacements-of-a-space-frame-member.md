# Zero-energy displacements of a space frame member

Consider a straight prismatic, linear-elastic Euler–Bernoulli member from the point $x_1\in\mathbb R^3$ to the point $x_2\ne x_1$, of length $L=|x_2-x_1|$, with positive axial rigidity $EA$, torsional rigidity $GJ$ and bending rigidities $EI_y,EI_z$, and with both shear flexibility parameters zero. Let $R$ be the matrix whose rows are the axes of its right-handed orthonormal local frame, so that $R$ is orthogonal with determinant one and $R(x_2-x_1)=(L,0,0)$. Let $k$ be the [local elastic stiffness matrix](local-elastic-stiffness-of-a-space-frame-member.md) of the member, with its two axial and two bending blocks.

Describe the displacement of the ends in global axes by $q=(u_1,\theta_1,u_2,\theta_2)\in\mathbb R^{12}$, with the translation $u_i\in\mathbb R^3$ and the infinitesimal rotation $\theta_i\in\mathbb R^3$ of the end $i$, and let $T$ be the linear map that sends $q$ to its local coordinates, that is, to the entries of $Ru_1,R\theta_1,Ru_2,R\theta_2$. Then $T^{\mathsf T}kT$ is symmetric and positive semidefinite, and

$$
T^{\mathsf T}kT\,q=0\quad\Longleftrightarrow\quad\theta_1=\theta_2\ \text{ and }\ u_2-u_1=\theta_1\times(x_2-x_1).
$$

So the member stores no energy exactly when its two ends move as in an infinitesimal rigid motion $x\mapsto c+\omega\times x$.

## Depends on

- [Local elastic stiffness of a space frame member](local-elastic-stiffness-of-a-space-frame-member.md)
- [Cross](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [Positive definite matrices are positive semidefinite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md), for the notion of a positive semidefinite matrix

## Proof depends on

- [Stiffness matrix of a two-node axial element](../stiffness-method-for-beams-and-frames/axial-stiffness.md), for the axial and torsional blocks
- [The beam element stiffness matrix is symmetric](../stiffness-method-for-beams-and-frames/beam-stiffness-transpose.md)
- [The beam element stiffness matrix is positive semidefinite](../stiffness-method-for-beams-and-frames/beam-stiffness-pos-semidef.md)
- [The kernel of the beam stiffness matrix is the rigid motions](../stiffness-method-for-beams-and-frames/beam-stiffness-mul-vec-eq-zero-iff.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md), for an orthogonal change of axes of determinant one

## Expansion

A good expansion first finds the kernel in local axes from the four blocks of $k$, with the sign convention for the slope of the displacement along the third axis, and then changes to global axes.

## Sources

- Henri Gavin, [*Geometric Stiffness Effects in 2D and 3D Frames*](https://people.duke.edu/~hpgavin/cee421/frame-finite-def.pdf), Duke University, CEE 421L, Fall 2012, revision of 28 April 2025, §§5–6, pp. 9–12, for the local elastic element convention.
- General background, not cited for these results: T. H. G. Megson, *Aircraft Structures for Engineering Students*, 5th edition, Butterworth-Heinemann, 2012 (not read; unverified).

The kernel of the element and its proof are derived here.
