# Kernel of the assembled stiffness matrix of a space frame

This node covers the rigid-body kernel of the direct stiffness method. Consider a space frame whose members are straight
Euler-Bernoulli beam elements with positive axial, torsional and two bending stiffnesses, rigidly connected at nodes, each node having three
translational and three rotational degrees of freedom. Let $K = \sum_e T_e^{\mathsf T} k_e T_e$ be the assembled stiffness matrix, where $k_e$ is
the element stiffness matrix in local axes and $T_e$ the transformation by the member's direction cosines. If the frame is connected, then $K$
is symmetric positive semidefinite and its kernel is exactly the six-dimensional space of nodal displacements induced by infinitesimal rigid
motions $u(x) = c + \omega \times x$ of the whole frame. Consequently any support conditions that admit no nonzero infinitesimal rigid motion make
the reduced stiffness matrix positive definite.

## Depends on

- [Local elastic stiffness of a space frame member](local-elastic-stiffness-of-a-space-frame-member.md)
- [Cross](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md), for infinitesimal rigid motions.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md), for the supported matrix.
- A finite connected frame has a nonempty set of nodes at positions $x_i\in\mathbb R^3$. Every member has positive length. Incident members share the same translation $u_i$ and rotation $\theta_i$ at a joint; no member end is released.
- The map $T_e$ gathers the two endpoints and expresses each translation and rotation in the member’s right-handed orthonormal axes. A rigid motion assigns $u_i=c+\omega\times x_i$ and $\theta_i=\omega$.
- The kernel consists of the vectors $q$ with $Kq=0$; positive semidefiniteness means $q^{\mathsf T}Kq\ge0$ for all $q$. For homogeneous linear supports use independent free coordinates: if $S$ injects them into the admissible displacements, the reduced matrix is $S^{\mathsf T}KS$.

## Proof depends on

- [The beam element stiffness matrix is symmetric](../stiffness-method-for-beams-and-frames/beam-stiffness-transpose.md)
- [The beam element stiffness matrix is positive semidefinite](../stiffness-method-for-beams-and-frames/beam-stiffness-pos-semidef.md)
- [The kernel of the beam stiffness matrix is the rigid motions](../stiffness-method-for-beams-and-frames/beam-stiffness-mul-vec-eq-zero-iff.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md), for an orthogonal change of axes of determinant one.
- For a real positive semidefinite matrix, its quadratic form vanishes precisely on its kernel. A finite sum of nonnegative terms vanishes only when each term vanishes.
- Propagation of the rotation and the translation parameter $u_i-\theta_i\times x_i$ along walks in the connected frame.

## Expansion

Establish the kernel of a single member in local axes and transfer its endpoint conditions to global axes. Characterize zero energy after assembly, propagate the common rotation and translation parameters along walks, and check injectivity of the rigid-motion parameters. Treat the restriction to supported displacements separately.

## Related results

- [The principle of virtual work for a supported plane truss](../pin-jointed-trusses/supported-virtual-work-iff.md), for the different support and member assumptions of a pin-jointed plane truss.

## Sources

- Henri Gavin, [*Geometric Stiffness Effects in 2D and 3D Frames*](https://people.duke.edu/~hpgavin/cee421/frame-finite-def.pdf), Duke University, CEE 421L, Fall 2012, revision of 28 April 2025, §§5–6, pp. 9–12, for the local elastic element convention.
- Henri P. Gavin, [*Structural Element Stiffness, Mass, and Damping Matrices*](https://people.duke.edu/~hpgavin/StructuralDynamics/StructuralElements.pdf), Duke University, CEE 541, Fall 2020, revision of 19 March 2021, §8, pp. 40–43, for transforming element matrices and adding their entries at the corresponding structural coordinates, illustrated there on a planar structure.
- T. H. G. Megson, *Aircraft Structures for Engineering Students*, 5th edition, Butterworth-Heinemann, 2012, for the matrix stiffness method (not read; unverified).
- The full kernel assertion is retained as a planned result. The argument for going from individual members to a connected frame is derived here, not attributed to the lecture notes.
