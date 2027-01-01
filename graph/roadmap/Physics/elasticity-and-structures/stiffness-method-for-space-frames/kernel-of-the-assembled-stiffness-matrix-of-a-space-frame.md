# Kernel of the assembled stiffness matrix of a space frame

A *space frame* has a finite nonempty set $V$ of nodes at positions $x_i\in\mathbb R^3$, $i\in V$, and a finite set of members. Each member $e$ is a straight prismatic, linear-elastic Euler–Bernoulli beam element between two nodes at different positions, with positive axial, torsional and two bending rigidities and with both shear flexibility parameters zero, rigidly connected at its ends, so that all members at a node share its translation $u_i\in\mathbb R^3$ and its infinitesimal rotation $\theta_i\in\mathbb R^3$. Assume that the graph of the nodes and members is connected.

Write $q=(u_i,\theta_i)_{i\in V}\in\mathbb R^{6|V|}$, let $T_e$ gather the displacements of the two ends of $e$ and express them in the member's right-handed orthonormal axes, and let $k_e$ be the [local elastic stiffness matrix](local-elastic-stiffness-of-a-space-frame-member.md) of $e$. The assembled stiffness matrix is $K=\sum_eT_e^{\mathsf T}k_eT_e$.

Then $K$ is symmetric and positive semidefinite, and its kernel is exactly the set of the vectors

$$
u_i=c+\omega\times x_i,\qquad\theta_i=\omega\qquad(i\in V)\qquad\text{with }c,\omega\in\mathbb R^3,
$$

the nodal displacements of the infinitesimal rigid motions $x\mapsto c+\omega\times x$ of the whole frame. The kernel has dimension six.

## Depends on

- [Local elastic stiffness of a space frame member](local-elastic-stiffness-of-a-space-frame-member.md)
- [Cross](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [Positive definite matrices are positive semidefinite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md), for the notion of a positive semidefinite matrix

## Proof depends on

- [Zero-energy displacements of a space frame member](zero-energy-displacements-of-a-space-frame-member.md)
- A positive semidefinite matrix $M$ satisfies $Mq=0$ if and only if $q^{\mathsf T}Mq=0$ (Mathlib, `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`)
- In a connected graph any two vertices are joined by a walk (Mathlib, `SimpleGraph.Connected`), so a function that has equal values at the ends of each edge is constant

## Expansion

A good expansion separates two facts. For a finite sum of positive semidefinite matrices, the kernel is the intersection of the kernels. Along the walks of a connected graph, $\theta_i$ and $u_i-\theta_i\times x_i$ do not change.

## Related results

- [The principle of virtual work for a supported plane truss](../pin-jointed-trusses/supported-virtual-work-iff.md), for the different support and member assumptions of a pin-jointed plane truss.

## Sources

- Henri P. Gavin, [*Structural Element Stiffness, Mass, and Damping Matrices*](https://people.duke.edu/~hpgavin/StructuralDynamics/StructuralElements.pdf), Duke University, CEE 541, Fall 2020, revision of 19 March 2021, §8, pp. 40–43, for transforming element matrices and adding their entries at the corresponding structural coordinates, illustrated there on a planar structure.
- General background, not cited for these results: T. H. G. Megson, *Aircraft Structures for Engineering Students*, 5th edition, Butterworth-Heinemann, 2012 (not read; unverified).

The argument for going from individual members to a connected frame is derived here, not attributed to the lecture notes.
