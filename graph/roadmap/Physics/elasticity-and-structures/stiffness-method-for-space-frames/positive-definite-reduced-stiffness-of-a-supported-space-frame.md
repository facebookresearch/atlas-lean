# Supports without rigid motions make the reduced stiffness matrix positive definite

Let $K$ be the [assembled stiffness matrix](kernel-of-the-assembled-stiffness-matrix-of-a-space-frame.md) of a connected space frame with node set $V$, on the nodal displacements $q=(u_i,\theta_i)_{i\in V}\in\mathbb R^{6|V|}$. Homogeneous linear support conditions restrict $q$ to a linear subspace $W$ of $\mathbb R^{6|V|}$, the *admissible* displacements. Let $S$ be a real $6|V|\times m$ matrix with independent columns that span $W$, so that $q=Sy$ describes $W$ by the free coordinates $y\in\mathbb R^m$. The reduced stiffness matrix is $S^{\mathsf T}KS$.

Then $S^{\mathsf T}KS$ is positive definite if and only if $W$ contains no nonzero displacement $(c+\omega\times x_i,\ \omega)_{i\in V}$ with $c,\omega\in\mathbb R^3$, that is, if and only if the supports admit no nonzero infinitesimal rigid motion of the frame.

## Depends on

- [Kernel of the assembled stiffness matrix of a space frame](kernel-of-the-assembled-stiffness-matrix-of-a-space-frame.md), for the matrix $K$
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Cross](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Kernel of the assembled stiffness matrix of a space frame](kernel-of-the-assembled-stiffness-matrix-of-a-space-frame.md), for its kernel and semidefiniteness
- A positive semidefinite matrix $M$ satisfies $Mq=0$ if and only if $q^{\mathsf T}Mq=0$ (Mathlib, `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`)

## Expansion

A good expansion states the criterion for a general positive semidefinite matrix: its restriction to a subspace is positive definite if and only if the subspace meets the kernel only in zero.

## Sources

- Henri P. Gavin, [*Structural Element Stiffness, Mass, and Damping Matrices*](https://people.duke.edu/~hpgavin/StructuralDynamics/StructuralElements.pdf), Duke University, CEE 541, Fall 2020, revision of 19 March 2021, §8, pp. 40–43, for transforming element matrices and adding their entries at the corresponding structural coordinates, illustrated there on a planar structure.
- General background, not cited for these results: T. H. G. Megson, *Aircraft Structures for Engineering Students*, 5th edition, Butterworth-Heinemann, 2012 (not read; unverified).

The criterion and its proof are derived here.
