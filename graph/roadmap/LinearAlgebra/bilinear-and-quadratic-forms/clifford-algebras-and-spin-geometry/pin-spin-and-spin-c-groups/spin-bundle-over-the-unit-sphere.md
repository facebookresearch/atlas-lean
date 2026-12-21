# The spin bundle over the unit sphere

Let $n\ge4$ be an integer. Use the real positive definite Clifford algebra
on $\mathbb R^n$, its first standard unit vector $e_1$ and the unit sphere
$S^{n-1}$. The orbit map

$$
\mathrm{Spin}(n)\longrightarrow S^{n-1},\qquad a\longmapsto ae_1a^{-1}
$$

is a locally trivial fibre bundle. Its fibre over $e_1$ is the copy of
$\mathrm{Spin}(n-1)$ acting on the orthogonal complement of $e_1$.

## Depends on

- [Pin, Spin and reduced Spin groups](pin-spin-and-spinc-groups-definitions.md)
- [Double covers by Spin and reduced Spin](pin-and-spin-double-cover-exact-sequences.md)

## Proof depends on

- [Local triviality over a closed subgroup quotient](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/bundle-of-a-linear-lie-group-over-a-closed-subgroup-quotient.md)
- [Double covers by Spin and reduced Spin](pin-and-spin-double-cover-exact-sequences.md)
- [Reflections from Clifford vectors](../clifford-structure-and-classification/twisted-adjoint-representation-and-reflections.md)
- [Generation by reflections](../clifford-structure-and-classification/cartan-dieudonne-reflection-generation.md)

## Expansion

Identify the stabilizer of $e_1$ as the closed subgroup $\mathrm{Spin}(n-1)$ and use transitivity to identify the quotient with the sphere. Apply the local triviality theorem to this quotient of a linear Lie group.

## Sources

- J. Gallier, [*Clifford Algebras, Clifford Groups, and a Generalization of the Quaternions: The Pin and Spin Groups*](https://arxiv.org/pdf/0805.0311v3), tutorial notes, arXiv:0805.0311v3 (2014), §1.8, fact (3), the stabilizer discussion and Proposition 1.23, p. 41.
