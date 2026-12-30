# A square partition of space from a partition of unity on the sphere

Let $n\ge1$, let $S^{n-1}$ be the unit sphere in $\mathbb R^n$, and let $\psi_1,\ldots,\psi_m:S^{n-1}\to[0,1]$ be smooth functions with $\sum_{j=1}^m\psi_j=1$. Then there is a smooth [square partition](real-cutoffs-with-sum-of-squares-one.md) $\phi_1,\ldots,\phi_m:\mathbb R^n\to[0,1]$, so that $\sum_j\phi_j^2=1$, with

$$
\phi_j(x)=\frac{\psi_j(x/|x|)}{\bigl(\sum_{i=1}^m\psi_i(x/|x|)^2\bigr)^{1/2}}\qquad\text{for }|x|\ge1 .
$$

In particular $\phi_j(\lambda x)=\phi_j(x)$ for $|x|\ge1$ and $\lambda\ge1$, and

$$
\operatorname{supp}\phi_j\cap\{|x|\ge1\}=\{x:|x|\ge1,\ x/|x|\in\operatorname{supp}\psi_j\},
$$

where the support is the closure of the set on which the function is nonzero.

## Depends on

- [Real cutoffs with sum of squares one](real-cutoffs-with-sum-of-squares-one.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md), for the unit ball and the complement of the closed half-unit ball: a smooth function with values in $[0,1]$ that is supported in the open unit ball and equal to one near zero
- [The unit sphere is an analytic manifold](../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md): a smooth map into $\mathbb R^n$ with values in the sphere is smooth as a map into the sphere (Mathlib, `ContMDiff.codRestrict_sphere`), used for $x\mapsto x/|x|$
- The Euclidean norm is smooth away from zero (Mathlib, `contDiffAt_norm`), used for $x\mapsto x/|x|$ and for the division by the length of the vector of cutoffs

## Expansion

A good expansion extends the functions radially, patches each of them to one near zero, and divides by the Euclidean length of the resulting vector, which is nowhere zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), AMS Graduate Studies in Mathematics 157, §11.2, the radial extension, interpolation and square normalization in the proof of Lemma 11.4, p. 280, for the construction.

The statement for a general partition on the sphere, and its proof, are derived here.
