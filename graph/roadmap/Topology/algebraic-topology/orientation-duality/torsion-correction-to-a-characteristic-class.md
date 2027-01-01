# Torsion correction of a characteristic integral class

Let $X$ be a closed oriented smooth four-manifold, and write $x\cdot x$ for
the integral self-intersection of $x\in H_2(X;\mathbb Z)$. There is an integral
class $c\in H^2(X;\mathbb Z)$ such that

$$
\langle c,x\rangle\equiv x\cdot x\pmod 2\qquad(x\in H_2(X;\mathbb Z)).
$$

For every such $c$ there exists a torsion class $t\in H^2(X;\mathbb Z)$ with
$(c+t)\bmod 2=w_2(TX)$. The torsion correction is not required to be zero.

## Depends on

- [Singular homology with coefficients, with empty subspace](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md)
- [Poincaré duality](poincare-duality-theorem.md)
- [Fundamental class](fundamental-class.md) and [cup product](../homology-cohomology/cup-product.md): $x\cdot x=\langle\alpha\smile\alpha,[X]\rangle$, where $\alpha\in H^2(X;\mathbb Z)$ is the Poincaré dual of $x$.
- [Wu classes and the total Stiefel–Whitney class](wu-classes-of-a-closed-manifold.md), for $w_2(TX)$.

## Proof depends on

- [The mod-two self-intersection formula in dimension four](wu-parity-in-dimension-four.md)
- [Structure of finitely generated abelian groups](../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md): lift the parity functional from the free quotient.
- [Cap product of singular homology with singular cohomology](../homology-cohomology/cap-product.md): for the representatives obtained by capping with the fundamental cycle.
- [Submodules of a finite free PID module have finite bases](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/submodules-of-finite-free-modules-over-a-pid.md): for the subgroup of cycles supported on the finitely many relevant faces.
- [Graded commutativity of the cup product](../homology-cohomology/cup-product-graded-commutativity.md): for symmetry of the degree-two intersection pairing.
- [Integral evaluation on a closed four-manifold](../homology-cohomology/part-01/integral-evaluation-on-four-manifolds.md)
- [Top-degree local homology is obtained by extending integral coefficients](local-homology-coefficient-isomorphism.md): for reduction of the fundamental class modulo two.
- [Torsion lift of a class vanishing on integral cycles](../homology-cohomology/part-01/torsion-lift-of-a-class-vanishing-on-integral-cycles.md)

## Sources

- Dietmar Salamon, [*Spin Geometry and Seiberg-Witten Invariants*](https://web.archive.org/web/20260403041221/https://people.math.ethz.ch/~salamon/PREPRINTS/witsei.pdf), ETH Zürich notes, August 1999, Theorem 5.10, (5.8), Lemma 5.11 and the proof of Theorem 5.10, pp. 162–163.
