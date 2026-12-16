# Cohomological dimension under faithfully flat base change

Let $I \subset A$ be a [finitely generated](../../../modules/finitely-generated-module.md) [ideal](../../../commutative-rings/ideal.md) of a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$. Set $Y = V(I) \subset X = \operatorname{Spec}(A)$, where $\operatorname{Spec}(A)$ is the set of prime ideals of $A$ with the Zariski topology and $V(I)$ is the set of primes containing $I$. The cohomological dimension $\text{cd}(A, I)$ is the smallest integer $d \geq -1$ such that the [local cohomology](local-cohomology.md) $H^i_Y(A)$ vanishes for all $i > d$.

Let $A \to B$ be a ring map. Let $I \subset A$ be a finitely generated ideal. Then $\text{cd}(B, IB) \leq \text{cd}(A, I)$. If $A \to B$ is [faithfully flat](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md), then equality holds.

## Depends on

- [Local cohomology of a module](local-cohomology.md)
- [Faithfully flat module](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Expansion

- Define the [functor](../../../../CategoryTheory/categories-and-functors/functor.md) $R\Gamma_Z$ as the right derived functor of sections with support in $Z$, with $H^i_Z = H^i \circ R\Gamma_Z$ (The Stacks Project, Dualizing Complexes, Section 47.9, Equation (47.9.0.1)).
- Prove that for a ring map $A \to B$, a finitely generated ideal $I \subset A$, $Z = V(I)$ and $Y = V(IB)$, one has, with $\otimes_A^{\mathbf L}$ the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md), $R\Gamma_Z(K) \otimes_A^{\mathbf L} B = R\Gamma_Y(K \otimes_A^{\mathbf L} B)$ functorially in $K$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(A)$ (The Stacks Project, Dualizing Complexes, Tag 0ALZ).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Definition 51.4.2, Lemma 51.4.1, Lemma 51.4.5.
