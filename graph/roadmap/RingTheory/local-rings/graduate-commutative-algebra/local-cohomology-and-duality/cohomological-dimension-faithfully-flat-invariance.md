# Cohomological dimension under faithfully flat base change

Let $I \subset A$ be a [finitely generated](../../../modules/finitely-generated-module.md) [ideal](../../../commutative-rings/ideal.md) of a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$. Set $Y = V(I) \subset X = \operatorname{Spec}(A)$. The cohomological dimension $\text{cd}(A, I)$ is the smallest integer $d \geq -1$ such that the [local cohomology](local-cohomology.md) $H^i_Y(A)$ vanishes for all $i > d$.

Let $A \to B$ be a ring map. Let $I \subset A$ be a finitely generated ideal. Then $\text{cd}(B, IB) \leq \text{cd}(A, I)$. If $A \to B$ is [faithfully flat](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md), then equality holds.

## Depends on

- [Local cohomology of a module](local-cohomology.md)
- [Faithfully flat module](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- Dualizing Complexes, Tag 0ALZ (used with the definition to compare $\text{cd}(B, IB)$ and $\text{cd}(A, I)$).

## Expansion

- Define the spectrum $\operatorname{Spec}(A)$ of a ring and the closed subset $V(I)$ of primes containing $I$, and ring maps.
- Prove Lemma 51.4.5 from the definition and Dualizing Complexes, Tag 0ALZ.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Definition 51.4.2, Lemma 51.4.1, Lemma 51.4.5.
