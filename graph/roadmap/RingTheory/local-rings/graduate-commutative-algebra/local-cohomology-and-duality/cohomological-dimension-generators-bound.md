# Bound on cohomological dimension by number of generators

Let $I \subset A$ be a [finitely generated](../../../modules/finitely-generated-module.md) [ideal](../../../commutative-rings/ideal.md) of a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$. Set $Y = V(I) \subset X = \operatorname{Spec}(A)$. The cohomological dimension $\text{cd}(A, I)$ is the smallest integer $d \geq -1$ such that the [local cohomology](local-cohomology.md) $H^i_Y(A)$ vanishes for all $i > d$.

Let $r \geq 0$ be an integer. If there exist $f_1, \ldots, f_r \in A$ such that $V(f_1, \ldots, f_r) = V(I)$, then $\text{cd}(A, I) \leq r$.

## Depends on

- [Local cohomology of a module](local-cohomology.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- Dualizing Complexes, Tag 0A6R (explicit description of $R\Gamma_Y$, used for Lemma 51.4.3(1)).
- Dualizing Complexes, Tag 0952 with More on Algebra, Tag 0953, or Local Cohomology, Tag 0A6T (that $R\Gamma_Z$ depends only on the closed subset $Z$, used to deduce Lemma 51.4.3(2) from part (1)).
- Section 51.4, Lemma 51.4.3(1) (that $\text{cd}(A, I)$ is at most the number of generators of $I$).

## Expansion

- Define the spectrum $\operatorname{Spec}(A)$ of a ring and the closed subset $V(I)$ of primes containing $I$.
- Prove Lemma 51.4.3(2) from part (1) and the independence of $R\Gamma_Z$ from the choice of finitely generated ideal with $V(I) = Z$: part (1) from the explicit description of $R\Gamma_Y$ in Dualizing Complexes, Tag 0A6R, and the independence from Dualizing Complexes, Tag 0952 with More on Algebra, Tag 0953, or Local Cohomology, Tag 0A6T.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Definition 51.4.2, Lemma 51.4.1, Lemma 51.4.3.
