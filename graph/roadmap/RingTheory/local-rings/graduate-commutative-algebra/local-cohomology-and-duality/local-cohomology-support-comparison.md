# Local cohomology and cohomology with support over a Noetherian ring

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
let $I \subseteq A$ be an [ideal](../../../commutative-rings/ideal.md), and put $Z = V(I)$. For every $A$-module $M$ and every
nonnegative integer $i$, the natural comparison map from [local cohomology](local-cohomology.md) to cohomology with support in $Z$

$$
H^i_I(M) \longrightarrow H^i_Z(M)
$$

is an isomorphism.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local cohomology of a module](local-cohomology.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)

## Expansion

- Define the closed subset $V(I)$ of the spectrum of $A$ (Stacks, Section 10.17, Tag 00DY).
- Define the cohomology $H^i_Z(M)$ of an $A$-module $M$ with support in $Z$ (Stacks, Section 47.10, Tag 0BJD).
- Define the natural map $H^i_I(M) \to H^i_Z(M)$ (Stacks, Section 47.10, (47.10.0.1), Tag 0BJD).
- Define the full subcategory $D_{I^\infty\text{-torsion}}(A)$ of the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(A)$ (Stacks, Section 47.8, Tag 0952).
- Define the functor $R\Gamma_I$ on $D(A)$ (Stacks, Section 47.8, Tag 0952).
- Define the functor $R\Gamma_Z$ on $D(A)$ (Stacks, Section 47.10, Tag 0BJD).
- Prove that for an ideal $I$ of a Noetherian ring $A$ and an injective $A$-module $J$, the $I$-power torsion [submodule](../../../../Algebra/modules/submodule.md) $J[I^\infty]$ is an injective $A$-module (Stacks, Lemma 47.3.9, Tag 08XW).
- Prove that for a finitely generated ideal $I$ of a ring $A$ and an object $K$ of $D(A)$, $R^q\Gamma_I(K) = \operatorname{colim}_n \operatorname{Ext}^q_A(A/I^n, K)$ for all $q$ (Stacks, Lemma 47.8.2, Tag 0954).
- Prove that if $R\Gamma_I(K) \to K$ is an isomorphism for every $K$ in $D_{I^\infty\text{-torsion}}(A)$, then $R\Gamma_I(K) \to R\Gamma_Z(K)$ is an isomorphism for every $K$ in $D(A)$ (omitted in Stacks, proof of Lemma 47.10.1, Tag 0955).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1(3) and its proof, <https://stacks.math.columbia.edu/tag/0BJD>.
