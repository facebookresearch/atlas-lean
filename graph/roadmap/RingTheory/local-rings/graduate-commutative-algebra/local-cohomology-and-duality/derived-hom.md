# Derived Hom

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Write $D(R)$ for the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) of [$R$-modules](../../../../Algebra/modules/module.md) and $D(R)^{\mathrm{opp}}$
for its opposite category. *Derived Hom* is the internal Hom functor

$$
D(R)^{\mathrm{opp}} \times D(R) \longrightarrow D(R),
\qquad (K,L) \longmapsto R\operatorname{Hom}_R(K,L),
$$

characterized by the formula

$$
\operatorname{Hom}_{D(R)}\bigl(K,R\operatorname{Hom}_R(L,M)\bigr)
=
\operatorname{Hom}_{D(R)}\bigl(K\otimes_R^{\mathbf L}L,M\bigr)
$$

for all objects $K,L,M$ of $D(R)$. Here $K\otimes_R^{\mathbf L}L$ is the derived tensor product.

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)

## Expansion

- Define the derived tensor product $K\otimes_R^{\mathbf L}L$ of objects of $D(R)$ (used without definition in Stacks Section 15.73).
- Define Hom complexes of complexes of $R$-modules (Stacks Section 15.73).
- Define K-injective complexes (Stacks, Tag 070H).
- Prove that every object of $D(R)$ is represented by a K-injective complex (used in Stacks Section 15.73).
- Prove that $R\operatorname{Hom}_R(L,M)$, computed as the Hom complex from a complex representing $L$ to a K-injective complex representing $M$, satisfies the formula above and that $H^n(R\operatorname{Hom}_R(L,M)) = \operatorname{Hom}_{D(R)}(L,M[n])$, independently of the choices (Stacks Section 15.73).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.73 (Derived hom), opening
  paragraph, <https://stacks.math.columbia.edu>.
