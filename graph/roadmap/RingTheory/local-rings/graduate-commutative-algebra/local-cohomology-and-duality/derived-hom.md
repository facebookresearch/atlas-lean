# Derived Hom

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Write $D(R)$ for the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) of [$R$-modules](../../../../Algebra/modules/module.md) and $D(R)^{\mathrm{opp}}$
for its opposite category. *Derived Hom* is the internal Hom [functor](../../../../CategoryTheory/categories-and-functors/functor.md)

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

for all objects $K,L,M$ of $D(R)$. Here $K\otimes_R^{\mathbf L}L$ is the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md).

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Expansion

- Define a complex $I^\bullet$ of $R$-modules to be *K-injective* if every morphism of complexes, up to homotopy, from an acyclic complex to $I^\bullet$ is zero: $\operatorname{Hom}_{K(R)}(X^\bullet,I^\bullet)=0$ for every complex $X^\bullet$ of $R$-modules with zero cohomology (The Stacks project authors, 2026, Tag 070H).
- Prove that every object of $D(R)$ is represented by a K-injective complex (used without proof in The Stacks project authors, 2026, Tag 0A5W, opening paragraph).

## Sources

- The Stacks Project, read 16 December 2026, <https://stacks.math.columbia.edu>: Tag 0A5W (Section 15.75, Derived hom), opening paragraph, <https://stacks.math.columbia.edu/tag/0A5W>; Tag 070H (Definition 13.31.1), <https://stacks.math.columbia.edu/tag/070H>.
