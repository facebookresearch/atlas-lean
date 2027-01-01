# Comparison of polynomial cotangent models

For a commutative ring map $R\to A$ and an augmented simplicial polynomial
resolution $P\to A$, write $Y_n(P)=A\otimes_{P_n}\Omega_{P_n/R}$ and
$C(P)$ for the alternating face complex of $Y(P)$, with $Y_n(P)$ in
cochain degree $-n$. How can the images of these complexes in the derived
category $D(A)$ of $A$-modules be compared for two resolutions?

## Expansion

1. Given a standard free resolution $F\to A$, under what hypotheses can
   one construct maps $u:F\to P$ of simplicial $R$-algebras over $A$
   and homotopies between choices? Which hypotheses belong to the source
   and which to the target?
2. How does $1\otimes dx\mapsto 1\otimes d(u_n x)$ on $x\in F_n$ interact
   with all simplicial operators and with a homotopy over $A$? When is
   the resulting map $C(F)\to C(P)$ a quasi-isomorphism?
3. How do Moore normalization and reindexing transport the comparison?
   Can the comparisons through $F$ be made independent of choices and
   compatible for three resolutions, giving a single object $L_{A/R}$?

## Depends on

- [The standard simplicial polynomial resolution](standard-polynomial-resolution.md)
- [Polynomial resolution data](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/polynomial-resolution.md)
- [Kähler differentials and the universal derivation](module-of-kahler-differentials.md)
- [The simplicial module of differentials with coefficients](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-simplicial-module.md)
- [The resolution cotangent complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)
- [Cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [The derived object of a chosen resolution](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/affine-derived.md)
- [The derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Homotopy equivalence of complexes](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Normalization and the alternating face complex](moore-normalization.md)
- [The cochain complex of a polynomial resolution](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/affine-complex.md)

## Proof depends on

- [The cotangent functor on augmented algebras](../../../../Algebra/not-yet-classified/cotangent/cotangent-functor.md)
- [Simplicial operators on pure differentials](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-map-d.md)
- [Maps determined by pure differentials](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-term-hom-ext.md)
- [Terms of the affine complex](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/affine-degree-iso.md)
- [Cofibrancy for simplicial algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/is-algebra-cofibrant.md)
- [Trivial fibrations of simplicial algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/is-algebra-trivial-fibration.md)
- [From semisimplicial homotopy to chain homotopy](../../../../Topology/not-yet-classified/homotopy/to-chain-homotopy.md)
- [Quasi-isomorphisms before and after normalization](../../../../Topology/not-yet-classified/quasi-iso/quasi-iso-normalized-map-iff-alternating.md)

## Sources

- ATLAS, `CommAlgCat.resolutionCotangentSimplicialModule` and `CommAlgCat.resolutionCotangentComplex`, for the coefficients and grading.
- ATLAS, `MathlibExt.AlgebraicGeometry.GeometricCotangentComplex.affineDerived`, for the object of a fixed resolution, not its independence.
