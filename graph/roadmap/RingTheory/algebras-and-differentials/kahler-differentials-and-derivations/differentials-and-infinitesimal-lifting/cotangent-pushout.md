# Base change to a derived pushout

Given a commutative ring $R$ and commutative $R$-algebras $A$ and $S$,
what is needed to formulate cotangent base change for a homotopy pushout
$D$ of $A\leftarrow R\to S$ in simplicial commutative rings, without
assuming $D$ discrete?

## Expansion

1. Which model of the span computes a homotopy pushout? What universal
   property and invariance under weak equivalences must it satisfy?
2. Which modules over the varying rings $D_n$, with which compatible
   simplicial operators, should form the coefficient category? Which
   equivalences must be inverted? How would one construct derived
   extension of scalars along $A\to D$ and define a relative cotangent
   object over $S$ in that category?
3. Only after those prerequisites, what comparison could be made between
   the extended cotangent object of $A/R$ and that of $D/S$? What
   conditions on the models would make it natural in the span?
4. Separately, how does $D$ compare with $A\otimes_R S$ on components?
   What calculation, if any, relates the higher homotopy groups of $D$
   to $\operatorname{Tor}_i^R(S,A)$ for $i>0$?

The comparison over a non-discrete algebra and the homotopy-group
calculation are deferred. The tensor and differential comparisons below
concern ordinary rings; they do not supply the module category in step 2.

## Depends on

- [Simplicial commutative algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/salg.md)
- [Cofibrancy for simplicial algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/is-algebra-cofibrant.md)
- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [Tor by deriving a tensor factor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/tor-by-deriving-the-second-tensor-factor/statement.md)
- [Weak equivalences of simplicial algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/algebra-weak-equivalence.md)
- [The algebra of components](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/pi-zero.md)

## Proof depends on

- [The standard simplicial polynomial resolution](standard-polynomial-resolution.md)
- [Differentials with coefficients in a pushout](../extended-differentials-in-an-algebra-pushout/coefficient-pushout-equiv.md)
- [Normalization and the alternating face complex](moore-normalization.md)
- [K-flat and K-injective models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/unbounded-resolution-methods.md)
- [Normalization of the underlying modules over the base](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/normalized-chain.md)

## Sources

- ATLAS, `MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.SAlg`, `AlgebraWeakEquivalence`, `piZero` and `normalizedChain`, for simplicial algebras, components and underlying modules over the base ring.
- ATLAS, `KaehlerDifferential.coefficientPushoutEquiv`, for ordinary algebra pushouts only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CategoryTheory.Tor`, for the ordinary derived tensor bifunctor in the comparison question.
