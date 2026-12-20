# The standard simplicial polynomial resolution

Let $R\to A$ be a map of commutative rings. For a commutative $R$-algebra $B$, let
$G(B)=R[X_b\mid b\in B]$ be the free polynomial algebra on its underlying
set. How does the augmented bar construction with terms $G^{n+1}(A)$
compare with the requirements for a simplicial polynomial resolution of $A$?

## Expansion

1. What are the two faces from $G^2(A)$ to $G(A)$ and the degeneracy in
   the reverse direction on polynomial generators? How do the counit and
   comultiplication insertions give the higher operators?
2. How can one check surjectivity of each augmentation and the
   quasi-isomorphism to the constant simplicial $R$-module on $A$ separately?
3. What contraction is available after forgetting to sets, and what
   comparison with normalized module homology would justify using it?
   Which steps, if any, require a contraction by algebra maps?

## Depends on

- [The polynomial free–forgetful adjunction](../../../../Algebra/not-yet-classified/free/free-forget-adjunction.md)
- [The augmented bar construction of a comonad](../../../../CategoryTheory/monads/comonads-and-cobar-constructions/simplicial-bar-resolutions-of-a-comonad/resolution-augmented.md)
- [Polynomial resolution data](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/polynomial-resolution.md)
- [Simplicial commutative algebras](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/salg.md)

## Proof depends on

- [The augmentation in degree zero](../../../../CategoryTheory/monads/comonads-and-cobar-constructions/simplicial-bar-resolutions-of-a-comonad/resolution-augmented-hom-zero.md)
- [Extra degeneracies of augmented simplicial data](../../../../Topology/simplicial-homotopy-theory/extra-degeneracy.md)
- [Normalization and the alternating face complex](moore-normalization.md)
- [Faces of the bar construction](../../../../CategoryTheory/monads/comonads-and-cobar-constructions/simplicial-bar-resolutions-of-a-comonad/resolution-bar-obj-iso-hom-face.md)
- [Degeneracies of the bar construction](../../../../CategoryTheory/monads/comonads-and-cobar-constructions/simplicial-bar-resolutions-of-a-comonad/resolution-bar-obj-iso-hom-degeneracy.md)
- [The counit on a polynomial generator](../../../../Algebra/not-yet-classified/free/free-counit-app-x.md)
- [Quasi-isomorphisms before and after normalization](../../../../Topology/not-yet-classified/quasi-iso/quasi-iso-normalized-map-iff-alternating.md)
- [Normalization of the underlying modules over the base](../../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/simplicial-algebra-geometry/normalized-chain.md)

## Sources

- ATLAS, `CommAlgCat.freeForgetAdjunction` and `CommAlgCat.freeCounit_app_X`, for the free functor and evaluation.
- ATLAS, `CategoryTheory.Comonad.resolutionAugmented` and `MathlibExt.AlgebraicGeometry.GeometricCotangentComplex.PolynomialResolution`, for the bar construction and the conditions to check, respectively.
