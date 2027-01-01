# Cotangent homology and derived derivations with coefficients

Let $R\to A$ be a commutative ring map, $M$ an $A$-module and $P\to A$
a simplicial polynomial resolution. How can the cotangent model $C(P)$,
with $A\otimes_{P_n}\Omega_{P_n/R}$ in degree $-n$, be used to compute
homology with coefficients and derived derivations?

## Expansion

1. For $i\ge 0$, can the homology in degree $i$ of the alternating face
   complex of $\Omega_{P_\bullet/R}\otimes_{P_\bullet}M$ be identified with
   $D_i(A/R;M)=H^{-i}(L_{A/R}\otimes_A^{\mathbf L}M)$? Which input must
   be replaced before computing the tensor product?
2. With $P_n$ acting on $M$ via $P_n\to A$, how do the termwise
   derivations $\operatorname{Der}_R(P_n,M)$ and alternating cofaces
   compare with $\mathbf R\operatorname{Hom}_A(L_{A/R},M)$? Which signs
   relate the coface differential to the Hom-complex differential?
3. Writing $\operatorname{Ext}^i_A(L_{A/R},M)$ for the derived morphisms
   $\operatorname{Hom}_{D(A)}(L_{A/R},M[i])$, how would the comparison
   identify cohomology in degree $i$ with this group? In degree zero
   does it recover $\operatorname{Der}_R(A,M)$ through the augmentation?
   How do changes of coefficients and resolutions act?

## Depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [Relative derivations](derivations-and-square-zero-lifts/relative-derivation.md)
- [The augmentation on zeroth cotangent homology](cotangent-augmentation.md)

## Proof depends on

- [A basis of polynomial differentials](../k-hler-differentials/basis-of-polynomial-differentials.md)
- [K-flat and K-injective models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/unbounded-resolution-methods.md)
- [The K-projective condition](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/homotopically-projective-complexes/the-k-projective-condition.md)
- [Linear maps from an augmented cotangent module](../../../../Algebra/not-yet-classified/cotangent/cotangent-hom-equiv-derivation.md)
- [The Hom-complex comparison for projective resolutions](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)

## Sources

- ATLAS, `CommAlgCat.cotangentHomEquivDerivation`, for maps out of each augmented cotangent module.
- ATLAS, `CategoryTheory.ProjectiveResolution.linearYonedaHomologyIsoExt`, for the projective-resolution case only.
