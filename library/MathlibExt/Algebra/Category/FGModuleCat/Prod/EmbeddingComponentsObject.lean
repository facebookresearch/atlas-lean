/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.FGModuleCat.Prod.Components
public import MathlibExt.Algebra.Category.FGModuleCat.Prod.Embeddings

/-!
# Finite embedding/component object isomorphisms for `FGModuleCat`

For a product ring `R × S` with idempotents `e = (1, 0)` and `f = (0, 1)`,
every `(R × S)`-module splits into its `e`- and `f`-components. This file
lifts the `ModuleCat` component-after-embedding isomorphisms to
`FGModuleCat`:

* `e`-component after `prodEmbeddingFst` is the original `R`-module,
* `f`-component after `prodEmbeddingFst` is zero,
* `f`-component after `prodEmbeddingSnd` is the original `S`-module,
* `e`-component after `prodEmbeddingSnd` is zero,

via the full-subcategory `isoMk`. The canonical API is the
`ProdIdempotent.*FGIso` family of object isomorphisms used for product
decompositions and exactness downstream; users should use those
isomorphisms with `FGModuleCat.prodEmbeddingFst` /
`FGModuleCat.prodEmbeddingSnd`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ProdIdempotent

variable {R : Type u} {S : Type u} [Ring R] [Ring S]

section FGEmbeddingComponentObjectIsos

/-- `e`-component after `fst` embedding is the original `R`-module.

For `N : FGModuleCat R`, the `e`-component of
`FGModuleCat.prodEmbeddingFst R S N` is isomorphic to `N`. Reuses
`ProdIdempotent.prodEmbeddingFst_eComponentIso` from `ModuleCat` and lifts
via full-subcategory `isoMk`. -/
@[nolint defsWithUnderscore]
noncomputable def prodEmbeddingFst_eComponentFGIso (N : FGModuleCat.{u} R) :
    (eComponentFunctorFG (R := R) (S := S)).obj ((FGModuleCat.prodEmbeddingFst R S).obj N) ≅ N :=
  (ModuleCat.isFG (R := R)).isoMk
    (ProdIdempotent.prodEmbeddingFst_eComponentIso (R := R) (S := S) N.obj)

/-- `f`-component after `fst` embedding is zero (`PUnit`).

For `N : FGModuleCat R`, the `f`-component of
`FGModuleCat.prodEmbeddingFst R S N` is isomorphic to
`FGModuleCat.of S PUnit`. Reuses `prodEmbeddingFst_fComponentZeroIso` and
lifts via `isoMk`. -/
@[nolint defsWithUnderscore]
noncomputable def prodEmbeddingFst_fComponentFGZeroIso (N : FGModuleCat.{u} R) :
    (fComponentFunctorFG (R := R) (S := S)).obj ((FGModuleCat.prodEmbeddingFst R S).obj N) ≅
      FGModuleCat.of S PUnit :=
  (ModuleCat.isFG (R := S)).isoMk
    (ProdIdempotent.prodEmbeddingFst_fComponentZeroIso (R := R) (S := S) N.obj)

/-- `f`-component after `snd` embedding is the original `S`-module.

For `P : FGModuleCat S`, the `f`-component of
`FGModuleCat.prodEmbeddingSnd R S P` is isomorphic to `P`. Reuses
`prodEmbeddingSnd_fComponentIso` and lifts via `isoMk`. -/
@[nolint defsWithUnderscore]
noncomputable def prodEmbeddingSnd_fComponentFGIso (P : FGModuleCat.{u} S) :
    (fComponentFunctorFG (R := R) (S := S)).obj ((FGModuleCat.prodEmbeddingSnd R S).obj P) ≅ P :=
  (ModuleCat.isFG (R := S)).isoMk
    (ProdIdempotent.prodEmbeddingSnd_fComponentIso (R := R) (S := S) P.obj)

/-- `e`-component after `snd` embedding is zero (`PUnit`).

For `P : FGModuleCat S`, the `e`-component of
`FGModuleCat.prodEmbeddingSnd R S P` is isomorphic to
`FGModuleCat.of R PUnit`. Reuses `prodEmbeddingSnd_eComponentZeroIso`
and lifts via `isoMk`. -/
@[nolint defsWithUnderscore]
noncomputable def prodEmbeddingSnd_eComponentFGZeroIso (P : FGModuleCat.{u} S) :
    (eComponentFunctorFG (R := R) (S := S)).obj ((FGModuleCat.prodEmbeddingSnd R S).obj P) ≅
      FGModuleCat.of R PUnit :=
  (ModuleCat.isFG (R := R)).isoMk
    (ProdIdempotent.prodEmbeddingSnd_eComponentZeroIso (R := R) (S := S) P.obj)

end FGEmbeddingComponentObjectIsos

end ProdIdempotent
