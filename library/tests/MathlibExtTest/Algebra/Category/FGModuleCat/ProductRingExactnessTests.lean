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

import MathlibExt.Algebra.Category.FGModuleCat.Prod.ComponentsExact
import MathlibExt.Algebra.Category.FGModuleCat.Prod.DecompositionBiproduct
import MathlibExt.Algebra.Category.FGModuleCat.Prod.EmbeddingComponentsObject

/-!
# Product-ring exactness and biproduct decomposition

The components of a finite product-ring module preserve the exact structure
for noetherian factors. The regular module over ℤ × ℤ decomposes as the
biproduct of its embedded components.
-/

open CategoryTheory Limits

universe u

namespace MathlibExtTest.FGModuleCat.ProductRingExactnessTests

section OriginalExamples

variable {R S : Type u} [CommRing R] [CommRing S]

-- Product components: object and map formulas.
example (X : FGModuleCat.{u} (R × S)) :
    ((ProdIdempotent.eComponentFunctorFG (R := R) (S := S)).obj X).obj =
      ProdIdempotent.eSubmoduleAsModuleCat (R := R) (S := S) X.obj :=
  ProdIdempotent.eComponentFunctorFG_obj_obj X

example {X Y : FGModuleCat.{u} (R × S)} (g : X ⟶ Y) :
    ((ProdIdempotent.fComponentFunctorFG (R := R) (S := S)).map g).hom =
      (ProdIdempotent.fComponentFunctor (R := R) (S := S)).map g.hom :=
  ProdIdempotent.fComponentFunctorFG_map_hom g

-- Product embeddings: underlying object and pointwise map formulas.
example (M : FGModuleCat.{u} R) :
    ((FGModuleCat.prodEmbeddingFst R S).obj M).obj =
      (ModuleCat.prodEmbeddingFst R S).obj M.obj :=
  FGModuleCat.prodEmbeddingFst_obj_obj (R := R) (S := S) M

example {M N : FGModuleCat.{u} S} (g : M ⟶ N) (x : M) :
    (FGModuleCat.prodEmbeddingSnd R S).map g x = g x :=
  FGModuleCat.prodEmbeddingSnd_map_apply (R := R) (S := S) g x

-- Embedding/component round trips.
noncomputable example (N : FGModuleCat.{u} R) :
    (ProdIdempotent.eComponentFunctorFG (R := R) (S := S)).obj
        ((FGModuleCat.prodEmbeddingFst R S).obj N) ≅ N :=
  ProdIdempotent.prodEmbeddingFst_eComponentFGIso N

noncomputable example (P : FGModuleCat.{u} S) :
    (ProdIdempotent.fComponentFunctorFG (R := R) (S := S)).obj
        ((FGModuleCat.prodEmbeddingSnd R S).obj P) ≅ P :=
  ProdIdempotent.prodEmbeddingSnd_fComponentFGIso P

noncomputable example (N : FGModuleCat.{u} R) :
    (ProdIdempotent.fComponentFunctorFG (R := R) (S := S)).obj
        ((FGModuleCat.prodEmbeddingFst R S).obj N) ≅ FGModuleCat.of S PUnit :=
  ProdIdempotent.prodEmbeddingFst_fComponentFGZeroIso N

end OriginalExamples

section Exactness

variable {R S : Type u} [Ring R] [Ring S] [IsNoetherianRing R] [IsNoetherianRing S]

example :
    (ProdIdempotent.eComponentFunctorFG (R := R) (S := S) :
      FGModuleCat.{u} (R × S) ⥤ FGModuleCat.{u} R).IsExact :=
  ProdIdempotent.eComponentFunctorFG_isExact

example :
    (ProdIdempotent.fComponentFunctorFG (R := R) (S := S) :
      FGModuleCat.{u} (R × S) ⥤ FGModuleCat.{u} S).IsExact :=
  ProdIdempotent.fComponentFunctorFG_isExact

end Exactness

private noncomputable def regular : FGModuleCat.{0} (ℤ × ℤ) :=
  FGModuleCat.of (ℤ × ℤ) (ℤ × ℤ)

noncomputable example :
    regular ≅
      ((FGModuleCat.prodEmbeddingFst ℤ ℤ).obj (ProdIdempotent.eComponentFunctorFG.obj regular) ⊞
        (FGModuleCat.prodEmbeddingSnd ℤ ℤ).obj (ProdIdempotent.fComponentFunctorFG.obj regular)) :=
  FGModuleCat.Prod.decompositionIsoBiprod regular

end MathlibExtTest.FGModuleCat.ProductRingExactnessTests
