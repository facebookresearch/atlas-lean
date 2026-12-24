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

public import MathlibExt.Algebra.Category.FGModuleCat.Prod.DecompositionProduct
public import MathlibExt.Algebra.Category.FGModuleCat.Prod.Embeddings
public import MathlibExt.Algebra.Category.ModuleCat.Prod.Decomposition
public import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-! # Biproduct decomposition for `FGModuleCat (R × S)`

For `X : FGModuleCat (R × S)` we upgrade the explicit product decomposition
to a biproduct decomposition in `FGModuleCat`. Binary biproducts for
`FGModuleCat T` for any ring `T` arise from binary coproducts via
`HasBinaryBiproducts.of_hasBinaryCoproducts`. The iso chain passes through
`ModuleCat` biproducts, colimit comparison via `HasColimit.isoOfNatIso`,
and preservation by `forget₂`, yielding `X ≅ EFG X ⊞ FFG X`. The bridge
abbreviations `EMod`/`FMod` in `ModuleCat` and `EFG`/`FFG` in `FGModuleCat`
are public embedded components via `prodEmbeddingFst`/`prodEmbeddingSnd`.
The public `FGModuleCat.Prod` wrappers expose the same iso using canonical
`prodEmbeddingFst`/`prodEmbeddingSnd`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

/-- `FGModuleCat T` has binary biproducts for any ring `T`; they are obtained
from binary coproducts in this preadditive category. -/
noncomputable instance instHasBinaryBiproductsFGModuleCat {T : Type u} [Ring T] :
    HasBinaryBiproducts (FGModuleCat.{u} T) :=
  HasBinaryBiproducts.of_hasBinaryCoproducts

namespace ProdIdempotent

variable {R S : Type u} [Ring R] [Ring S]

section BiproductBridge

variable (X : FGModuleCat.{u} (R × S))

/-- The `e`-component of `X` in `ModuleCat (R × S)` obtained by embedding
`eSubmoduleAsModuleCat X` via `ModuleCat.prodEmbeddingFst R S`. -/
noncomputable abbrev EMod : ModuleCat.{u} (R × S) :=
  (ModuleCat.prodEmbeddingFst R S).obj
    (eSubmoduleAsModuleCat (R := R) (S := S) X.obj)

/-- The `f`-component of `X` in `ModuleCat (R × S)` obtained by embedding
`fSubmoduleAsModuleCat X` via `ModuleCat.prodEmbeddingSnd R S`. -/
noncomputable abbrev FMod : ModuleCat.{u} (R × S) :=
  (ModuleCat.prodEmbeddingSnd R S).obj
    (fSubmoduleAsModuleCat (R := R) (S := S) X.obj)

/-- The `e`-component of `X` in `FGModuleCat (R × S)` obtained by embedding
`eComponentFunctorFG.obj X` via `FGModuleCat.prodEmbeddingFst R S`. -/
noncomputable abbrev EFG : FGModuleCat.{u} (R × S) :=
  (FGModuleCat.prodEmbeddingFst R S).obj
    (eComponentFunctorFG (R := R) (S := S).obj X)

/-- The `f`-component of `X` in `FGModuleCat (R × S)` obtained by embedding
`fComponentFunctorFG.obj X` via `FGModuleCat.prodEmbeddingSnd R S`. -/
noncomputable abbrev FFG : FGModuleCat.{u} (R × S) :=
  (FGModuleCat.prodEmbeddingSnd R S).obj
    (fComponentFunctorFG (R := R) (S := S).obj X)

/-- Iso from the explicit product `ModuleCat` object to the `ModuleCat`
biproduct of its embedded `e`/`f` submodules. -/
noncomputable def explicitProdModuleCatIsoBiprodMod :
    explicitProdModuleCat (R := R) (S := S) X ≅ (EMod X ⊞ FMod X) :=
  (prodToBiprodIso R S X.obj).trans
    (biprod.mapIso
      (eSubmoduleIsoEmbeddingFst (M := X.obj))
      (fSubmoduleIsoEmbeddingSnd (M := X.obj)))

/-- Iso identifying the `ModuleCat` biproduct with the colimit of the pair
diagram `EMod X , FMod X`. -/
noncomputable def biprodModIsoColimitPair :
    (EMod X ⊞ FMod X) ≅
      (colimit.cocone (pair (EMod X) (FMod X))).pt :=
  IsColimit.coconePointUniqueUpToIso
    (BinaryBiproduct.isColimit (EMod X) (FMod X))
    (colimit.isColimit (pair (EMod X) (FMod X)))

/-- Refl natural iso between the `ModuleCat` pair and the `FGModuleCat`
embedded pair after forgetting. -/
noncomputable def diagramIso :
    pair (EMod X) (FMod X) ≅
      pair (EFG X) (FFG X) ⋙
        forget₂ (FGModuleCat.{u} (R × S)) (ModuleCat.{u} (R × S)) :=
  Discrete.natIso fun j =>
    match j with
    | ⟨.left⟩ => Iso.refl _
    | ⟨.right⟩ => Iso.refl _

/-- Iso of colimit points induced by `diagramIso`. -/
noncomputable def colimitPairIsoColimitComp :
    (colimit.cocone (pair (EMod X) (FMod X))).pt ≅
      (colimit.cocone
        (pair (EFG X) (FFG X) ⋙
          forget₂ (FGModuleCat.{u} (R × S)) (ModuleCat.{u} (R × S)))).pt :=
  HasColimit.isoOfNatIso (diagramIso X)

/-- Iso from the colimit of the composed pair to the underlying object of
`EFG X ⊞ FFG X`, via preservation of biproduct colimits by `forget₂`. -/
noncomputable def colimitCompIsoFGObj :
    (colimit.cocone
        (pair (EFG X) (FFG X) ⋙
          forget₂ (FGModuleCat.{u} (R × S)) (ModuleCat.{u} (R × S)))).pt ≅
      (EFG X ⊞ FFG X : FGModuleCat.{u} (R × S)).obj :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit
      (pair (EFG X) (FFG X) ⋙
        forget₂ (FGModuleCat.{u} (R × S)) (ModuleCat.{u} (R × S))))
    (isColimitOfPreserves
      (forget₂ (FGModuleCat.{u} (R × S)) (ModuleCat.{u} (R × S)))
      (BinaryBiproduct.isColimit (EFG X) (FFG X)))

/-- Iso from the explicit product `ModuleCat` object to the underlying object
of `EFG X ⊞ FFG X`, chaining the biproduct/colimit comparisons. -/
noncomputable def explicitProdModuleCatIsoFGObj :
    explicitProdModuleCat (R := R) (S := S) X ≅
      (EFG X ⊞ FFG X : FGModuleCat.{u} (R × S)).obj :=
  (explicitProdModuleCatIsoBiprodMod X).trans
    ((biprodModIsoColimitPair X).trans
      ((colimitPairIsoColimitComp X).trans (colimitCompIsoFGObj X)))

/-- Lift of `explicitProdModuleCatIsoFGObj` to `FGModuleCat` via `isFG.isoMk`. -/
noncomputable def explicitProdFGModuleIsoBiprodEmbedding :
    explicitProdFGModule (R := R) (S := S) X ≅ (EFG X ⊞ FFG X) :=
  (ModuleCat.isFG (R := R × S)).isoMk
    (explicitProdModuleCatIsoFGObj X)

/-- Biproduct decomposition `X ≅ EFG X ⊞ FFG X` in `FGModuleCat (R × S)`. -/
noncomputable def fgDecompositionIsoBiprod :
    X ≅ (EFG X ⊞ FFG X) :=
  (explicitProdIsoFG (R := R) (S := S) X).trans
    (explicitProdFGModuleIsoBiprodEmbedding X)

end BiproductBridge

end ProdIdempotent

namespace FGModuleCat.Prod

variable {R S : Type u} [Ring R] [Ring S]

/-- Iso from the explicit product `FGModuleCat` object to the biproduct of its
canonical `prodEmbeddingFst`/`prodEmbeddingSnd` components. -/
noncomputable def explicitProdIsoBiprod
    (X : FGModuleCat.{u} (R × S)) :
    ProdIdempotent.explicitProdFGModule (R := R) (S := S) X ≅
      ((FGModuleCat.prodEmbeddingFst R S).obj
        (ProdIdempotent.eComponentFunctorFG.obj X) ⊞
        (FGModuleCat.prodEmbeddingSnd R S).obj
          (ProdIdempotent.fComponentFunctorFG.obj X)) :=
  ProdIdempotent.explicitProdFGModuleIsoBiprodEmbedding X

/-- Decomposition `X ≅ prodEmbeddingFst R S (eComp) ⊞ prodEmbeddingSnd R S (fComp)`
in `FGModuleCat (R × S)`. -/
noncomputable def decompositionIsoBiprod
    (X : FGModuleCat.{u} (R × S)) :
    X ≅
      ((FGModuleCat.prodEmbeddingFst R S).obj
        (ProdIdempotent.eComponentFunctorFG.obj X) ⊞
        (FGModuleCat.prodEmbeddingSnd R S).obj
          (ProdIdempotent.fComponentFunctorFG.obj X)) :=
  ProdIdempotent.fgDecompositionIsoBiprod X

end FGModuleCat.Prod
