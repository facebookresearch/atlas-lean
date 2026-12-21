/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowGoodTruncation
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# The actual retained homology of functorially truncated opposite rows

The transported row inclusion unops to the native good cochain truncation
projection. The native retained-degree quasi-isomorphism therefore gives
an isomorphism of homology functors, natural in every original row map.
The comparison is the homology map of the original row inclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The transported opposite-row inclusion is the original cochain truncation projection. -/
lemma rowGoodTruncGEInclusion_unop (n : ℤ) (K : ChainComplex Cᵒᵖ ℤ) :
    (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
        ((rowGoodTruncGEInclusion (C := C) n).app K).op = K.unop.πTruncGE n := by
  apply HomologicalComplex.hom_ext
  intro j
  simp [rowGoodTruncGEInclusion, rowGoodTruncGEFunctor]

/-- The actual opposite-row inclusion preserves homology in every retained degree. -/
lemma rowGoodTruncGEInclusion_quasiIsoAt (n j : ℤ) (hj : n ≤ j)
    (K : ChainComplex Cᵒᵖ ℤ) :
    QuasiIsoAt ((rowGoodTruncGEInclusion (C := C) n).app K) j := by
  apply (HomologicalComplex.quasiIsoAt_unopFunctor_map_iff
    ((rowGoodTruncGEInclusion (C := C) n).app K) j).1
  rw [rowGoodTruncGEInclusion_unop]
  exact CochainComplex.quasiIsoAt_πTruncGE K.unop n j hj

/-- Retained homology of the original row functor is naturally isomorphic. -/
def rowGoodTruncGEHomologyIso (n j : ℤ) (hj : n ≤ j) :
    rowGoodTruncGEFunctor (C := C) n ⋙
        HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.down ℤ) j ≅
      HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.down ℤ) j := by
  let H := HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.down ℤ) j
  let τ := whiskerRight (rowGoodTruncGEInclusion (C := C) n) H
  letI : ∀ K, IsIso (τ.app K) := by
    intro K
    letI := rowGoodTruncGEInclusion_quasiIsoAt n j hj K
    exact inferInstanceAs (IsIso (homologyMap
      ((rowGoodTruncGEInclusion (C := C) n).app K) j))
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ ≪≫ H.leftUnitor

/-- The retained homology chart is the native map of the actual row inclusion. -/
lemma rowGoodTruncGEHomologyIso_hom (n j : ℤ) (hj : n ≤ j) (K : ChainComplex Cᵒᵖ ℤ) :
    (rowGoodTruncGEHomologyIso (C := C) n j hj).hom.app K =
      homologyMap ((rowGoodTruncGEInclusion (C := C) n).app K) j := by
  simp [rowGoodTruncGEHomologyIso]

end HomologicalComplex₂
