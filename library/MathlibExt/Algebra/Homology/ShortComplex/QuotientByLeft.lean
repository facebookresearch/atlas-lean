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

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
import MathlibExt.Algebra.Homology.ShortComplex.Exact
import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompNaturality

/-!
# Quotienting a short complex by a common boundary

A map to the first object gives a map to the middle object by composition.
Quotienting by these two maps leaves the third object unchanged. The outgoing
map descends through the middle quotient, and exactness at the middle and
third objects is preserved.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) {B : C} (b : B ⟶ S.X₁)

/-- The quotient complex uses the two original cokernels and the original
outgoing map descended through the middle quotient. -/
@[expose]
def quotientByLeft : ShortComplex C :=
  let T := cokernelCompShortComplex b S.f
  let a := cokernel.desc S.f S.g S.zero
  ShortComplex.mk T.f (T.g ≫ a)
    ((Category.assoc T.f T.g a).symm.trans
      ((congrArg (fun t : T.X₁ ⟶ T.X₃ => t ≫ a) T.zero).trans zero_comp))

/-- The incoming map of the quotient complex is the first map of
`CategoryTheory.cokernelCompShortComplex b S.f`, so the results on that complex apply to it. -/
theorem quotientByLeft_f :
    (quotientByLeft S b).f = (cokernelCompShortComplex b S.f).f :=
  rfl

/-- The quotient map followed by the descended outgoing morphism is the original map. This is
`CategoryTheory.cokernelCompShortComplex_g_π` followed by the map induced on the cokernel of
`S.f`. -/
@[reassoc]
theorem π_quotientByLeft_g :
    cokernel.π (b ≫ S.f) ≫ (quotientByLeft S b).g = S.g :=
  (cokernelCompShortComplex_g_π_assoc b S.f (cokernel.desc S.f S.g S.zero)).trans
    (cokernel.π_desc _ _ _)

/-- The quotient complex is exact whenever the original short complex is exact. -/
theorem exact_quotientByLeft (hS : S.Exact) : (quotientByLeft S b).Exact := by
  let T := cokernelCompShortComplex b S.f
  let Q := quotientByLeft S b
  let a := cokernel.desc S.f S.g S.zero
  let α : T ⟶ Q :=
    { τ₁ := 𝟙 T.X₁
      τ₂ := 𝟙 T.X₂
      τ₃ := a
      comm₁₂ := by
        change 𝟙 T.X₁ ≫ T.f = T.f ≫ 𝟙 T.X₂
        exact (Category.id_comp T.f).trans (Category.comp_id T.f).symm
      comm₂₃ := by
        change 𝟙 T.X₂ ≫ (T.g ≫ a) = T.g ≫ a
        exact Category.id_comp _ }
  let _ : Epi α.τ₁ := inferInstanceAs (Epi (𝟙 T.X₁))
  let _ : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  let _ : Mono α.τ₃ := hS.mono_cokernelDesc
  have hT : T.Exact := cokernelCompShortComplex_exact b S.f
  exact (exact_iff_of_epi_of_isIso_of_mono α).1 hT

/-- If X₂ → X₃ → W, with maps `S.g` and `a`, is exact at X₃, then so is the complex
coker (b ≫ S.f) → X₃ → W with the descended outgoing map. This is a corollary of
`CategoryTheory.ShortComplex.exists_exact_of_iso`. -/
theorem exact_after_quotientByLeft {W : C} (a : S.X₃ ⟶ W)
    (ha : S.g ≫ a = 0) (hE : (ShortComplex.mk S.g a ha).Exact) :
    ∃ h : (quotientByLeft S b).g ≫ a = 0,
      (ShortComplex.mk (quotientByLeft S b).g a h).Exact :=
  exists_exact_of_iso (ShortComplex.mk S.g a ha) hE (cokernel.π (b ≫ S.f)) (Iso.refl S.X₃) (𝟙 W)
    (quotientByLeft S b).g a ((π_quotientByLeft_g S b).trans (Category.comp_id S.g).symm)
    ((Category.id_comp a).trans (Category.comp_id a).symm)

end CategoryTheory.ShortComplex
