/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FunctorCategory.IndexRetractCoverageCoefficientReflection

/-!
# Native isomorphism reflection through actual index retract coverage

If every original j:J is an actual retract of some L(k), a natural
transformation component at j is a native retract of its covered component.
Isomorphisms are natively stable under retracts, so the covered component
criterion detects actual natural-transformation isomorphisms. No global
faithfulness or object-surjectivity assumption is needed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory

universe uK vK uJ vJ uD vD

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ D} (a : F ⟶ G)

include cover

/-- **Actual index-object retract coverage detects invertibility of natural coefficients.**
For L,cover,F,G,a, the natural transformation is invertible if all a_Lk
are invertible. For each j, native retractArrowApp of its actual index
retract gives a_j as a retract of a_Lk. Native isomorphism stability and
componentwise natural-transformation invertibility prove the conclusion.

Source: derived here.
-/
theorem natTrans_isIso_of_retract_covered_components
    (h : ∀ k : K, IsIso (a.app (L.obj k))) : IsIso a := by
  apply (NatTrans.isIso_iff_isIso_app a).mpr
  intro j
  obtain ⟨k, ⟨r⟩⟩ := cover j
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
    (a.retractArrowApp r) (h k)

end CategoryTheory
