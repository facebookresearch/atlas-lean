/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-! # Pushout-square additivity in Waldhausen K₀ -/

public section

open CategoryTheory Limits ZeroObject

namespace WaldhausenKTheory

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [WaldhausenCategoryWithoutGluing C]

/-- For a pushout of a cofibration `i : A ⟶ B` along `f : A ⟶ A'`,
`[P] + [A] = [B] + [A']` in `K₀`. The new cofibration is the actual leg
`j : A' ⟶ P`. Pasting its cofiber square onto the pushout gives a cofiber
square for `i`, so the two cofibers are isomorphic by the comparison of
pushout cocones. -/
lemma K0.mk_add_mk_eq_of_isPushout {A A' B P : C} {f : A ⟶ A'} {i : A ⟶ B}
    {j : A' ⟶ P} {b : B ⟶ P} (h : IsPushout f i j b) (hi : IsCofibration i) :
    (K0.mk P : K0 C) + K0.mk A = K0.mk B + K0.mk A' := by
  have hj : IsCofibration j := MorphismProperty.IsStableUnderCobaseChange.of_isPushout h hi
  obtain ⟨Q, q, hiq⟩ := exists_cofiberSequence_of_cofibration i hi
  obtain ⟨Q', q', hjq'⟩ := exists_cofiberSequence_of_cofibration j hj
  have hB : (K0.mk B : K0 C) = K0.mk A + K0.mk Q := K0.mk_eq_of_cofibrationSequence hiq
  have hP : (K0.mk P : K0 C) = K0.mk A' + K0.mk Q' := K0.mk_eq_of_cofibrationSequence hjq'
  obtain ⟨_, z, _, hQ⟩ := hiq
  obtain ⟨_, z', u', hQ'⟩ := hjq'
  have hOuter : IsPushout z i u' (b ≫ q') := by
    have hz : f ≫ z' = z := (isZero_zero C).eq_of_tgt _ _
    simpa only [hz] using (h.flip.paste_vert hQ'.flip).flip
  have hQeq : (K0.mk Q : K0 C) = K0.mk Q' := K0.mk_eq_of_iso (hQ.isoIsPushout _ _ hOuter)
  rw [hP, hB, hQeq]
  ac_rfl

end WaldhausenKTheory
