/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.Polish.SemianalyticProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Tests for the projection theorem -/

open Set MeasureTheory LowerFiber

namespace MathlibExtTest.SemianalyticProjection

private def D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

private lemma measurable_D : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ

-- The projected domain is nonempty but not the whole line.
example : Prod.fst '' D = Ioi 0 := fst_image_prod _ univ_nonempty

-- Every value on a fiber is finite, but the infimum is negative infinity and is not attained.
example :
    let f : D → EReal := fun z ↦ z.val.2
    (∀ x : Prod.fst '' D, value f x = ⊥) ∧ (∀ z, f z ≠ ⊥) ∧
      ∃ h : AnalyticSet (Prod.fst '' D), LowerSemianalytic h (value f) := by
  intro f
  have hf : LowerSemianalytic measurable_D.analyticSet f := fun _ ↦
    (measurable_D.subtype_image
      (measurable_subtype_coe.snd.coe_real_ereal measurableSet_Iio)).analyticSet
  obtain ⟨_, fiber, _, h⟩ := projection D measurable_D.analyticSet f hf
  refine ⟨?_, fun z ↦ EReal.coe_ne_bot z.val.2, h⟩
  rintro ⟨_, ⟨⟨x, y⟩, hx, rfl⟩⟩
  rw [fiber, EReal.eq_bot_iff_forall_lt]
  intro c
  exact iInf_lt_iff.mpr ⟨⟨c - 1, hx.1, trivial⟩,
    EReal.coe_lt_coe_iff.mpr (sub_lt_self c zero_lt_one)⟩

-- Equality at the cutoff must not count toward a strict sublevel.
example : Subtype.val '' {x : Prod.fst '' D | value (fun _ : D ↦ 0) x < 0} = ∅ := by
  have hf : LowerSemianalytic measurable_D.analyticSet (fun _ ↦ 0) := by
    intro c
    by_cases h : (0 : EReal) < c
    · simpa [h] using measurable_D.analyticSet
    · simpa [h] using analyticSet_empty
  simpa using (projection D measurable_D.analyticSet _ hf).2.2.1 0

-- A fiber on which all values are positive infinity still has an extended-real infimum.
example (x : Prod.fst '' D) : value (fun _ : D ↦ ⊤) x = ⊤ := by
  have hf : LowerSemianalytic measurable_D.analyticSet (fun _ ↦ ⊤) := by
    intro c
    simpa using (analyticSet_empty (α := ℝ × ℝ))
  obtain ⟨ne, fiber, _⟩ := projection D measurable_D.analyticSet _ hf
  have := ne x
  rw [fiber, iInf_const]

end MathlibExtTest.SemianalyticProjection
