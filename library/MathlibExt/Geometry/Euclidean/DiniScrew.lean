/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The Dini screw parametrization -/

open Real Set

noncomputable section

namespace DiniScrew

/-- The open parameter strip `ℝ × (0, π / 2)` of the Dini sheet. -/
public abbrev strip : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 (π / 2)

/-- The Dini screw parametrization with positive real parameter `a` sends `(u, v)` with
`0 < v < π / 2` to the Cartesian triple
`(sin v * cos u, sin v * sin u, a * u + cos v + log (tan (v / 2)))`, where `log` is the
natural logarithm. The positivity hypothesis restricts the family, not the coordinate formula.

Source: [F. Paulin, *Introduction topologique à la géométrie* (Université Paris-Saclay,
2025–26 edition, §9.1.5, 2025 final examination, Exercise III (2),
p. 379)][paulin2025geometrie] (not read; unverified). -/
@[expose] public def screw (a : ℝ) (_ha : 0 < a) (p : strip) : ℝ × ℝ × ℝ :=
  (sin p.val.2 * cos p.val.1, sin p.val.2 * sin p.val.1,
    a * p.val.1 + cos p.val.2 + log (tan (p.val.2 / 2)))

/-- The open Dini sheet for `a > 0` is the image of the screw parametrization on `strip`. -/
public abbrev sheet (a : ℝ) (ha : 0 < a) : Set (ℝ × ℝ × ℝ) := range (screw a ha)

/-- For `a > 0`, the parameter strip is open, the logarithm has positive argument, and the
screw map is continuous. Membership in the sheet is equivalent to the coordinate formula for
some real `u, v` with `0 < v < π / 2`. The squared horizontal radius is `sin v ^ 2`.

Derived here from `IsOpen.prod`, `Real.tan_pos_of_pos_of_lt_pi_div_two`,
`Real.continuousOn_tan_Ioo`, `Continuous.log`, `Set.mem_range` and `Real.cos_sq_add_sin_sq`. -/
public theorem rules (a : ℝ) (ha : 0 < a) :
    IsOpen strip ∧ (∀ p : strip, 0 < tan (p.val.2 / 2)) ∧ Continuous (screw a ha) ∧
      (∀ z, z ∈ sheet a ha ↔ ∃ u v : ℝ, 0 < v ∧ v < π / 2 ∧
        z = (sin v * cos u, sin v * sin u, a * u + cos v + log (tan (v / 2)))) ∧
      ∀ p : strip, (screw a ha p).1 ^ 2 + (screw a ha p).2.1 ^ 2 = sin p.val.2 ^ 2 := by
  have angle (p : strip) : p.val.2 / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (half_pos p.property.2.1),
      (half_lt_self p.property.2.1).trans p.property.2.2⟩
  have pos (p : strip) : 0 < tan (p.val.2 / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (half_pos p.property.2.1) (angle p).2
  refine ⟨isOpen_univ.prod isOpen_Ioo, pos, ?_, ?_, ?_⟩
  · have hv : Continuous (fun p : strip => p.val.2 / 2) := continuous_subtype_val.snd.div_const _
    have ht : Continuous (fun p : strip => tan (p.val.2 / 2)) :=
      continuousOn_tan_Ioo.comp_continuous hv angle
    have hl := ht.log fun p => (pos p).ne'
    unfold screw
    fun_prop
  · intro z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val.1, p.val.2, p.property.2.1, p.property.2.2, rfl⟩
    · rintro ⟨u, v, hv, hv', rfl⟩
      exact ⟨⟨(u, v), mem_univ _, hv, hv'⟩, rfl⟩
  · intro p
    dsimp [screw]
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

end DiniScrew
