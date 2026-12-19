/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RademacherEnfloType

open MathlibExt.Analysis.RademacherEnfloTypeWanted.RademacherEnfloType
open Function MeasureTheory NNReal

-- `ℝ` has Rademacher type `1` with constant `1`, by the triangle inequality; hence the Enflo
-- type `1` constant of `ℝ` is finite, at most `π / √2`.
example : TE ℝ 1 ≤ pi / sqrt 2 := by
  have hR : IsRademacherType ℝ 1 1 := by
    intro n _ x
    simp only [ENNReal.rpow_one, one_mul]
    calc ∫⁻ ε, ‖∑ j, ((ε j : ℤ) : ℝ) • x j‖ₑ ∂rademacherProductDistribution (Fin n)
        ≤ ∫⁻ _, ∑ j, ‖x j‖ₑ ∂rademacherProductDistribution (Fin n) := by
          refine lintegral_mono fun ε ↦ (eNorm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [eNorm_smul, ← ofReal_norm, Real.norm_eq_abs,
            show ((ε j : ℤ) : ℝ) = signReal (ε j) from rfl, abs_signReal, ENNReal.ofReal_one,
            one_mul]
      _ = ∑ j, ‖x j‖ₑ := by simp
  refine (theorem_1_1 ℝ 1 le_rfl one_le_two).2.trans ?_
  calc (pi / sqrt 2 : ENNReal) * TR ℝ 1 ≤ (pi / sqrt 2 : ENNReal) * 1 :=
        mul_le_mul_right (sInf_le hR) _
    _ = _ := mul_one _

-- The comparison needs no completeness: it applies to every real normed space.
example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (h1p : 1 ≤ p)
    (hp2 : p ≤ 2) {C : ENNReal} (hC : C ≠ ⊤) (h : IsRademacherType X C p) :
    IsEnfloType X ((pi / sqrt 2) * C) p :=
  IsRademacherType.isEnfloType X h1p hp2 hC h

-- The discrete derivative of a coordinate in its own direction is that coordinate.
example (ε : Fin 2 → ({-1, 1} : Set ℤ)) :
    D (0 : Fin 2) (fun η ↦ signReal (η 0)) ε = signReal (ε 0) := by
  simp only [D, update_self, signReal_neg]
  ring

-- The discrete derivative of a coordinate in another direction vanishes.
example (ε : Fin 2 → ({-1, 1} : Set ℤ)) :
    D (1 : Fin 2) (fun η ↦ signReal (η 0)) ε = 0 := by
  simp [D]
