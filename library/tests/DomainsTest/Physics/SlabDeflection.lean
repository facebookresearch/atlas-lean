/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.SlabDeflection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Solutions of the two charge-deflection models

For unit charge, mass and speed, the examples cover a nonzero screen reading, a vanishing
field, and a magnetic orbit in the plane of the last two coordinates.
-/

open Set Matrix Real ChargeDeflection

noncomputable section

private def slabOrdinate (t : ℝ) := if t ≤ 1 then t ^ 2 else 2 * t - 1

private lemma slabOrdinate_deriv (t : ℝ) : HasDerivAt slabOrdinate (2 * min t 1) t := by
  have left (s : ℝ) (hs : s ≤ 1) : HasDerivWithinAt slabOrdinate (2 * min s 1) (Iic 1) s := by
    rw [min_eq_left hs]
    have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    exact hd.hasDerivWithinAt.congr_of_mem (fun r hr => ite_eq_left hr) hs
  have right (s : ℝ) (hs : 1 ≤ s) : HasDerivWithinAt slabOrdinate (2 * min s 1) (Ici 1) s := by
    rw [min_eq_right hs]
    refine (((hasDerivAt_id s).const_mul 2).sub_const 1).hasDerivWithinAt.congr_of_mem ?_ hs
    intro r hr
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with rfl | hr
    · norm_num [slabOrdinate]
    · exact ite_eq_right hr.not_ge
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · exact (left t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · exact ((left 1 le_rfl).union (right 1 le_rfl)).hasDerivAt (by simp)
  · exact (right t ht.le).hasDerivAt (Ici_mem_nhds ht)

-- Exit and screen lie at longitudinal coordinates 1 and 2 respectively.
example : ∃ x u, IsElectricSlabMotion 1 1 1 1 2 x u ∧
    x 1 = ![1, 1, 0] ∧ x 2 = ![2, 3, 0] ∧ x 2 1 ≠ 0 := by
  refine ⟨fun t => ![t, slabOrdinate t, 0], fun t => ![1, 2 * min t 1, 0],
    ⟨by simp [slabOrdinate], by norm_num, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id t
    · exact slabOrdinate_deriv t
    · exact hasDerivAt_const t 0
  · intro t ht
    have hm : min t 1 ∈ Icc 0 t := ⟨le_min ht zero_le_one, min_le_left ..⟩
    have impulse : (∫ s in (0 : ℝ)..t, if s ∈ Icc 0 1 then (1 : ℝ) * 2 else 0) =
        2 * min t 1 := by
      calc
        _ = ∫ s in (0 : ℝ)..t, indicator {r | r ≤ min t 1} (fun _ => (2 : ℝ)) s := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht]
          intro s hs
          simp [indicator, hs.1, hs.2]
        _ = ∫ _ in (0 : ℝ)..min t 1, (2 : ℝ) := intervalIntegral.integral_indicator hm
        _ = _ := by rw [intervalIntegral.integral_const]; simp [mul_comm]
    ext i
    fin_cases i <;> norm_num
    simpa using impulse.symm
  all_goals norm_num [slabOrdinate]

example : IsElectricSlabMotion 1 1 1 1 0 (fun t => ![t, 0, 0]) (fun _ => ![1, 0, 0]) := by
  refine ⟨by simp, rfl, ?_, by simp⟩
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id t
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0

example : IsTransverseMagneticMotion 1 1 1 1 ![1, 0, 0]
    (fun t => ![0, sin t, cos t]) (fun t => ![0, cos t, -sin t]) := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_succ], by simp [dotProduct, Fin.sum_univ_succ],
    by simp [dotProduct, Fin.sum_univ_succ], ?_, ?_⟩
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const t 0
    · exact Real.hasDerivAt_sin t
    · exact Real.hasDerivAt_cos t
  · intro t _
    simp only [one_smul]
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [cross_apply] using hasDerivAt_const t (0 : ℝ)
    · simpa [cross_apply] using Real.hasDerivAt_cos t
    · simp [cross_apply]
      exact (Real.hasDerivAt_sin t).neg
