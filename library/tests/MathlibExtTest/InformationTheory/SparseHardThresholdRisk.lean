/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SparseHardThresholdRisk
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open MeasureTheory ProbabilityTheory
open scoped BigOperators

example (b : ℝ) :
    let P := Measure.pi fun _ : Fin 256 => gaussianReal 0 1
    let θ := fun i : Fin 256 => if i = 0 then b else 0
    let s := Real.sqrt (2 * Real.log 256)
    let est := fun (i : Fin 256) (z : Fin 256 → ℝ) =>
      if s + 1 ≤ |θ i + z i| then θ i + z i else 0
    (∫ z, ∑ i, (est i z - θ i) ^ 2 ∂P) ≤ 44 := by
  classical
  intro P θ s est
  have law (i : Fin 256) :
      HasLaw (fun z : Fin 256 → ℝ => z i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin 256 => gaussianReal 0 1) i).hasLaw
  have off (i : Fin 256) (h : i ∉ ({0} : Finset (Fin 256))) : θ i = 0 := by
    have h' : i ≠ 0 := by simpa using h
    simp [θ, h']
  have h := (InformationTheory.sparse_hard_threshold_risk
    (d := 256) (k := 1) (P := P) (by decide) (by decide) θ {0}
    (by simp) off (fun i z => z i) law).2
  have hlog : Real.log (256 : ℝ) ≤ 8 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h2 ⊢
    linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * Real.log (256 : ℝ) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hs4 : s ≤ 4 := by
    by_contra! hgt
    nlinarith only [mul_pos (sub_pos.mpr hgt) (show 0 < s + 4 by linarith), hs2, hlog]
  have hnum : (s + 2) ^ 2 + 8 ≤ 44 := by
    have hc := pow_le_pow_left₀ (by linarith : 0 ≤ s + 2)
      (by linarith : s + 2 ≤ (6 : ℝ)) 2
    linarith only [hc]
  apply le_trans _ hnum
  simpa only [s, est, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul] using h
