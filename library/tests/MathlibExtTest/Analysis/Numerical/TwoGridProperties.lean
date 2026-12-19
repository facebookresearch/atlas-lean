/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.TwoGridProperties
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix.TwoGridFamily

-- Successive levels have different sizes. The exact smoother kills all error in one step.
private noncomputable def growing : TwoGridFamily where
  dim k := k + 1
  nested _ _ h := Nat.succ_le_succ h
  meshSize k := ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
  A _ := 1
  posDef _ := PosDef.one
  S _ := 0
  Q _ := 0
  P _ := 0

-- The estimate would fail for step count zero with this vanishing smoother and rate.
example : growing.HasSmoothingProperty := by
  refine ⟨fun ν ↦ ((ν : ℕ) : ℝ)⁻¹, fun ν ↦ inv_pos.mpr (Nat.cast_pos.mpr ν.pos), ?_, ?_, ?_⟩
  · intro m n h
    exact inv_anti₀ (Nat.cast_pos.mpr m.pos) (Nat.cast_le.mpr h)
  · exact tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
  · intro k ν
    rw [show growing.S k = 0 from rfl, zero_pow ν.pos.ne', mul_zero, norm_zero]
    exact mul_nonneg (inv_pos.mpr (Nat.cast_pos.mpr ν.pos)).le (norm_nonneg _)

-- No correction: the approximation error is exactly one on every level.
example : growing.HasApproximationProperty := by
  refine ⟨1, one_pos, fun k ↦ ?_⟩
  let I := (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
  let J := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let Q := (0 : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ)
  let P := (0 : Matrix (Fin (k + 1)) (Fin (k + 2)) ℝ)
  suffices ‖I⁻¹ - Q * J⁻¹ * P‖ ≤ 1 / ‖I‖ from this
  simp [I, Q]

-- Leaving the error unchanged cannot satisfy a rate that tends to zero.
example : ¬({ growing with S := fun _ ↦ 1 } : TwoGridFamily).HasSmoothingProperty := by
  rintro ⟨η, _, _, hlim, hs⟩
  obtain ⟨ν, hν⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have h := hs 0 ν
  let I := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  change ‖I * I ^ (ν : ℕ)‖ ≤ η ν * ‖I‖ at h
  exact hν.not_ge (by simpa [I] using h)

-- Each scalar problem admits its own approximation bound, but their errors grow like k.
private noncomputable def unbounded : TwoGridFamily where
  dim _ := 1
  nested := monotone_const
  meshSize _ := ⟨1, one_pos⟩
  A _ := 1
  posDef _ := PosDef.one
  S _ := 0
  Q _ := 1
  P k := 1 + (k : ℝ) • 1

example : ¬unbounded.HasApproximationProperty := by
  rintro ⟨C, _, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  specialize h k
  let I := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  change ‖I⁻¹ - I * I⁻¹ * (I + (k : ℝ) • I)‖ ≤ C / ‖I‖ at h
  exact hk.not_ge (by simpa [I, norm_smul, Real.norm_eq_abs] using h)

end Matrix.TwoGridFamily
