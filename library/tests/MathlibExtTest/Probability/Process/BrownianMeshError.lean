/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianMeshError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite and asymptotic checks for Brownian interpolation -/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianMeshError

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- The one-cell median on a half-length interval is √(log 2 / 4). Both halves must stay
-- below that height, so the mesh probability is 1/4, not the one-bridge value 1/2.
example (hB : IsBrownianReal B P) :
    let h := (1 : ℝ≥0) / 2
    let x := √(log 2 / 4)
    P.real {ω | ∀ t : Icc (0 : ℝ≥0) h,
      B t ω - B 0 ω - 2 * (t.val : ℝ) * (B h ω - B 0 ω) ≤ x ∧
      B (h + t) ω - B h ω - 2 * (t.val : ℝ) * (B 1 ω - B h ω) ≤ x} = 1 / 4 := by
  intro h x
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos (log_pos (by norm_num)) (by norm_num))
  have he := hB.mesh_chord_upper_law (n := 2) (by norm_num) hx.le
  have hv : x ^ 2 = log 2 / 4 := Real.sq_sqrt (by positivity)
  norm_num [hv] at he
  convert he using 1
  · congr 1; ext ω; simp only [mem_ofPred_eq, forall_and]
    dsimp only [h]; norm_num [div_eq_mul_inv, mul_comm]
  · rw [show 4 * (log 2 / 4) = log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

-- At zero a mesh with three cells has zero probability of staying below every chord.
example (hB : IsBrownianReal B P) :
    let h := (1 : ℝ≥0) / 3
    P.real {ω | ∀ i : Fin 3, ∀ t : Icc (0 : ℝ≥0) h,
      B (i.val * h + t) ω - B (i.val * h) ω - ((t.val : ℝ) / h) *
        (B (i.val * h + h) ω - B (i.val * h) ω) ≤ 0} = 0 := by
  simpa using hB.mesh_chord_upper_law (n := 3) (by decide) (x := 0) le_rfl

-- Dyadic mesh refinement gives the paper's original scale, with N counting levels, not knots.
example (hB : IsBrownianReal B P) :
    Tendsto (fun N : ℕ ↦ (∫ ω, brownianMeshError B (2 ^ N) ω ∂P) /
      √((N : ℝ) * log 2 / 2 ^ (N + 1))) atTop (𝓝 1) := by
  have h := hB.expected_mesh_error.2.1.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat, log_pow, pow_succ, mul_comm] using h

-- In particular the actual, unnormalized expected sup error vanishes on general grids.
example (hB : IsBrownianReal B P) :
    Tendsto (fun n : ℕ ↦ ∫ ω, brownianMeshError B n ω ∂P) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ ↦ √(log n / (2 * n))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' := h.div_const 2
    simpa [sqrt_zero, div_mul_eq_div_div_swap, Function.comp_def] using h'.sqrt
  have hc := hB.expected_mesh_error.2.1.mul hz
  rw [one_mul] at hc
  refine hc.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hp : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  exact div_mul_cancel₀ _ (ne_of_gt (sqrt_pos.2 (by positivity)))

end MathlibExtTest.Probability.BrownianMeshError
