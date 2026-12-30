/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.TheisDrawdown
import Mathlib.Tactic.NormNum

/-! # Tests of the Theis similarity solution -/

open Filter Set Topology MeasureTheory
open WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

-- Check the argument order independently of the names of the underlying partials.
example (s : ℝ → ℝ → ℝ) (r t : ℝ) : radialDeriv s r t = deriv (fun ρ => s ρ t) r := rfl

example (s : ℝ → ℝ → ℝ) (r t : ℝ) : timeDeriv s r t = deriv (fun τ => s r τ) t := rfl

example (r t : ℝ) :
    radialDeriv (fun x y => x + 2 * y) r t = 1 ∧ timeDeriv (fun x y => x + 2 * y) r t = 2 := by
  constructor
  · exact ((hasDerivAt_id' r).add_const (2 * t)).deriv
  · exact (((hasDerivAt_id' t).const_mul 2).const_add r).deriv.trans (mul_one _)

example (s : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialDeriv2 s r t = deriv (fun ρ => deriv (fun ρ' => s ρ' t) ρ) r := rfl

-- The two pure second derivatives are 2 and 6, and the mixed derivative vanishes.
example (r t : ℝ) : radialDeriv2 (fun x y => x ^ 2 + 3 * y ^ 2) r t = 2 := by
  change deriv (fun x => deriv (fun z : ℝ => z ^ 2 + 3 * t ^ 2) x) r = 2
  have hd : (fun x => deriv (fun z : ℝ => z ^ 2 + 3 * t ^ 2) x) = fun x => 2 * x := by
    funext x
    refine (((hasDerivAt_id' x).pow 2).add_const (3 * t ^ 2)).deriv.trans ?_
    norm_num
  rw [hd]
  exact ((hasDerivAt_id' r).const_mul 2).deriv.trans (mul_one _)

-- At T = 1, S = 4 and t = 1 the similarity variable is r². Doubling the pumping
-- rate doubles the magnitude of the inward flux.
example : Tendsto (fun r : ℝ => 2 * Real.pi * r *
    deriv (fun x : ℝ => 2 / (4 * Real.pi) * ∫ y in Ioi (x ^ 2), Real.exp (-y) / y) r)
    (𝓝[>] 0) (𝓝 (-2)) := by
  have h := (theis_confined_aquifer_similarity_solution 1 4 2 one_pos (by norm_num)
    (by norm_num)).1.2.2.2.2 1 one_pos
  change Tendsto (fun r : ℝ => 2 * Real.pi * 1 * r *
    deriv (fun x : ℝ => 2 / (4 * Real.pi * 1) *
      ∫ y in Ioi (x ^ 2 * 4 / (4 * 1 * 1)), Real.exp (-y) / y) r) _ _ at h
  simpa using h

-- At the upper endpoint of the logarithmic approximation the log term vanishes.
example : HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
    (-Real.eulerMascheroniConstant - ∫ y in Ioi (1 : ℝ), Real.exp (-y) / y) := by
  have h := (theis_confined_aquifer_similarity_solution 1 1 1 one_pos one_pos one_pos).2.2.1 1
    one_pos
  rw [Real.log_one, sub_zero] at h
  exact h

-- At the singular endpoint, subtracting the leading logarithm leaves a vanishing error.
example : Tendsto (fun u => wellFunction u - (-Real.eulerMascheroniConstant - Real.log u))
    (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    (theis_confined_aquifer_similarity_solution 1 1 1 one_pos one_pos one_pos).2.2.2
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hi.const_mul C
  rw [mul_zero] at hl
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hl (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, hi.eventually (gt_mem_nhds zero_lt_one)] with u hu hu₁
  exact hC u hu hu₁.le
