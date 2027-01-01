/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PopulationProcess

/-! # Tests for the extinction–explosion dichotomy -/

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.PopulationProcess Set
open scoped NNReal Topology

namespace PopulationProcessTest

-- A size exactly at the threshold counts, but the current observation does not.
example : Nat.count (fun i => (i : ℝ≥0) + 1 ≤ 2) 1 = 1 := by
  norm_num [Nat.count_succ]

example : Nat.count (fun i => (i : ℝ≥0) + 1 ≤ 2) 3 = 2 := by
  norm_num [Nat.count_succ]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- The only non-null small-size stratum has time and count both zero.
private noncomputable def size (n : ℕ) (_ : Ω) : ℝ≥0 := if n = 0 then 1 else 0

example : ∀ᵐ ω ∂μ, Tendsto (fun n => size n ω) atTop atTop ∨
    ∀ᶠ n in atTop, size n ω = 0 := by
  apply ae_tendsto_or_eventually_zero (X := size) (fun _ => measurable_const)
  · intro ω i j hij hi
    have hi' : i ≠ 0 := by simpa [size] using hi
    simp [size, (Nat.pos_of_ne_zero hi').trans_le hij |>.ne']
  · intro m hm
    refine ⟨1, one_pos, ?_⟩
    intro n k A ha
    have hfull : (⋃ r, {ω : Ω | size r ω = 0}) = univ :=
      eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨1, by simp [size]⟩
    have := cond_isProbabilityMeasure ha.ne'
    rw [hfull, measure_univ, ENNReal.coe_one]

-- Immediate extinction leaves no positive-mass complement to condition on.
example : μ (⋃ _ : ℕ, (univ : Set Ω)) = 1 := by
  apply prob_iUnion_eq_one_of_cond_ge (fun _ => MeasurableSet.univ)
    (fun _ _ _ => Subset.rfl) (δ := 1) one_pos
  simp

end PopulationProcessTest
