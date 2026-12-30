/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MonteCarloVisits
import Mathlib.Probability.Distributions.Geometric

/-!
# Tests for first-visit and every-visit Monte Carlo evaluation

One state with a self-loop: from `s`, the process returns to `s` with probability `1/2`, earning
reward `1`, and terminates with probability `1/2`, earning reward `0`. So `p = 1/2`, `ρ = 1`,
`τ = 0` and the value of `s` is `V = 1`. The number of visits of episode `j` is `k_j = ω_j + 1`
where the `ω_j` are independent and follow the geometric law with parameter `1/2` on
`{0, 1, 2, …}`. The first-visit estimate has expectation `1`; the every-visit estimate has
expectation `1/2` from one episode and `2/3` from two episodes.
-/

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.MonteCarloVisits

namespace MathlibExtTest.Probability.MonteCarloVisits

/-- The parameter `1/2` of the geometric law. -/
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `n` episodes: for each, the number of failures before the first success. -/
noncomputable def P (n : ℕ) : Measure (Fin n → ℕ) := Measure.pi fun _ => geometricMeasure half

instance (n : ℕ) : IsProbabilityMeasure (P n) := by
  unfold P
  infer_instance

theorem law (n : ℕ) (j : Fin n) (i : ℕ) :
    (P n).real ((fun ω : Fin n → ℕ => ω j + 1) ⁻¹' {i + 1}) = (1 / 2 : ℝ) ^ i * (1 - 1 / 2) := by
  have h : (fun ω : Fin n → ℕ => ω j + 1) ⁻¹' {i + 1} =
      Function.eval j ⁻¹' ({i} : Set ℕ) := by
    ext ω
    simp
  rw [h, measureReal_def]
  unfold P
  rw [(measurePreserving_eval (fun _ : Fin n => geometricMeasure half) j)
    |>.measure_preimage (measurableSet_singleton i).nullMeasurableSet, ← measureReal_def,
    geometricMeasure_real_singleton fun h0 => by
      have := congrArg Subtype.val h0
      norm_num [half] at this]
  norm_num [half]

-- The two expectations from `n` episodes, by the first theorem.
theorem self_loop (n : ℕ) (hn : 0 < n) :
    ∫ ω, (∑ j : Fin n, (∑ _m ∈ range (ω j + 1 - 1), (1 : ℝ) + 0)) / n ∂P n = 1 ∧
      ∫ ω, (∑ j : Fin n, ∑ i ∈ range (ω j + 1), (∑ _m ∈ Ico i (ω j + 1 - 1), (1 : ℝ) + 0)) /
        ∑ j : Fin n, ((ω j + 1 : ℕ) : ℝ) ∂P n = 1 - 1 / (n + 1) := by
  have h := integral_firstVisit_everyVisit (P := P n) (p := 1 / 2) hn (by norm_num)
    (by norm_num) (k := fun j ω => ω j + 1) (R := fun _ _ _ => 1) (T := fun _ _ => 0)
    (ρ := 1) (τ := 0) (fun j => (measurable_pi_apply j).add_const 1)
    (iIndepFun_pi (X := fun _ a => a + 1) fun _ => (measurable_id.add_const 1).aemeasurable)
    (law n) (fun _ _ => integrable_const _) (fun _ _ => by simp)
    (fun _ => by
      simpa using summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (fun _ _ => indepFun_const_left _ _) (fun _ => integrable_const _) (fun _ => by simp)
    (fun _ => indepFun_const_left _ _)
  refine ⟨by norm_num at h ⊢; exact h.1, ?_⟩
  rw [h.2]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The self-loop with `p = 1/2`, `ρ = 1`, `τ = 0` and one episode.** The first-visit estimate
has expectation `V = 1` and the every-visit estimate `(k - 1) / 2` has expectation `1/2`. -/
example :
    ∫ ω, (∑ j : Fin 1, (∑ _m ∈ range (ω j + 1 - 1), (1 : ℝ) + 0)) / (1 : ℕ) ∂P 1 = 1 ∧
      ∫ ω, (∑ j : Fin 1, ∑ i ∈ range (ω j + 1), (∑ _m ∈ Ico i (ω j + 1 - 1), (1 : ℝ) + 0)) /
        ∑ j : Fin 1, ((ω j + 1 : ℕ) : ℝ) ∂P 1 = 1 / 2 := by
  have h := self_loop 1 one_pos
  norm_num at h ⊢
  exact h

/-- **The same with two episodes:** the every-visit estimate has expectation `2/3`. -/
example :
    ∫ ω, (∑ j : Fin 2, ∑ i ∈ range (ω j + 1), (∑ _m ∈ Ico i (ω j + 1 - 1), (1 : ℝ) + 0)) /
        ∑ j : Fin 2, ((ω j + 1 : ℕ) : ℝ) ∂P 2 = 2 / 3 := by
  rw [(self_loop 2 two_pos).2]
  norm_num

end MathlibExtTest.Probability.MonteCarloVisits
