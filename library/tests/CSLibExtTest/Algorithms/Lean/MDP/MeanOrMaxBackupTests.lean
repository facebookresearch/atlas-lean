/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.MeanOrMaxBackup

/-!
# Backing up the mean or the maximum: examples

* One move (`K = 1`): the mean and the maximum backups agree.
* Two moves with independent errors `±1` (two fair coins): with gap `0` the squared errors of the
  mean and of the maximum are `1/2` and `1`; with gap `2` they are `3/2` and `1`; with gap `4` they
  are `9/2` and at most `2`.
* Visits `3` and `1` and values `0` and `1`: the power mean `(1/4)^(1/p)` lies between the mean
  `1/4` and the maximum `1`.
* The binary tree of depth `3` with one leaf of value `1`: `1/8` against `1`.
-/

namespace CSLibExtTest.MeanOrMaxBackup

open Cslib.Algorithms.Lean.MarkovDecision.MeanOrMaxBackup MeasureTheory ProbabilityTheory

/-! ### One move -/

-- With one move the mean and the maximum backups are the same.
example (n : Unit → ℕ) (hn : 0 < ∑ a, n a) (x : Unit → ℝ) :
    ∑ a, (n a / ∑ b, n b : ℝ) * x a = Finset.univ.sup' Finset.univ_nonempty x := by
  have h : n () ≠ 0 := by simpa using hn.ne'
  simp [h]

/-! ### Two moves with errors `±1` -/

/-- Two fair coins. -/
@[nolint docBlame]
noncomputable abbrev coins : Measure (Bool × Bool) := uniformOn Set.univ

/-- The error `±1` of the first move. -/
@[nolint docBlame]
def e₁ (ω : Bool × Bool) : ℝ := if ω.1 then 1 else -1

/-- The error `±1` of the second move. -/
@[nolint docBlame]
def e₂ (ω : Bool × Bool) : ℝ := if ω.2 then 1 else -1

-- The integral over two fair coins is the average of the four outcomes.
theorem integral_coins (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂coins =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_prod,
    Fintype.card_bool, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [ENNReal.toReal_div]
  ring

-- The hypotheses on the errors: square-integrable, second moments `1`, means `0`, uncorrelated.
theorem coins_hyp : MemLp e₁ 2 coins ∧ MemLp e₂ 2 coins ∧ ∫ ω, e₁ ω ^ 2 ∂coins = 1 ∧
    ∫ ω, e₂ ω ^ 2 ∂coins = 1 ∧ ∫ ω, e₁ ω ∂coins = 0 ∧ ∫ ω, e₂ ω ∂coins = 0 ∧
    ∫ ω, e₁ ω * e₂ ω ∂coins = 0 := by
  refine ⟨MemLp.of_discrete, MemLp.of_discrete, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [integral_coins]; norm_num [e₁, e₂]

-- The pair of errors has the law of its negative: flipping both coins keeps their law.
theorem coins_symm : IdentDistrib (fun ω ↦ (e₁ ω, e₂ ω)) (fun ω ↦ (-e₁ ω, -e₂ ω)) coins coins := by
  let σ : Bool × Bool → Bool × Bool := fun ω ↦ (!ω.1, !ω.2)
  have hσ : Measure.map σ coins = coins := by
    refine Measure.ext_of_singleton fun ω ↦ ?_
    rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton _)]
    have : σ ⁻¹' {ω} = {σ ω} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, σ]
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    rw [this, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]
  have hcomp : (fun ω ↦ (-e₁ ω, -e₂ ω)) = (fun ω ↦ (e₁ ω, e₂ ω)) ∘ σ := by
    funext ω
    obtain ⟨a, b⟩ := ω
    cases a <;> cases b <;> norm_num [e₁, e₂, σ]
  refine ⟨(Measurable.of_discrete).aemeasurable, (Measurable.of_discrete).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete), hσ]

-- With gap `0` the squared errors of the mean and of the maximum are `1/2` and `1`.
example : ∫ ω, (((0 + e₁ ω) + (0 + e₂ ω)) / 2 - max 0 0) ^ 2 ∂coins = 1 / 2 ∧
    ∫ ω, (max (0 + e₁ ω) (0 + e₂ ω) - max 0 0) ^ 2 ∂coins = 1 := by
  obtain ⟨h₁, h₂, hV₁, hV₂, m₁, m₂, m₁₂⟩ := coins_hyp
  have h := two_moves_squared_errors h₁ h₂ hV₁ hV₂ 0 0
  refine ⟨?_, h.2.1 coins_symm rfl⟩
  rw [h.1 m₁ m₂ m₁₂]
  norm_num

-- With gap `2` the mean has squared error `3/2` and the maximum `1`: below `6` times the variance
-- the maximum can still be better.
example : ∫ ω, (((2 + e₁ ω) + (0 + e₂ ω)) / 2 - max 2 0) ^ 2 ∂coins = 3 / 2 ∧
    ∫ ω, (max (2 + e₁ ω) (0 + e₂ ω) - max 2 0) ^ 2 ∂coins = 1 := by
  obtain ⟨h₁, h₂, hV₁, hV₂, m₁, m₂, m₁₂⟩ := coins_hyp
  refine ⟨?_, ?_⟩
  · rw [(two_moves_squared_errors h₁ h₂ hV₁ hV₂ 2 0).1 m₁ m₂ m₁₂]
    norm_num
  · rw [integral_coins]
    norm_num [e₁, e₂]

-- With gap `4` the mean has squared error `9/2` and the maximum at most `2`.
example : ∫ ω, (((4 + e₁ ω) + (0 + e₂ ω)) / 2 - max 4 0) ^ 2 ∂coins = 9 / 2 ∧
    ∫ ω, (max (4 + e₁ ω) (0 + e₂ ω) - max 4 0) ^ 2 ∂coins ≤ 2 := by
  obtain ⟨h₁, h₂, hV₁, hV₂, m₁, m₂, m₁₂⟩ := coins_hyp
  have h := two_moves_squared_errors h₁ h₂ hV₁ hV₂ 4 0
  refine ⟨?_, by simpa using h.2.2.1⟩
  rw [h.1 m₁ m₂ m₁₂]
  norm_num

/-! ### Power means -/

-- With visits `3` and `1` and values `0` and `1`, whose power mean is `(1/4)^(1/p)`, the bounds
-- give `1/4 ≤ (1/4)^(1/p) ≤ 1`: the mean backup `1/4` and the maximum backup `1`.
example (p : ℝ) (hp : 1 ≤ p) :
    1 / 4 ≤ (1 / 4 : ℝ) ^ (1 / p) ∧ (1 / 4 : ℝ) ^ (1 / p) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have h := (power_mean_backup (![3, 1] : Fin 2 → ℕ) (fun a ↦ by fin_cases a <;> simp)
    (![0, 1] : Fin 2 → ℝ) (fun a ↦ by fin_cases a <;> simp)).1 p hp
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![0, 1] : Fin 2 → ℝ) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by fin_cases a <;> simp)
      (le_trans (by simp) (Finset.le_sup' _ (Finset.mem_univ 1)))
  rw [hsup] at h
  norm_num [Fin.sum_univ_two, Real.zero_rpow hp0.ne'] at h ⊢
  exact h

/-! ### A tree -/

-- In the binary tree of depth `3` with one leaf of value `1`, the mean backup gives `1/8` and the
-- maximum backup `1`.
example (q : Fin 3 → Fin 2) :
    meanBackup 2 3 (fun p ↦ if p = q then 1 else 0) = 1 / 8 ∧
      maxBackup 2 3 (fun p ↦ if p = q then 1 else 0) = 1 := by
  obtain ⟨h1, h2⟩ := (tree_backups 2 3 (fun p ↦ if p = q then 1 else 0)).2.2 q
  refine ⟨by rw [h1]; norm_num, h2⟩

end CSLibExtTest.MeanOrMaxBackup
