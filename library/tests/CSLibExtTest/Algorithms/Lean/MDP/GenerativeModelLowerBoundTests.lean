/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.GenerativeModelLowerBound

/-!
# Lower bounds for generative models: tests

With `γ = 3/4` and `ε = 1/8` (the largest admissible accuracy is `3/16`):

* `p₀ = 8/9` and `p₁ = 25/27`; the two optimal values are `3` and `36/11`, which differ by
  `3/11 > 2ε = 1/4`; and the constant `9γ / (1024 (1 - γ)³ ε²)` of the bounds is `27`.
* The live states of the process with `p = 8/9` have optimal value `3`.
* With `δ = 1/10`, a method that estimates each value within `1/8` with probability `9/10` on
  the `2^k` processes samples each state at least `27 · (4/5) log 9` times in expectation; and
  with one state, a method that is correct with probability `9/10` uses at least
  `27 ((9/10) log 10 - log 2)` samples in expectation on one of the two processes.
* With `γ = 1/2`, `ε = 3/32` (the largest admissible accuracy), two states and `δ = 1/4`:
  `p₀ = 2/3` and `p₁ = 5/6`; a method that estimates both values within `3/32` at once with
  probability `3/4` uses at least `40 log 2` samples in expectation summed over the four
  processes, and at least `6 log 2` on one of them.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelLowerBoundTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
  Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

/-- The success probability `8/9`. -/
noncomputable def q₀ : unitInterval := ⟨8 / 9, by norm_num, by norm_num⟩

/-- The success probability `25/27`. -/
noncomputable def q₁ : unitInterval := ⟨25 / 27, by norm_num, by norm_num⟩

-- The two probabilities for `γ = 3/4` and `ε = 1/8`.
theorem hq₀ : (q₀ : ℝ) = (4 * (3 / 4) - 1) / (3 * (3 / 4)) := by
  simp only [q₀]
  norm_num

theorem hq₁ : (q₁ : ℝ) = q₀ + 32 * (1 / 8) * (1 - 3 / 4) ^ 2 / (9 * (3 / 4)) := by
  simp only [q₀, q₁]
  norm_num

-- The two values, their gap, and the constant of the bounds.
example : 1 / (1 - 3 / 4 * (q₀ : ℝ)) = 3 ∧ 1 / (1 - 3 / 4 * (q₁ : ℝ)) = 36 / 11 ∧
    2 * (1 / 8 : ℝ) < 36 / 11 - 3 ∧
    9 * (3 / 4 : ℝ) / 1024 / ((1 - 3 / 4) ^ 3 * (1 / 8) ^ 2) = 27 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · simp only [q₀]
    norm_num
  · simp only [q₁]
    norm_num

-- The live states of the process with `p = 8/9` have optimal value `3`.
example (z : Fin 2) (hM : (⟨fun s _ ↦ if s.2 then 1 else 0, fun s _ s' ↦
      if s'.1 = s.1 then (if s.2 then (if s'.2 then ((fun _ ↦ q₀) s.1 : ℝ)
        else 1 - (fun _ ↦ q₀) s.1) else (if s'.2 then 0 else 1)) else 0⟩ :
        MDP (Fin 2 × Bool) Unit ℝ).Stochastic) :
    optimalValue (⟨fun s _ ↦ if s.2 then 1 else 0, fun s _ s' ↦
      if s'.1 = s.1 then (if s.2 then (if s'.2 then ((fun _ ↦ q₀) s.1 : ℝ)
        else 1 - (fun _ ↦ q₀) s.1) else (if s'.2 then 0 else 1)) else 0⟩ :
        MDP (Fin 2 × Bool) Unit ℝ) (3 / 4) hM (by norm_num) (by norm_num) (z, true) = 3 := by
  rw [((optimalValue_liveState (fun _ ↦ q₀) (γ := 3 / 4) (by norm_num) (by norm_num)).2 hM z).1]
  simp only [q₀]
  norm_num

-- With `δ = 1/10`, each state is sampled at least `27 · (4/5) log 9` times in expectation.
example {k : ℕ} [NeZero k] (π : Policy k) {τ : Trajectory k → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration k) τ) (V : Trajectory k → Fin k → ℝ)
    (hV : ∀ z, Measurable[hτ.measurableSpace] fun ω ↦ V ω z)
    (hfin : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
      ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤)
    (hcorrect : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) → ∀ z,
      1 - 1 / 10 ≤ (trajectoryLaw (bernoulliBandit p) π).real
        {ω | |V ω z - 1 / (1 - 3 / 4 * p z)| ≤ 1 / 8})
    (z : Fin k) :
    ENNReal.ofReal (27 * (4 / 5 * Real.log 9)) ≤
      ∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit fun _ ↦ q₀) π := by
  have h := ((ofReal_le_lintegral_of_correct (γ := 3 / 4) (ε := 1 / 8) (δ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq₀ hq₁
    π hτ V hV hfin).1 hcorrect (fun _ ↦ q₀) (fun _ ↦ Or.inl rfl) z).1
  have e : 9 * (3 / 4 : ℝ) / 1024 * ((1 - 2 * (1 / 10)) * Real.log ((1 - 1 / 10) / (1 / 10))) /
      ((1 - 3 / 4) ^ 3 * (1 / 8) ^ 2) = 27 * (4 / 5 * Real.log 9) := by
    rw [show (1 - 1 / 10 : ℝ) / (1 / 10) = 9 by norm_num]
    ring
  rwa [e] at h

-- With one state and `δ = 1/10`, one of the two processes needs at least
-- `27 ((9/10) log 10 - log 2)` samples in expectation.
example (π : Policy 1) {τ : Trajectory 1 → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration 1) τ) (V : Trajectory 1 → Fin 1 → ℝ)
    (hV : ∀ z, Measurable[hτ.measurableSpace] fun ω ↦ V ω z)
    (hfin : ∀ p : Fin 1 → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
      ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤)
    (hcorrect : ∀ p : Fin 1 → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
      1 - 1 / 10 ≤ (trajectoryLaw (bernoulliBandit p) π).real
        {ω | ∀ z, |V ω z - 1 / (1 - 3 / 4 * p z)| ≤ 1 / 8}) :
    ∃ p : Fin 1 → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) ∧
      ENNReal.ofReal (27 * (9 / 10 * Real.log 10 - Real.log 2)) ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (bernoulliBandit p) π := by
  obtain ⟨p, hp, h⟩ := ((ofReal_le_lintegral_of_correct (γ := 3 / 4) (ε := 1 / 8)
    (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hq₀ hq₁ π hτ V hV hfin).2 hcorrect).2.1
  refine ⟨p, hp, ?_⟩
  have e : 9 * (3 / 4 : ℝ) / 1024 * ((1 : ℕ) * ((1 - 1 / 10) * Real.log ((1 : ℕ) / (1 / 10)) -
      Real.log 2)) / ((1 - 3 / 4) ^ 3 * (1 / 8) ^ 2) =
      27 * (9 / 10 * Real.log 10 - Real.log 2) := by
    rw [show ((1 : ℕ) : ℝ) / (1 / 10) = 10 by norm_num]
    push_cast
    ring
  rwa [e] at h

/-- The success probability `2/3`. -/
noncomputable def r₀ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- The success probability `5/6`. -/
noncomputable def r₁ : unitInterval := ⟨5 / 6, by norm_num, by norm_num⟩

-- With two states, `γ = 1/2`, `ε = 3/32` and `δ = 1/4`, the four processes need at least
-- `40 log 2` samples in expectation in all, and one of them at least `6 log 2`.
example (π : Policy 2) {τ : Trajectory 2 → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration 2) τ) (V : Trajectory 2 → Fin 2 → ℝ)
    (hV : ∀ z, Measurable[hτ.measurableSpace] fun ω ↦ V ω z)
    (hfin : ∀ p : Fin 2 → unitInterval, (∀ z, p z = r₀ ∨ p z = r₁) →
      ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤)
    (hcorrect : ∀ p : Fin 2 → unitInterval, (∀ z, p z = r₀ ∨ p z = r₁) →
      1 - 1 / 4 ≤ (trajectoryLaw (bernoulliBandit p) π).real
        {ω | ∀ z, |V ω z - 1 / (1 - 1 / 2 * p z)| ≤ 3 / 32}) :
    ENNReal.ofReal (40 * Real.log 2) ≤ ∑ c : Fin 2 → Bool, ∫⁻ ω, ENat.toENNReal (τ ω)
        ∂trajectoryLaw (bernoulliBandit fun z ↦ if c z then r₁ else r₀) π ∧
      ∃ p : Fin 2 → unitInterval, (∀ z, p z = r₀ ∨ p z = r₁) ∧
        ENNReal.ofReal (6 * Real.log 2) ≤
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (bernoulliBandit p) π := by
  have h := (ofReal_le_lintegral_of_correct (γ := 1 / 2) (ε := 3 / 32) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (q₀ := r₀) (q₁ := r₁) (by simp only [r₀]; norm_num) (by simp only [r₀, r₁]; norm_num)
    π hτ V hV hfin).2 hcorrect
  have hl8 : Real.log ((2 : ℕ) / (1 / 4)) = 3 * Real.log 2 := by
    rw [show ((2 : ℕ) : ℝ) / (1 / 4) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have e1 : 9 * (1 / 2 : ℝ) / 1024 * ((2 : ℕ) * ((1 - 1 / 4) * Real.log ((2 : ℕ) / (1 / 4)) -
      Real.log 2)) / ((1 - 1 / 2) ^ 3 * (3 / 32) ^ 2) = 10 * Real.log 2 := by
    rw [hl8]
    push_cast
    ring
  have e2 : 9 * (1 / 2 : ℝ) / 4096 * ((2 : ℕ) * Real.log ((2 : ℕ) / (1 / 4))) /
      ((1 - 1 / 2) ^ 3 * (3 / 32) ^ 2) = 6 * Real.log 2 := by
    rw [hl8]
    push_cast
    ring
  rw [e1] at h
  rw [e2] at h
  refine ⟨?_, h.2.2 (by norm_num)⟩
  have hsum := h.1
  rw [show (40 : ℝ) * Real.log 2 = 4 * (10 * Real.log 2) by ring,
    ENNReal.ofReal_mul (by norm_num)]
  convert hsum using 2
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelLowerBoundTests
