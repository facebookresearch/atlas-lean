/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.Markov

/-!
# Tests for the Markov property of a marked jump process

A counter on `ℕ` with a fair coin as mark: at rate `2` a coin is drawn, and the counter goes up when
the coin is `true`. Marks can leave the state unchanged, so the counter goes up at rate `1`.
-/

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.Markov

open MeasureTheory ProbabilityTheory ProbabilityTheory.MarkedJump Filter Topology
open scoped ENNReal

/-- A fair coin. -/
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The counter goes up when the coin is `true`. -/
private def count (n : ℕ) (b : Bool) : ℕ := if b then n + 1 else n

private lemma measurable_count (n : ℕ) : Measurable (count n) := Measurable.of_discrete

private lemma rate_pos : ∀ _ : ℕ, (0 : ℝ) < 2 := fun _ => two_pos

private lemma coin_true : coin.real {b | b = true} = 1 / 2 := by
  simp [measureReal_def, coin]

/-- The jump times of the counter tend to infinity. -/
private lemma ae_tendsto (n : ℕ) :
    ∀ᵐ ω ∂pathLaw (fun _ => 2) (fun _ => coin) count n, Tendsto (jumpTime ω) atTop atTop := by
  refine ae_tendsto_jumpTime rate_pos measurable_count (V := fun _ => 1) (θ := 2) two_pos
    (fun _ => ENNReal.one_ne_top) (fun _ => ?_) n
  rw [lintegral_one, measure_univ, mul_one, ENNReal.ofReal_add zero_le_two zero_le_two, mul_add,
    mul_one]

/-- The transition kernels are Markov kernels, form a semigroup and start from the identity. -/
example (n : ℕ) : IsMarkovKernel (transition (fun _ => 2) (fun _ => coin) count 3) ∧
    transition (fun _ => 2) (fun _ => coin) count 0 n = Measure.dirac n ∧
    transition (fun _ => 2) (fun _ => coin) count (1 + 2) n =
      (transition (fun _ => 2) (fun _ => coin) count 1 n).bind
        (transition (fun _ => 2) (fun _ => coin) count 2) :=
  ⟨isMarkovKernel_transition rate_pos measurable_count 3,
    transition_zero rate_pos measurable_count n,
    transition_add rate_pos measurable_count ae_tendsto zero_le_one zero_le_two n⟩

/-- The counter goes from `n` to `n + 1` at rate `1`, half the rate of the marks. -/
example (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (transition (fun _ => 2) (fun _ => coin) count t n).real {n + 1} / t) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_transition_sub_div (m := fun _ : ℕ => coin) rate_pos measurable_count n (n + 1)
  have hs : {e | count n e = n + 1} = {b | b = true} := by
    ext b
    cases b <;> simp [count]
  rw [hs, coin_true] at h
  simpa using h

/-- It leaves `n` at the same rate `1`. -/
example (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((transition (fun _ => 2) (fun _ => coin) count t n).real {n} - 1) / t)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have h := tendsto_transition_sub_div (m := fun _ : ℕ => coin) rate_pos measurable_count n n
  have hs : {e | count n e = n} = {b | b = true}ᶜ := by
    ext b
    cases b <;> simp [count]
  rw [hs, probReal_compl_eq_one_sub (MeasurableSet.of_discrete), coin_true] at h
  norm_num at h ⊢
  exact h

/-- Markov property at time `2`, with the state observed at time `1`. -/
example (B : Set ℕ) :
    pathLaw (fun _ => 2) (fun _ => coin) count 0
      {ω | (∀ _ : Unit, path count 0 ω 1 = 1) ∧ path count 0 ω 2 = 4 ∧ path count 0 ω (2 + 3) ∈ B} =
    pathLaw (fun _ => 2) (fun _ => coin) count 0
      {ω | (∀ _ : Unit, path count 0 ω 1 = 1) ∧ path count 0 ω 2 = 4} *
      pathLaw (fun _ => 2) (fun _ => coin) count 4 {ω | path count 4 ω 3 ∈ B} :=
  pathLaw_restart rate_pos measurable_count ae_tendsto 0 4 zero_le_two zero_le_three (fun _ => 1)
    (fun _ => one_le_two) (fun _ => 1) B

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.Markov
