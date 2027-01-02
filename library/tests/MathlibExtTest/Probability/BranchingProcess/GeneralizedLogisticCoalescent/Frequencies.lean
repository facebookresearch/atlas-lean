/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Frequencies

open ProbabilityTheory ProbabilityTheory.SizeDependentBranching MeasureTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

-- The event can depend on all previous jumps, but not on the next step.
example (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) (n : ℕ)
    {s : Set Steps} (hs : MeasurableSet[stepPast n] s) :
    ∫⁻ ω in s, (ctmcJumpChain A ω (n + 1)).card ∂stepLaw L =
      ∫⁻ ω in s, ∫⁻ B, B.card ∂(jumpPMF L (ctmcJumpChain A ω n)).toMeasure ∂stepLaw L := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he := setLIntegral_next L (measurable_chain A n) hs measurable_id
    (F := fun _ B _ ↦ B.card) ((measurable_of_countable (fun B : Finset (List ℕ) ↦
      (B.card : ℝ≥0∞))).comp measurable_snd.fst)
  simpa [ctmcJumpChain] using he

-- The raw second moment of the offspring vanishes for pure death, but the squared jump is one.
example (c : ℝ≥0) :
    let ρ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then c else 0
    HasSum (fun i : ℕ ↦ ((i : ℝ) - 1) ^ 2 * ρ i) (c : ℝ) := by
  intro ρ
  have he (i) : (ρ i : ℝ≥0∞) = if i = 0 then (c : ℝ≥0∞) else 0 := by
    by_cases hi : i = 0 <;> simp [ρ, hi]
  have hr (i) : (ρ i : ℝ) = if i = 0 then (c : ℝ) else 0 := by
    by_cases hi : i = 0 <;> simp [ρ, hi]
  have hm : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * ρ i ≠ ∞ := by simp [he, mul_ite]
  have hs := hasSum_increment_sq hm
  simp [growthRate, eventRate, he, hr, mul_ite] at hs ⊢
  convert hs using 1
  ring

-- Large unary rates are allowed. Vanishing waits follow without assuming all jumps increase size.
example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) :
    ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ),
      Tendsto (JumpHold.holdingTime (holdRate fun _ ↦ ρ) {[]} ω) atTop (𝓝 0) :=
  h.ae_intrinsic_jumps.mono fun _ hw ↦ hw.2

example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) :
    stepLaw (fun _ ↦ ρ) {ω | martingaleLimit ρ ω = 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact h.ae_tendsto_martingaleLimit.mono fun _ hw ↦ hw.1.ne'

example (u : List ℕ) : frequency u (replace {u} u 0) = 0 := by
  simp [frequency, replace, children]

example (u : List ℕ) : frequency u (replace {u} u 1) = 1 := by
  simp [frequency, replace, children]
  rw [Finset.filter_true_of_mem (by simp [List.prefix_append])]
  exact Finset.card_singleton _

example (a s : ℝ) (u : List ℕ) (A : Finset (List ℕ)) :
    frequencyPotential s a (frequency u A) u A = (A.card : ℝ) ^ (-s) := by
  simp [frequencyPotential]

example (m : ℕ) (ε : ℝ) (v : List ℕ) (A : Finset (List ℕ)) :
    frequencyExit (fun _ ↦ False) m ε v A = ∅ := by
  ext ω
  simp only [frequencyExit, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
  rintro ⟨j, hj, _⟩
  exact (hj j le_rfl).1

example {L : ℕ → ℕ → ℝ≥0} {s : Set Steps}
    (hs : MeasurableSet s) (n : ℕ) :
    stepLaw L {ω | ctmcShift n ω ∈ s} = stepLaw L s := by
  have he := measure_shift_sections L (measurable_chain {[]} n) (E := fun _ ↦ s) (fun _ ↦ hs)
  simpa using he
