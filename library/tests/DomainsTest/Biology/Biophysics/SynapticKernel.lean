/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.SynapticKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the bi-exponential and alpha synaptic kernels

Every conjunct of
`WantedExt.Biology.SynapticKernel.synaptic_biexponential_alpha` is specialised to
concrete parameters: rise time `1`, decay time `2` and charge `3` for the
bi-exponential branch (and the swapped order rise `2`, decay `1`), and charge `3`
with time constant `2` for the alpha branch.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.SynapticKernel

open WantedExt.Biology.SynapticKernel
open MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model

private lemma rise_ne_decay : (1 : ℝ) ≠ 2 := by norm_num

/-- The bi-exponential kernel is the distinct-rate central amount. -/
example : biexpKernel 3 1 2 5 = centralAmount 1 (3 / 2) (1 / 1) (1 / 2) 5 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  exact h.1 5

/-- The input obeys `τr * u' = -u` and the kernel obeys `τd * g' = -g + u`. -/
example : HasDerivAt (synInput 3 1) (-(synInput 3 1 1) / 1) 1 ∧
    HasDerivAt (biexpKernel 3 1 2) ((-(biexpKernel 3 1 2 1) + synInput 3 1 1) / 2) 1 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  exact ⟨h.2.1 1 zero_le_one, h.2.2.1 1 zero_le_one⟩

/-- Initial values of the filter. -/
example : synInput 3 1 0 = 3 / 1 ∧ biexpKernel 3 1 2 0 = 0 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- Any solution of the filter from rest is the bi-exponential kernel. -/
example (u g : ℝ → ℝ) (hu : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / 1) t)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / 2) t) (hu0 : u 0 = 3 / 1)
    (hg0 : g 0 = 0) : g 4 = biexpKernel 3 1 2 4 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  exact h.2.2.2.2.2.1 u g hu hg hu0 hg0 4 (by norm_num)

/-- Strict positivity, in both orderings of the time constants. -/
example : 0 < biexpKernel 3 1 2 1 ∧ 0 < biexpKernel 3 2 1 1 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  have h' := synaptic_biexponential_alpha.1 2 1 3 two_pos one_pos three_pos rise_ne_decay.symm
  exact ⟨h.2.2.2.2.2.2.1 1 one_pos, h'.2.2.2.2.2.2.1 1 one_pos⟩

/-- Integrability and total charge `A = 3`. -/
example : MeasureTheory.IntegrableOn (biexpKernel 3 1 2) (Set.Ici 0) ∧
    ∫ t in Set.Ici 0, biexpKernel 3 1 2 t = 3 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- The peak time `2 * log 2` is positive. -/
example : 0 < biexpPeak 1 2 ∧ biexpPeak 1 2 = 2 * Real.log 2 := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  refine ⟨h.2.2.2.2.2.2.2.2.2.1, ?_⟩
  unfold biexpPeak
  norm_num

/-- The peak is the global maximum on `(0, ∞)`, in both orderings. -/
example : biexpKernel 3 1 2 1 ≤ biexpKernel 3 1 2 (biexpPeak 1 2) ∧
    biexpKernel 3 2 1 1 ≤ biexpKernel 3 2 1 (biexpPeak 2 1) := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  have h' := synaptic_biexponential_alpha.1 2 1 3 two_pos one_pos three_pos rise_ne_decay.symm
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.1 1 one_pos, h'.2.2.2.2.2.2.2.2.2.2.1 1 one_pos⟩

/-- The maximum is attained only at the peak, so `t = 1` is not a maximiser. -/
example : biexpKernel 3 1 2 1 < biexpKernel 3 1 2 (biexpPeak 1 2) := by
  have h := synaptic_biexponential_alpha.1 1 2 3 one_pos two_pos three_pos rise_ne_decay
  refine lt_of_le_of_ne (h.2.2.2.2.2.2.2.2.2.2.1 1 one_pos) fun hEq => ?_
  have h1 : (1 : ℝ) = 2 * Real.log 2 := by
    rw [h.2.2.2.2.2.2.2.2.2.2.2 1 one_pos hEq]
    unfold biexpPeak
    norm_num
  have h2 : 2 / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  linarith

/-- The alpha kernel is the equal-rate central amount. -/
example : alphaKernel 3 2 5 = centralAmountEqual 1 (3 / 2) (1 / 2) 5 := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact h.1 5

/-- The alpha kernel solves the equal-time-constant filter from rest. -/
example : HasDerivAt (synInput 3 2) (-(synInput 3 2 1) / 2) 1 ∧
    HasDerivAt (alphaKernel 3 2) ((-(alphaKernel 3 2 1) + synInput 3 2 1) / 2) 1 ∧
    synInput 3 2 0 = 3 / 2 ∧ alphaKernel 3 2 0 = 0 := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact ⟨h.2.1 1 zero_le_one, h.2.2.1 1 zero_le_one, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Uniqueness at equal time constants. -/
example (u g : ℝ → ℝ) (hu : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / 2) t)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / 2) t) (hu0 : u 0 = 3 / 2)
    (hg0 : g 0 = 0) : g 4 = alphaKernel 3 2 4 := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact h.2.2.2.2.2.1 u g hu hg hu0 hg0 4 (by norm_num)

/-- Integrability and total charge of the alpha kernel. -/
example : MeasureTheory.IntegrableOn (alphaKernel 3 2) (Set.Ici 0) ∧
    ∫ t in Set.Ici 0, alphaKernel 3 2 t = 3 := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Peak value `A / (e * τ)` at `t = τ`. -/
example : alphaKernel 3 2 2 = 3 / (Real.exp 1 * 2) := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact h.2.2.2.2.2.2.2.2.1

/-- The alpha kernel is maximal at `τ = 2`, and only there. -/
example : alphaKernel 3 2 1 < alphaKernel 3 2 2 := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  refine lt_of_le_of_ne (h.2.2.2.2.2.2.2.2.2.1 1 zero_le_one) fun hEq => ?_
  have h1 : (1 : ℝ) = 2 := h.2.2.2.2.2.2.2.2.2.2.1 1 zero_le_one hEq
  norm_num at h1

/-- The confluent limit: as the rise time tends to `2`, the bi-exponential kernel
tends to the alpha kernel. -/
example : Filter.Tendsto (fun s => biexpKernel 3 s 2 1) (nhdsWithin 2 {s | s ≠ 2})
    (nhds (alphaKernel 3 2 1)) := by
  have h := synaptic_biexponential_alpha.2 3 2 three_pos two_pos
  exact h.2.2.2.2.2.2.2.2.2.2.2 1 zero_le_one

end DomainsTest.Biology.Biophysics.SynapticKernel
