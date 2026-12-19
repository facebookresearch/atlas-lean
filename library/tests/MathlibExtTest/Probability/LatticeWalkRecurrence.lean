/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatticeWalkRecurrence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Recurrent and transient lattice walks with holding at the origin -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.LatticeWalk Set Filter
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.LatticeWalkRecurrence

private noncomputable abbrev stream (p : unitInterval) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p

private def jump (z : ℕ) : Fin 1 → ℤ := fun _ ↦ z
private def X (i : ℕ) (ω : ℕ → ℕ) := jump (ω i)
private noncomputable abbrev τ := hittingAfter (position X) {0} 1

private lemma iid (p : unitInterval) : iIndepFun X (stream p) ∧
    ∀ i, IdentDistrib (X i) (X 0) (stream p) (stream p) := by
  have hm : Measurable jump := measurable_of_countable _
  refine ⟨iIndepFun_infinitePi (X := fun _ ↦ jump) (fun _ ↦ hm), fun i ↦ ?_⟩
  let law (j : ℕ) := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p) j).hasLaw
  exact ((law i).identDistrib (law 0)).comp hm

-- Since the path is nondecreasing, it returns at a positive time iff its first step is zero.
private lemma first_return_iff (ω : ℕ → ℕ) : τ ω < ⊤ ↔ ω 0 = 0 := by
  change hittingAfter _ _ _ _ < (⊤ : WithTop ℕ) ↔ _
  rw [lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff, not_forall]
  constructor
  · rintro ⟨n, hn⟩; push Not at hn
    obtain ⟨hn, hz⟩ := hn
    have hv := congrFun (show position X n ω = 0 from hz) (0 : Fin 1)
    simp only [position, Finset.sum_apply, X, jump, Pi.zero_apply] at hv
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.range n) ↦
      (show (0 : ℤ) ≤ ω i by positivity))).1 hv 0 (Finset.mem_range.2 (by omega))
    exact_mod_cast h0
  · intro h; refine ⟨1, ?_⟩; simp [position, X, h]; rfl

private lemma return_mass (p : unitInterval) : (stream p) {ω | τ ω < ⊤} =
    ↑(unitInterval.toNNReal (unitInterval.symm p)) := by
  have h : {ω | τ ω < ⊤} = {ω : ℕ → ℕ | ω 0 = 0} := Set.ext first_return_iff
  rw [h]; change (stream p) {ω | Function.eval (0 : ℕ) ω = 0} = _
  have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p) 0).hasLaw
  rw [hl.measure_eq (p := fun n ↦ n = 0) (measurableSet_singleton 0)]
  exact bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp) (by simp)

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private lemma meas (i : ℕ) : Measurable (X i) := (measurable_of_countable jump).comp
  (measurable_pi_apply i)

private lemma half_return : (stream half) {ω | τ ω < ⊤} = 2⁻¹ := by
  rw [return_mass]
  change _ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  congr 1; apply NNReal.eq; norm_num [unitInterval.coe_symm_eq, half]

-- A fair holding probability gives exactly two expected visits, not one: time zero counts.
example : (stream half) {ω | τ ω < ⊤} = 2⁻¹ ∧
    (stream half) {ω | ∃ᶠ n in atTop, position X n ω = 0} = 0 ∧
    (∑' n, (stream half) {ω | position X n ω = 0}) = 2 := by
  have hr := half_return
  have h := recurrence_criterion X meas (iid half).1 (iid half).2
  refine ⟨hr, h.2.2.1 (by rw [hr]; norm_num), ?_⟩
  simpa only [hr, ENNReal.one_sub_inv_two, inv_inv] using h.2.2.2.1

-- The last visit is precisely at index one when the walk holds once and then leaves.
example : (stream half) {ω | position X 1 ω = 0 ∧ ∀ j > 1, position X j ω ≠ 0} =
    (2⁻¹ : ℝ≥0∞) ^ 2 := by
  have hr := half_return
  have hat : {ω | position X 1 ω = 0} = {ω | τ ω < ⊤} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, first_return_iff]
    constructor
    · intro h
      have h' := congrFun h (0 : Fin 1)
      simpa [position, X, jump] using h'
    · intro h; funext i; simp [position, X, jump, h]
  have hl := last_exit_probability X meas (iid half).1 (iid half).2 1
  simpa only [hat, hr, ENNReal.one_sub_inv_two, pow_two] using hl

-- With zero jump probability the first positive return is certain and the Green sum is infinite.
example : (stream 0) {ω | ∃ᶠ n in atTop, position X n ω = 0} = 1 ∧
    (∑' n, (stream 0) {ω | position X n ω = 0}) = ⊤ := by
  have hr : (stream 0) {ω | τ ω < ⊤} = 1 := by simp [return_mass]
  have h := recurrence_criterion X meas (iid 0).1 (iid 0).2
  exact ⟨h.1.1 hr, h.2.1.1 (h.1.1 hr)⟩

end MathlibExtTest.Probability.LatticeWalkRecurrence
