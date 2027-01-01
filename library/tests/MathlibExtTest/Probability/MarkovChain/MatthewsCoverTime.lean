/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.MatthewsCoverTime
import Mathlib.Tactic

/-!
# Sharpness, subsets, and a periodic directed cycle

The complete graph with self-loops attains the harmonic bound. In contrast the three-state
directed cycle has asymmetric hitting times, has no mixing limit, and covers all states in
two steps. Time zero is counted for both examples.
-/

noncomputable section

namespace MathlibExtTest.MatthewsCoverTime

open MathlibExt.Probability.FiniteMarkovChain.Matthews Finset
open scoped ENNReal

-- A proper three-state subset of the five-state uniform chain has mean hitting time five
-- between distinct members, including excursions outside; from a member its mean cover time
-- is 15/2.
example : (meanCover (StochasticMatrix.uniform 4) {0, 2, 4} 2).toReal = 15 / 2 := by
  rw [uniform_cover _ _ _ (by decide), show ({0, 2, 4} : Finset (Fin 5)).card = 3 by decide]
  norm_num [harmonic, Finset.sum_range_succ]

example : (meanCover (StochasticMatrix.uniform 4) univ 0).toReal = 125 / 12 := by
  rw [uniform_cover _ _ _ (mem_univ _)]; norm_num [harmonic, Finset.sum_range_succ]

private def next : Fin 3 → Fin 3 := ![1, 2, 0]
private def cycle : StochasticMatrix 2 where
  prob i j := if next i = j then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  row_sum i := by simp
private lemma irr : ∀ i j, ∃ t : ℕ, 0 < (cycle.toMatrix ^ t) i j := by
  intro i j; by_cases e : i = j
  · subst j; exact ⟨0, by simp⟩
  by_cases h : next i = j
  · subst j; refine ⟨1, ?_⟩; rw [pow_one]; change 0 < (if next i = next i then (1 : ℝ) else 0); simp
  have twice : next (next i) = j := by revert e h; fin_cases i <;> fin_cases j <;> decide
  refine ⟨2, ?_⟩; rw [pow_two, Matrix.mul_apply]
  change 0 < ∑ z, (if next i = z then (1 : ℝ) else 0) * (if next z = j then 1 else 0)
  rw [Finset.sum_eq_single (next i) (fun z _ ne ↦ by simp [ne.symm]) (by simp)]; simp [twice]
private abbrev C (A : Finset (Fin 3)) (x : Fin 3) := (meanCover cycle A x).toReal
private lemma step (A : Finset (Fin 3)) (x : Fin 3) :
    C A x = if A.erase x = ∅ then 0 else 1 + C (A.erase x) (next x) := by
  have H := (cover_equations cycle irr A x).2.2
  simpa [C, cycle, ite_mul] using H

-- The cheaper walk 1 -> 2 takes one step, while 2 -> 1 takes two. Both estimates hold
-- even though this chain has period three; its mean cover time is strictly between them.
example : C {2} 1 = 1 ∧ C {1} 2 = 2 ∧ C univ 0 = 2 ∧
    (harmonic 2 : ℝ) < C univ 0 ∧ C univ 0 < 2 * (harmonic 2 : ℝ) ∧
    deletionSaving cycle {1, 2} 1 = 1 ∧ deletionSaving cycle {1, 2} 2 = 2 := by
  have same i : C {i} i = 0 := by rw [step]; simp
  have short : C {2} 1 = 1 := by
    rw [step, show ({2} : Finset (Fin 3)).erase 1 = {2} by decide, ite_eq_right (by decide),
      show next 1 = 2 by decide, same]; norm_num
  have one : C {1} 0 = 1 := by
    rw [step, show ({1} : Finset (Fin 3)).erase 0 = {1} by decide, ite_eq_right (by decide),
      show next 0 = 1 by decide, same]; norm_num
  have two : C {1} 2 = 2 := by
    rw [step, show ({1} : Finset (Fin 3)).erase 2 = {1} by decide, ite_eq_right (by decide),
      show next 2 = 0 by decide, one]; norm_num
  have rest : C {1, 2} 1 = 1 := by
    rw [step, show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide, ite_eq_right (by decide),
      show next 1 = 2 by decide, same]; norm_num
  have all : C univ 0 = 2 := by
    rw [step, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide, ite_eq_right (by decide),
      show next 0 = 1 by decide, rest]; norm_num
  have rest₂ : C {1, 2} 2 = 2 := by
    rw [step, show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide, ite_eq_right (by decide),
      show next 2 = 0 by decide, one]; norm_num
  have saving (x : Fin 3) : deletionSaving cycle {1, 2} x =
      2 * C {1, 2} x - (C {2} x + C {1} x) := by
    unfold deletionSaving; rw [show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), sum_singleton,
      show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
      show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide]; norm_num
  refine ⟨short, two, all, ?_, ?_, ?_, ?_⟩
  · rw [all]; norm_num [harmonic, Finset.sum_range_succ]
  · rw [all]; norm_num [harmonic, Finset.sum_range_succ]
  · rw [saving, rest, short, same]; norm_num
  · rw [saving, rest₂, same, two]; norm_num

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

-- A reducible chain that moves to 1 in one step and then stays there. From 0 it never
-- reaches target 2. Its cover means use infinity; projecting infinity to ℝ can give a
-- negative deletionSaving, so the interpretation as a saving needs a finite mean.
private def jump : StochasticMatrix 2 where
  prob _ y := if (1 : Fin 3) = y then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  row_sum := by intro x; simp

private def sequence : ℕ → Fin 3
  | 0 => 0
  | _ + 1 => 1

private lemma jump_mean (A : Finset (Fin 3)) :
    meanCover jump A 0 = (coverTime A sequence : ℝ≥0∞) := by
  let μ := markovChainMeasure (finiteChainKernel jump) (Measure.dirac (0 : Fin 3))
  have step (n : ℕ) (x : Fin 3) : jump.matPow (n+1) x 1 = 1 := by
    induction n generalizing x with
    | zero => simp [StochasticMatrix.matPow, jump]
    | succ n ih => simp only [StochasticMatrix.matPow, jump, ite_mul, zero_mul, one_mul,
                    Finset.sum_ite_eq, mem_univ, ite_true] at *
                   exact ih 1
  have ae : ∀ᵐ w ∂μ, w = sequence := by
    have all (n : ℕ) : ∀ᵐ w ∂μ, w n = sequence n := by
      cases n with
      | zero => exact ae_eval_zero_markovChainMeasure jump 0
      | succ n =>
        apply (ae_iff_prob_eq_one ((measurable_pi_apply (n+1)).eq measurable_const)).2
        have h := measureReal_eval_eq_matPow jump (n+1) 0 1
        rw [step] at h
        change μ {w | w (n+1) = 1} = 1
        exact (ENNReal.toReal_eq_one_iff _).mp h
    filter_upwards [ae_all_iff.mpr all] with w hw; exact funext hw
  change (∫⁻ w, (coverTime A w : ℝ≥0∞) ∂μ) = _
  calc
    _ = ∫⁻ _w, (coverTime A sequence : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae (ae.mono fun _ h => congrArg (fun p => (coverTime A p : ℝ≥0∞)) h)
    _ = _ := by simp [μ]

example : meanCover jump {1, 2} 0 = ⊤ ∧ deletionSaving jump {1, 2} 0 = -1 := by
  let hit (i : Fin 3) := hittingAfter (fun n (w : ℕ → Fin 3) => w n) {i} 0 sequence
  have miss : hit 2 = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr; intro j _
    cases j with
    | zero => decide
    | succ j => exact (by decide : (1 : Fin 3) ∉ ({2} : Set (Fin 3)))
  have seen : hit 1 = 1 := (hittingAfter_coord_eq_coe_iff {1} sequence 1).2
    ⟨by decide, fun j h => by
      have eq : j = 0 := by omega
      subst j; decide⟩
  have one : coverTime {1} sequence = 1 :=
    (Finset.sup_singleton (f := fun a => (show ℕ∞ from hit a))).trans seen
  have two : coverTime {2} sequence = ⊤ :=
    (Finset.sup_singleton (f := fun a => (show ℕ∞ from hit a))).trans miss
  have both : coverTime {1,2} sequence = ⊤ := top_unique (miss ▸
    (Finset.le_sup (f := fun a => (show ℕ∞ from hit a))
      (by decide : (2 : Fin 3) ∈ ({1,2} : Finset (Fin 3))) : hit 2 ≤ coverTime {1,2} sequence))
  have del₁ : ({1,2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have del₂ : ({1,2} : Finset (Fin 3)).erase 2 = {1} := by decide
  norm_num [deletionSaving, sum_insert, del₁, del₂, jump_mean, both, two, one]

end MathlibExtTest.MatthewsCoverTime
