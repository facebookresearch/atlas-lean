/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomWalkLadderEpochs
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Tests for strict ascending and weak descending ladder times -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.RandomWalk Set
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.RandomWalkLadderEpochs

-- The path takes the values 0,1,1,0,3,3,... : a tie with the first record is not a new one.
private def tied (n : ℕ) (_ : Unit) : ℝ :=
  if n = 0 then 0 else if n ≤ 2 then 1 else if n = 3 then 0 else 3

example : strictLadderTime tied 1 () = 1 ∧ strictLadderTime tied 2 () = 4 ∧
    (∃ h, strictLadderHeight tied 2 () h = 3) ∧ ∀ k ≥ 3, strictLadderTime tied k () = ⊤ := by
  obtain ⟨hz, _, hs, ht⟩ := strictLadderTime_spec tied ()
  have h₁ : strictLadderTime tied 1 () = ↑(1 : ℕ) := by
    rw [hs 0 0 hz]
    exact le_antisymm (hittingAfter_le_of_mem le_rfl (by norm_num [tied])) (le_hittingAfter _)
  have h₂ : strictLadderTime tied 2 () = ↑(4 : ℕ) := by
    rw [hs 1 1 h₁]
    apply le_antisymm (hittingAfter_le_of_mem (by decide) (by norm_num [tied]))
    rw [← not_lt]
    exact (hittingAfter_lt_iff (u := tied) (s := Ioi (tied 1 ())) (n := 2) (i := 4)).not.2
      (by rintro ⟨j, ⟨hj, hj'⟩, hh⟩; interval_cases j <;> norm_num [tied] at hh)
  refine ⟨h₁, h₂, ⟨by rw [h₂]; exact WithTop.coe_ne_top, ?_⟩, ?_⟩
  · rw [strictLadderHeight, (WithTop.untop_eq_iff _).2 h₂]; norm_num [tied]
  · have h₃ : strictLadderTime tied 3 () = ⊤ := by
      rw [hs 2 4 h₂]
      apply hittingAfter_eq_top_iff.2
      intro j hj; simp [tied, show j ≠ 0 by omega, show ¬j ≤ 2 by omega, show j ≠ 3 by omega]
    exact fun k hk ↦ ht 3 k hk h₃

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private noncomputable abbrev coins := Measure.infinitePi fun _ : ℕ ↦ coin
private def step (n : ℕ) (w : ℕ → Bool) : ℝ := if w n then 1 else -1

private lemma mstep (n : ℕ) : Measurable (step n) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply n)

-- TT is the only two-step word surviving above zero. A return to zero on the second toss kills.
example : coins {w | (2 : WithTop ℕ) < hittingAfter (randomWalkPartialSum step) (Iic 0) 1 w} =
    (1 / 2 : ℝ≥0∞) ^ 2 := by
  obtain ⟨_, _, he, _⟩ := weakDescending_survival step mstep coins
  refine (he 2).trans ?_
  have h : {w | ∀ j ∈ Icc 1 2, 0 < randomWalkPartialSum step j w} =
      (↑(Finset.range 2) : Set ℕ).pi (fun _ ↦ {true}) := by
    ext w; change (∀ j ∈ Icc 1 2, 0 < randomWalkPartialSum step j w) ↔ _
    constructor
    · intro hw i hi
      have h₁ := hw 1 (by decide); have h₂ := hw 2 (by decide)
      have hi' : i < 2 := Finset.mem_range.1 hi
      interval_cases i <;> cases h0 : w 0 <;> cases h1 : w 1 <;>
        first | solve | norm_num [randomWalkPartialSum, Finset.sum_range_succ, step, h0, h1] at h₁
              | solve | norm_num [randomWalkPartialSum, Finset.sum_range_succ, step, h0, h1] at h₂
              | rfl
    · intro hw j hj
      have h0 : w 0 = true := hw 0 (by decide)
      have h1 : w 1 = true := hw 1 (by decide)
      obtain ⟨hj, hj'⟩ := hj
      interval_cases j <;> norm_num [randomWalkPartialSum, Finset.sum_range_succ, step, h0, h1]
  rw [h, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  have hh : coin {true} = (1 / 2 : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by decide)]
    change (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2
    norm_num [ENNReal.coe_div]
  simp only [Finset.prod_const, Finset.card_range, hh]

-- Independent steps can have atoms and need not be symmetric. With random steps in {0,-1}
-- every positive-rank ladder epoch has probability zero of being finite.
private def down (n : ℕ) (w : ℕ → Bool) : ℝ := if w n then 0 else -1

example (k : ℕ) : coins {w | strictLadderTime (randomWalkPartialSum down) (k + 1) w ≠ ⊤} = 0 := by
  let f (b : Bool) : ℝ := if b then 0 else -1
  have hf : Measurable f := measurable_of_finite _
  have hid (n : ℕ) : IdentDistrib (down n) (down 0) coins coins :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) n).hasLaw.identDistrib
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) 0).hasLaw).comp hf
  have hr := measure_finite_strictLadderTime (X := down) (fun i ↦ hf.comp (measurable_pi_apply i))
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ coin) (fun _ ↦ hf)) hid (k + 1)
  have hn : {w | ∃ n, 0 < randomWalkPartialSum down n w} = ∅ := by
    apply eq_empty_iff_forall_notMem.2; rintro w ⟨n, h⟩
    exact h.not_ge (Finset.sum_nonpos fun i _ ↦ by unfold down; split <;> norm_num)
  simpa only [hn, measure_empty, zero_pow (Nat.succ_ne_zero k)] using hr

end MathlibExtTest.Probability.RandomWalkLadderEpochs
