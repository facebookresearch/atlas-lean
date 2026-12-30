/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CrooksWorkRelation
import Mathlib.Tactic.NormNum

/-!
# A two-state protocol with unequal partition functions

The transitions preserve the state, while time reversal exchanges the states. The initial
Boltzmann weights are both one; the final weights are one and three.
-/

namespace DomainsTest.Biology.Biophysics.CrooksWorkRelation

open WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

noncomputable section

private def stay (_ : Fin 1) (s t : Bool) : ℝ := if s = t then 1 else 0
private def forwardLaw (_ : Bool) : ℝ := 1 / 2
private def reverseLaw (s : Bool) : ℝ := if s then 1 / 4 else 3 / 4
private def finalEnergy (s : Bool) : ℝ := if s then -Real.log 3 else 0

private lemma model : MicroReversible Bool.not 1 forwardLaw reverseLaw stay stay 0 0 where
  bar_bar := Bool.not_not
  ρF_pos := by intro s; norm_num [forwardLaw]
  ρR_pos := by intro s; cases s <;> norm_num [reverseLaw]
  sum_ρF := by norm_num [Fintype.sum_bool, forwardLaw]
  sum_ρR := by norm_num [Fintype.sum_bool, reverseLaw]
  M_nonneg := by intros; simp [stay]; positivity
  MR_nonneg := by intros; simp [stay]; positivity
  sum_M := by intro i s; simp [stay]
  sum_MR := by intro i s; simp [stay]
  heat_reverse := by simp
  micro_rev x := by
    simp only [condPathProb, Fin.prod_univ_one]
    change (if x 0 = x 1 then (1 : ℝ) else 0) =
      Real.exp (-1 * 0) * (if Bool.not (x 1) = Bool.not (x 0) then 1 else 0)
    simp [eq_comm]

private lemma canonicalForward (s : Bool) :
    forwardLaw s = Real.exp (-1 * (0 : Bool → ℝ) s) /
      ∑ t, Real.exp (-1 * (0 : Bool → ℝ) t) := by
  norm_num [Fintype.sum_bool, forwardLaw]

private lemma canonicalReverse (s : Bool) :
    reverseLaw (!s) = Real.exp (-1 * finalEnergy s) / ∑ t, Real.exp (-1 * finalEnergy t) := by
  cases s <;> norm_num [Fintype.sum_bool, finalEnergy, reverseLaw, Real.exp_log]

-- The changing path has zero probability, but the pathwise work identity still applies to it.
private def jump : Path Bool 1 := fun i => decide (i = 1)

example : pathProb forwardLaw stay jump = 0 ∧
    entropyProduction Bool.not forwardLaw reverseLaw 1 0 jump = Real.log 2 - Real.log 3 := by
  constructor
  · change forwardLaw false * (∏ i : Fin 1, stay i (jump i.castSucc) (jump i.succ)) = 0
    rw [Fin.prod_univ_one]
    change forwardLaw false * 0 = 0
    exact mul_zero _
  · have hw := (work_relation Bool.not 1 zero_lt_one forwardLaw reverseLaw stay stay 0 0 model
        0 finalEnergy canonicalForward canonicalReverse).1 jump
    have h₄ : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
      norm_num
    norm_num [Fintype.sum_bool, finalEnergy, jump, Real.exp_log, h₄] at hw
    rw [hw]
    ring

-- The exponential work average is the ratio of partition functions, 4 / 2.
example : ∑ x : Path Bool 1, pathProb forwardLaw stay x * Real.exp (-finalEnergy (x 1)) = 2 := by
  have hw := (work_relation Bool.not 1 zero_lt_one forwardLaw reverseLaw stay stay 0 0 model
      0 finalEnergy canonicalForward canonicalReverse).2
  have hZ : ∑ s, Real.exp (-1 * finalEnergy s) = 4 := by
    norm_num [Fintype.sum_bool, finalEnergy, Real.exp_log]
  rw [hZ] at hw
  norm_num [Fintype.sum_bool, Real.exp_add, Real.exp_neg, Real.exp_log] at hw ⊢
  exact hw

end

end DomainsTest.Biology.Biophysics.CrooksWorkRelation
