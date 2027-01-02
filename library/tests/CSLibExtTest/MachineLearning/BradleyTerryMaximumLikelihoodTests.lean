/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryMaximumLikelihood
import Mathlib.Tactic.FinCases

/-!
# Tests for the maximum-likelihood Bradley–Terry reward

* Two answers, each of which won once: the reward `0` is a fit, and it is the only one with
  value `0` at the first answer.
* Two answers, the first beating the second once and the second never winning: no fit exists.
* Three answers that beat each other in a cycle: exactly one fit with value `0` at the first one.
* Two separate groups of two answers: the loss does not change when one group is raised.
-/

@[expose] public section

namespace Cslib.MachineLearning.BradleyTerryMaximumLikelihoodTests

open Finset Real Cslib.MachineLearning.BradleyTerryMaximumLikelihood

-- Two answers, each of which won once against the other.
private noncomputable def evenly (a b : Fin 2) : ℝ := if a = b then 0 else 1

example : ∀ r : Fin 2 → ℝ, fitLoss evenly 0 ≤ fitLoss evenly r := by
  intro r
  simp only [fitLoss, evenly, Fin.sum_univ_two, Pi.zero_apply, sub_self]
  norm_num
  rcases eq_or_ne (r 1 - r 0) 0 with h | h
  · rw [show r 0 - r 1 = -(r 1 - r 0) by ring, h, neg_zero]
  · have hlt := mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div (a := 1) (b := 1)
      (u := r 1 - r 0) one_pos one_pos (by simpa using h)
    simp only [div_one, log_one, neg_zero, one_mul] at hlt
    rw [show r 0 - r 1 = -(r 1 - r 0) by ring]
    linarith

example : ∃! r : Fin 2 → ℝ, r 0 = 0 ∧ ∀ r', fitLoss evenly r ≤ fitLoss evenly r' := by
  refine ((existsUnique_fit_iff (fun a b => by unfold evenly; split_ifs <;> norm_num) 0).1.2)
    fun y z => ?_
  fin_cases y <;> fin_cases z
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [evenly]⟩
  · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [evenly]⟩
  · exact Relation.ReflTransGen.refl

-- Two answers: the first beat the second once, and the second never won.
private noncomputable def oneSided (a b : Fin 2) : ℝ := if a = 0 ∧ b = 1 then 1 else 0

example : ¬ ∃ r : Fin 2 → ℝ, ∀ r', fitLoss oneSided r ≤ fitLoss oneSided r' := by
  have hn : ∀ a b, 0 ≤ oneSided a b := fun a b => by unfold oneSided; split_ifs <;> norm_num
  refine ((fit_of_split hn {1} fun a ha b hb => ?_).1 ⟨0, by simp, 1, by simp, by
    norm_num [oneSided]⟩).2
  simp only [mem_singleton] at ha hb
  subst ha
  simp [oneSided]

-- Three answers in a cycle: `0` beat `1`, `1` beat `2` and `2` beat `0`.
private noncomputable def cycle (a b : Fin 3) : ℝ := if b = a + 1 then 1 else 0

example : ∃! r : Fin 3 → ℝ, r 0 = 0 ∧ ∀ r', fitLoss cycle r ≤ fitLoss cycle r' := by
  have hn : ∀ a b, 0 ≤ cycle a b := fun a b => by unfold cycle; split_ifs <;> norm_num
  have step : ∀ a : Fin 3, beat cycle a (a + 1) := fun a => by
    refine ⟨?_, by simp [cycle]⟩
    fin_cases a <;> decide
  have two : ∀ a : Fin 3, Relation.ReflTransGen (beat cycle) a (a + 1 + 1) := fun a =>
    (Relation.ReflTransGen.single (step a)).tail (step (a + 1))
  refine (existsUnique_fit_iff hn 0).1.2 fun y z => ?_
  fin_cases y <;> fin_cases z
  all_goals first
    | exact Relation.ReflTransGen.refl
    | exact Relation.ReflTransGen.single (step _)
    | exact two _

-- Two separate groups `{0, 1}` and `{2, 3}`, each of whose answers beat the other once.
private noncomputable def groups (a b : Fin 4) : ℝ :=
  if a ≠ b ∧ (a.val < 2 ↔ b.val < 2) then 1 else 0

example (r : Fin 4 → ℝ) (t : ℝ) : fitLoss groups (raise {0, 1} r t) = fitLoss groups r := by
  have hn : ∀ a b, 0 ≤ groups a b := fun a b => by unfold groups; split_ifs <;> norm_num
  refine (fit_of_split hn {0, 1} (fun a ha b hb => ?_)).2 (fun a ha b hb => ?_) r t
  · simp only [mem_insert, mem_singleton] at ha hb
    simp only [groups, ite_eq_right_iff]
    intro h
    fin_cases a <;> fin_cases b <;> simp_all
  · simp only [mem_insert, mem_singleton] at ha hb
    simp only [groups, ite_eq_right_iff]
    intro h
    fin_cases a <;> fin_cases b <;> simp_all

end Cslib.MachineLearning.BradleyTerryMaximumLikelihoodTests
