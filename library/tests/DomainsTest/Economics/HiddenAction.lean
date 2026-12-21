/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HiddenAction
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked problems on participation, information, and bonus thresholds

The action `false` is low effort and `true` high effort. Outcome zero is failure and one is
success. The payoff calculations use the same model as the incentive theorems; there is no
predetermined action at a tie. The `optimal_hidden` comparison allows any nonnegative wage
on either outcome, not only a success bonus.
-/

@[expose] public section

namespace DomainsTest.Economics.HiddenAction

open Convexity MathlibExt.Economics.ExpectedUtility Domains.Economics.HiddenAction

/-- Binary signal: low effort succeeds one quarter of the time and high effort three quarters. -/
noncomputable def project : Model Bool (Fin 2) where
  law a := if a then
    StdSimplex.duple 0 1 (s := 1 / 4) (t := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    else StdSimplex.duple 0 1 (s := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  cost a := if a then 1 else 0
  cost_nonneg a := by cases a <;> norm_num
  reward o := if o = 0 then 0 else 4

/-- A failure wage of zero and a success bonus of `b`. -/
noncomputable def bonus (b : ℝ) (o : Fin 2) : ℝ := if o = 0 then 0 else b

/-- First exercise: compute expected wages for a general two-outcome contract. -/
theorem payments (w : Fin 2 → ℝ) :
    project.payment w false = 3 / 4 * w 0 + 1 / 4 * w 1 ∧
    project.payment w true = 1 / 4 * w 0 + 3 / 4 * w 1 := by
  constructor <;> simp [Model.payment, expectedUtility, project, Fin.sum_univ_two, StdSimplex.duple]

private theorem low_payoff (w : Fin 2 → ℝ) :
    project.agentUtility w false = 3 / 4 * w 0 + 1 / 4 * w 1 ∧
    project.profit w false = 1 - (3 / 4 * w 0 + 1 / 4 * w 1) := by
  simp only [Model.agentUtility, Model.profit, (payments w).1, (payments project.reward).1]
  norm_num [project]

private theorem high_payoff (w : Fin 2 → ℝ) :
    project.agentUtility w true = 1 / 4 * w 0 + 3 / 4 * w 1 - 1 ∧
    project.profit w true = 3 - (1 / 4 * w 0 + 3 / 4 * w 1) := by
  simp only [Model.agentUtility, Model.profit, (payments w).2, (payments project.reward).2]
  norm_num [project]

/-- A positive failure wage must be subtracted from the success wage in the incentive test. -/
theorem high_weak_iff_spread (w : Fin 2 → ℝ) :
    project.BestResponse w true ↔ 2 ≤ w 1 - w 0 := by
  constructor
  · intro h
    have hc := h false
    rw [(low_payoff w).1, (high_payoff w).1] at hc
    linarith
  · intro h j
    cases j
    · rw [(low_payoff w).1, (high_payoff w).1]
      linarith
    · exact le_rfl

/-- The capstone's weak incentive threshold includes equality. -/
theorem high_weak_iff (b : ℝ) : project.BestResponse (bonus b) true ↔ 2 ≤ b := by
  simpa [bonus] using high_weak_iff_spread (bonus b)

/-- Strict implementation excludes the tie. -/
theorem high_strict_iff (b : ℝ) : project.StrictlyImplements (bonus b) true ↔ 2 < b := by
  constructor
  · intro h
    have hc := h false (by decide)
    rw [(low_payoff _).1, (high_payoff _).1] at hc
    simp [bonus] at hc
    linarith
  · intro h j hj
    cases j
    · rw [(low_payoff _).1, (high_payoff _).1]
      simp [bonus]
      linarith
    · exact (hj rfl).elim

/-- At the weak threshold the actions are BOTH best responses and generate different profits. -/
theorem boundary :
    project.BestResponse (bonus 2) false ∧ project.BestResponse (bonus 2) true ∧
    project.agentUtility (bonus 2) false = 1 / 2 ∧ project.agentUtility (bonus 2) true = 1 / 2 ∧
    project.profit (bonus 2) false = 1 / 2 ∧ project.profit (bonus 2) true = 3 / 2 := by
  have lo := low_payoff (bonus 2)
  have hi := high_payoff (bonus 2)
  norm_num [bonus] at lo hi
  refine ⟨?_, (high_weak_iff 2).2 le_rfl, lo.1, hi.1, lo.2, hi.2⟩
  intro j
  cases j
  · exact le_rfl
  · rw [hi.1, lo.1]

/-- High effort earns the threshold profit under favorable selection; low is not selected. -/
theorem favorable_boundary : project.Selected (bonus 2) true ∧ ¬project.Selected (bonus 2) false := by
  obtain ⟨_, hh, _, _, hlp, hhp⟩ := boundary
  constructor
  · refine ⟨hh, ?_⟩
    intro j _
    cases j
    · rw [hlp, hhp]
      norm_num
    · exact le_rfl
  · intro h
    have hp := h.2 true hh
    rw [hlp, hhp] at hp
    linarith

/-- A strictly larger bonus selects high without a tie; its extra cost reduces profit. -/
theorem strict_bonus : project.StrictlyImplements (bonus (5 / 2)) true ∧
    project.Selected (bonus (5 / 2)) true ∧ project.profit (bonus (5 / 2)) true = 9 / 8 := by
  have h := (high_strict_iff (5 / 2)).2 (by norm_num)
  refine ⟨h, project.selected_of_strict h, ?_⟩
  rw [(high_payoff _).2]
  norm_num [bonus]

/-- With zero wages low effort is strict and yields profit one. -/
theorem zero_bonus : project.StrictlyImplements (bonus 0) false ∧ project.profit (bonus 0) false = 1 := by
  constructor
  · intro j hj
    cases j
    · exact (hj rfl).elim
    · rw [(high_payoff _).1, (low_payoff _).1]
      norm_num [bonus]
  · rw [(low_payoff _).2]
    norm_num [bonus]

/-- Taking high effort at zero pay would benefit the principal, but it is not a best response
and hence cannot be a favorable selection. -/
theorem not_selected_at_zero : ¬project.Selected (bonus 0) true := by
  intro h
  have hc := (high_weak_iff 0).mp h.1
  linarith

/-- Removing limited liability makes even a zero reservation payoff unaffordable to the
agent under a constant negative wage. -/
theorem negative_wage_refusal : project.BestResponse (fun _ => -1) false ∧
    ¬project.Participates 0 (fun _ => -1) false := by
  constructor
  · intro j
    cases j
    · exact le_rfl
    · rw [(high_payoff _).1, (low_payoff _).1]
      norm_num
  · change ¬ 0 ≤ project.agentUtility _ _
    rw [(low_payoff _).1]
    norm_num

/-- No limited-liability contract, including one paying on failure, earns more than 3/2
from any weak best response. The favorable threshold contract realizes the bound. -/
theorem optimal_hidden {w : Fin 2 → ℝ} (hw : Model.LimitedLiability w) {a : Bool}
    (ha : project.BestResponse w a) : project.profit w a ≤ 3 / 2 := by
  have h₀ := hw 0
  have h₁ := hw 1
  cases a
  · rw [(low_payoff _).2]
    linarith
  · rw [(high_payoff _).2]
    linarith [(high_weak_iff_spread w).1 ha]

/-- When high effort is verifiable, a sure payment of one covers its cost and earns two. -/
theorem observable_high : project.Participates 0 (fun _ => 1) true ∧
    project.profit (fun _ => 1) true = 2 ∧ ¬ project.BestResponse (fun _ => 1) true := by
  constructor
  · change 0 ≤ project.agentUtility _ _
    rw [(high_payoff _).1]
    norm_num
  · constructor
    · rw [(high_payoff _).2]
      norm_num
    · rw [high_weak_iff_spread]
      norm_num

/-- Utility curvature matters: the risk-neutral threshold wage `2` fails high effort's IC when
Bernoulli utility of consumption is square root and effort cost is additive in utility. -/
theorem risk_averse_reversal :
    expectedUtility (Real.sqrt ∘ bonus 2) (project.law true) - project.cost true <
      expectedUtility (Real.sqrt ∘ bonus 2) (project.law false) - project.cost false := by
  change project.payment _ true - _ < project.payment _ false - _
  rw [(payments _).1, (payments _).2]
  norm_num [Function.comp_apply, bonus, project]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]

/-- A failure wage of one raises the minimum success wage from two to three. -/
theorem positive_failure_wage :
    project.BestResponse (fun o => if o = 0 then 1 else 3) true ∧
      ¬project.BestResponse (fun o => if o = 0 then 1 else 2) true := by
  simp only [high_weak_iff_spread]
  norm_num

/-- Limited liability and a best response do not by themselves guarantee participation at a
strictly positive reservation utility. -/
theorem high_reservation_refusal : Model.LimitedLiability (bonus 0) ∧
    project.BestResponse (bonus 0) false ∧ ¬project.Participates 1 (bonus 0) false := by
  refine ⟨fun o => by simp [bonus], (project.selected_of_strict zero_bonus.1).1, ?_⟩
  change ¬ 1 ≤ project.agentUtility (bonus 0) false
  rw [(low_payoff _).1]
  norm_num [bonus]

/-- A fair lottery paying zero or four has expected wage two, but an agent with square-root
utility strictly prefers a sure two. -/
theorem insurance_problem :
    let p := StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ)) (t := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    expectedUtility (bonus 4) p = 2 ∧
      expectedUtility (Real.sqrt ∘ bonus 4) p < expectedUtility (fun _ => Real.sqrt 2) p := by
  dsimp only
  simp [expectedUtility, bonus, Fin.sum_univ_two, StdSimplex.duple, Function.comp_apply]
  norm_num
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [h4]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]

/-- An independent inspection technology has no false positives under low effort and a 50%
success rate under high effort. The extra action costs two rather than one. -/
noncomputable def inspection : Model Bool (Fin 2) where
  law a := if a then
    StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    else StdSimplex.single 0
  cost a := if a then 2 else 0
  cost_nonneg a := by cases a <;> norm_num
  reward o := if o = 0 then 0 else 9

/-- With failure/success wages `f,s`, the inspection technology needs spread four, not two. -/
theorem inspection_threshold (w : Fin 2 → ℝ) :
    inspection.BestResponse w true ↔ 4 ≤ w 1 - w 0 := by
  have cond : inspection.agentUtility w false ≤ inspection.agentUtility w true ↔
      4 ≤ w 1 - w 0 := by
    simp [Model.agentUtility, Model.payment, expectedUtility, inspection, StdSimplex.duple,
      Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact cond.mp (h false)
  · intro h a
    cases a
    · exact cond.mpr h
    · exact le_rfl

end DomainsTest.Economics.HiddenAction
