/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FlowUtilitySummaryStatistic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the flow utility in terms of the summary statistic

Apply `Domains.Economics.SummaryStatistic.flow_utility_single_crossing_of_isOpen` and
`WantedExt.Economics.FlowUtilitySingleCrossingWanted.flow_utility_single_crossing` to the summary
statistic `f (θ, a) = θ a` and the flow utility `u (θ, a, x) = θ - a + θ x` with positive actions:
the first with types and decisions in `(0, 1) ∪ (2, ∞)`, an open set that is not an interval, so
that the second does not apply, and the second with positive types and decisions. Every hypothesis
holds, and `f_{aa} f_θ ≤ f_a f_{aθ}` and `u_{θx} f_a ≥ u_{ax} f_θ` hold strictly (`0 < θ`). The
inversion clause identifies the summary action as `y / θ`.
-/

@[expose] public section

namespace DomainsTest.Economics.FlowUtilitySummaryStatistic

open Domains.Economics.SummaryStatistic
open WantedExt.Economics.FlowUtilitySingleCrossingWanted

private lemma stat_deriv_action (θ a : ℝ) : deriv (fun b => θ * b) a = θ := by
  simp

private lemma stat_deriv_type (θ a : ℝ) : deriv (fun t => t * a) θ = a := by
  simp

private lemma util_deriv_type (θ a x : ℝ) : deriv (fun t => t - a + t * x) θ = 1 + x := by
  simp

private lemma util_deriv_action (θ a x : ℝ) : deriv (fun b => θ - b + θ * x) a = -1 := by
  simp

private lemma util_deriv_type_decision (θ a x : ℝ) :
    deriv (fun s => deriv (fun t => t - a + t * s) θ) x = 1 := by
  simp

variable {Θ X : Set ℝ}

/-- `f_a > 0` and `f_θ > 0` for positive types and actions. -/
private lemma stat_derivs_pos (hΘ : Θ ⊆ Set.Ioi 0) :
    ∀ θ ∈ Θ, ∀ a ∈ Set.Ioi (0 : ℝ),
      0 < deriv (fun b => θ * b) a ∧ 0 < deriv (fun t => t * a) θ := fun θ hθ a ha => by
  simp only [stat_deriv_action, stat_deriv_type]
  exact ⟨hΘ hθ, ha⟩

/-- `u_θ > 0` and `u_a < 0` for positive decisions. -/
private lemma util_derivs_sign (hX : X ⊆ Set.Ioi 0) :
    ∀ θ ∈ Θ, ∀ a ∈ Set.Ioi (0 : ℝ), ∀ x ∈ X,
      0 < deriv (fun t => t - a + t * x) θ ∧ deriv (fun b => θ - b + θ * x) a < 0 :=
  fun θ _ a _ x hx => by
    simp only [util_deriv_type, util_deriv_action]
    constructor
    · linarith [Set.mem_Ioi.mp (hX hx)]
    · norm_num

/-- `u_{aa} ≤ 0` and `u_{θa} ≥ 0`. -/
private lemma util_second_derivs_sign :
    ∀ θ ∈ Θ, ∀ a ∈ Set.Ioi (0 : ℝ), ∀ x ∈ X,
      deriv (fun a' => deriv (fun b => θ - b + θ * x) a') a ≤ 0 ∧
      0 ≤ deriv (fun a' => deriv (fun t => t - a' + t * x) θ) a :=
  fun θ _ a _ x _ => by simp [util_deriv_action]

/-- `f_{aa} f_θ ≤ f_a f_{aθ}` for positive types. -/
private lemma stat_substitution (hΘ : Θ ⊆ Set.Ioi 0) :
    ∀ θ ∈ Θ, ∀ a ∈ Set.Ioi (0 : ℝ),
      deriv (fun a' => deriv (fun b => θ * b) a') a * deriv (fun t => t * a) θ ≤
      deriv (fun b => θ * b) a * deriv (fun t => deriv (fun b => t * b) a) θ :=
  fun θ hθ a _ => by
    simp only [stat_deriv_action, stat_deriv_type, deriv_const', deriv_id'', zero_mul, mul_one]
    exact le_of_lt (hΘ hθ)

/-- `u_{θx} f_a ≥ u_{ax} f_θ` for positive types. -/
private lemma util_stat_crossing (hΘ : Θ ⊆ Set.Ioi 0) :
    ∀ θ ∈ Θ, ∀ a ∈ Set.Ioi (0 : ℝ), ∀ x ∈ X,
      deriv (fun x' => deriv (fun b => θ - b + θ * x') a) x * deriv (fun t => t * a) θ ≤
      deriv (fun x' => deriv (fun t => t - a + t * x') θ) x * deriv (fun b => θ * b) a :=
  fun θ hθ a _ x _ => by
    simp only [util_deriv_action, util_deriv_type_decision, stat_deriv_action, stat_deriv_type,
      deriv_const', zero_mul, one_mul]
    exact le_of_lt (hΘ hθ)

/-- For a positive type `θ` and a positive `y`, the pair `(θ, y)` is in the summary set of
`f (θ, a) = θ a` with positive actions, and an action in that set producing `y` is `y / θ`. -/
private lemma summary_mem_and_eq {θ y : ℝ} (hΘ : Θ ⊆ Set.Ioi 0) (hθ : θ ∈ Θ) (hy : 0 < y)
    (hinv : ∀ θ y, (θ, y) ∈ summarySet (fun θ a => θ * a) Θ (Set.Ioi 0) →
      summaryAction (fun θ a => θ * a) (Set.Ioi 0) θ y ∈ Set.Ioi 0 ∧
      θ * summaryAction (fun θ a => θ * a) (Set.Ioi 0) θ y = y) :
    (θ, y) ∈ summarySet (fun θ a => θ * a) Θ (Set.Ioi 0) ∧
      summaryAction (fun θ a => θ * a) (Set.Ioi 0) θ y = y / θ := by
  have hθ0 : 0 < θ := hΘ hθ
  have hD : (θ, y) ∈ summarySet (fun θ a => θ * a) Θ (Set.Ioi 0) :=
    ⟨hθ, y / θ, div_pos hy hθ0, by field_simp⟩
  refine ⟨hD, ?_⟩
  rw [eq_div_iff hθ0.ne', mul_comm]
  exact (hinv θ y hD).2

/-- The open set `(0, 1) ∪ (2, ∞)` is not an interval, so the wanted statement, which asks the
types and the decisions to form intervals, does not apply to it. -/
example : ¬ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 2).OrdConnected := by
  intro h
  have hmid : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 2 :=
    h.out (Or.inl ⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 2)
      (Or.inr (by norm_num) : (3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 2)
      (show (3 / 2 : ℝ) ∈ Set.Icc (1 / 2) 3 from ⟨by norm_num, by norm_num⟩)
  rcases hmid with h' | h'
  · exact absurd h'.2 (by norm_num)
  · exact absurd (Set.mem_Ioi.mp h') (by norm_num)

/-- With `f (θ, a) = θ a` and `u (θ, a, x) = θ - a + θ x`, positive actions, and types and decisions
in `(0, 1) ∪ (2, ∞)`, which is not an interval: the summary set is open, and at each type `θ`,
positive `y` and decision `x` the summary action is `y / θ` and the flow utility in terms of the
summary statistic is increasing in the type and single-crossing. -/
example :
    IsOpen (summarySet (fun θ a => θ * a) (Set.Ioo 0 1 ∪ Set.Ioi 2) (Set.Ioi 0)) ∧
    ∀ θ y x : ℝ, θ ∈ Set.Ioo 0 1 ∪ Set.Ioi 2 → 0 < y → x ∈ Set.Ioo 0 1 ∪ Set.Ioi 2 →
      summaryAction (fun θ a => θ * a) (Set.Ioi 0) θ y = y / θ ∧
      0 < deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y x) θ ∧
      0 ≤ deriv (fun y' => deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y' x) θ) y ∧
      0 ≤ deriv (fun x' => deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y x') θ)
        x := by
  have hpos : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 2 ⊆ Set.Ioi 0 := by
    rintro t (h | h)
    · exact h.1
    · exact Set.mem_Ioi.mpr (lt_trans two_pos (Set.mem_Ioi.mp h))
  obtain ⟨hopen, -, hinv, hw⟩ := flow_utility_single_crossing_of_isOpen
    (Θ := Set.Ioo 0 1 ∪ Set.Ioi 2) (A := Set.Ioi 0) (X := Set.Ioo 0 1 ∪ Set.Ioi 2)
    (isOpen_Ioo.union isOpen_Ioi) isOpen_Ioi Set.ordConnected_Ioi (isOpen_Ioo.union isOpen_Ioi)
    (fun θ a => θ * a) (fun θ a x => θ - a + θ * x) (by fun_prop) (by fun_prop)
    (stat_derivs_pos hpos) (util_derivs_sign hpos) util_second_derivs_sign
    (stat_substitution hpos) (util_stat_crossing hpos)
  refine ⟨hopen, fun θ y x hθ hy hx => ?_⟩
  obtain ⟨hD, heq⟩ := summary_mem_and_eq hpos hθ hy hinv
  exact ⟨heq, hw θ y hD x hx⟩

/-- With `f (θ, a) = θ a` and `u (θ, a, x) = θ - a + θ x` on positive reals, the summary set is
open, the summary action is `y / θ` on the positive quadrant, and there the flow utility in terms
of the summary statistic is increasing in the type and single-crossing. -/
example :
    IsOpen (summarySet (fun θ a => θ * a) (Set.Ioi 0) (Set.Ioi 0)) ∧
    ∀ θ y x : ℝ, 0 < θ → 0 < y → 0 < x →
      summaryAction (fun θ a => θ * a) (Set.Ioi 0) θ y = y / θ ∧
      0 < deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y x) θ ∧
      0 ≤ deriv (fun y' => deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y' x) θ) y ∧
      0 ≤ deriv (fun x' => deriv (fun θ' =>
        flowUtility (fun θ a x => θ - a + θ * x) (fun θ a => θ * a) (Set.Ioi 0) θ' y x') θ)
        x := by
  obtain ⟨hopen, -, hinv, hw⟩ := flow_utility_single_crossing
    (Θ := Set.Ioi 0) (A := Set.Ioi 0) (X := Set.Ioi 0)
    isOpen_Ioi Set.ordConnected_Ioi Set.nonempty_Ioi
    isOpen_Ioi Set.ordConnected_Ioi Set.nonempty_Ioi
    isOpen_Ioi Set.ordConnected_Ioi Set.nonempty_Ioi
    (fun θ a => θ * a) (fun θ a x => θ - a + θ * x) (by fun_prop) (by fun_prop)
    (stat_derivs_pos subset_rfl) (util_derivs_sign subset_rfl) util_second_derivs_sign
    (stat_substitution subset_rfl) (util_stat_crossing subset_rfl)
  refine ⟨hopen, fun θ y x hθ hy hx => ?_⟩
  obtain ⟨hD, heq⟩ := summary_mem_and_eq subset_rfl hθ hy hinv
  exact ⟨heq, hw θ y hD x hx⟩

end DomainsTest.Economics.FlowUtilitySummaryStatistic
