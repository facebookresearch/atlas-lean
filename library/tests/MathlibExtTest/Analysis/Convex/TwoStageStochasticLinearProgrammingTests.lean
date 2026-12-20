/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.TwoStageStochasticLinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the deterministic equivalent

The three-scenario test has a nonzero first-stage cost and unequal positive weights, with a third
scenario of weight zero. We compute the three infima and the minimizers directly and exercise the
public results. In an unconstrained example with finite recourse, we compute the nested value
as minus infinity and use the public equality for the joint value.
-/

namespace MathlibExtTest.TwoStageStochasticLinearProgramming

open scoped BigOperators Matrix
open MathlibExt.Analysis.Convex

private def A : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => (![1, -1] : Fin 2 → ℝ) i
private def b : Fin 2 → ℝ := ![0, 1]
private def c : Fin 1 → ℝ := ![1]
private def W (s : Fin 3) : Matrix (Fin 1) (Fin 2) ℝ := fun _ =>
  if s = 2 then 0 else ![1, 0]
private def h (s : Fin 3) : Fin 1 → ℝ := fun _ => (![3, 0, 0] : Fin 3 → ℝ) s
private def T (s : Fin 3) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ =>
  (![-3, 2, 0] : Fin 3 → ℝ) s
private def q (s : Fin 3) : Fin 2 → ℝ := ![1, if s = 0 then 1 else 0]
private noncomputable def p : Fin 3 → ℝ := ![1 / 3, 2 / 3, 0]

private noncomputable def program : TwoStageLinearProgram (Fin 3) 1 2 (fun _ => 1) (fun _ => 2) :=
  ⟨A, b, c, W, h, T, q, p⟩

local notation "X" => program.firstStageFeasible
local notation "Y" => program.recourseFeasible
local notation "Q" => program.recourseValue
local notation "F" => program.firstStageCost
local notation "J" => program.jointFeasible
local notation "G" => program.jointCost
local notation "R" => program.relaxedFeasible
local notation "H" => program.relaxedCost

private lemma mem_X {x : Fin 1 → ℝ} : x ∈ X ↔ -1 ≤ x 0 ∧ x 0 ≤ 0 := by
  rw [program.mem_firstStageFeasible]
  constructor
  · intro hx
    have h₀ := hx 0
    have h₁ := hx 1
    simp [program, A, b, Matrix.mulVec, dotProduct] at h₀ h₁
    exact ⟨by linarith, h₀⟩
  · rintro ⟨hl, hu⟩ i
    fin_cases i <;> simp [program, A, b, Matrix.mulVec, dotProduct] <;> linarith

private lemma mem_Y_zero {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 0 x ↔ y 0 = 3 + 3 * x 0 ∧ 0 ≤ y := by
  rw [program.mem_recourseFeasible]
  simp [program, W, h, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    funext_iff, sub_neg_eq_add]

private lemma mem_Y_one {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 1 x ↔ y 0 = -(2 * x 0) ∧ 0 ≤ y := by
  rw [program.mem_recourseFeasible]
  simp [program, W, h, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    funext_iff]

private lemma mem_Y_two {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    y ∈ Y 2 x ↔ 0 ≤ y := by
  have hzero : W 2 *ᵥ y = h 2 - T 2 *ᵥ x := by
    ext i
    simp [W, h, T, Matrix.mulVec, dotProduct]
  rw [program.mem_recourseFeasible]
  simp [program, hzero]

private def yMin (x : Fin 1 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![3 + 3 * x 0, 0], ![-(2 * x 0), 0], 0]

private lemma yMin_feasible {x : Fin 1 → ℝ} (hx : x ∈ X) (s : Fin 3) : yMin x s ∈ Y s x := by
  obtain ⟨hl, hu⟩ := mem_X.mp hx
  fin_cases s
  · refine mem_Y_zero.mpr ⟨rfl, fun i => ?_⟩
    fin_cases i
    · norm_num [yMin]; linarith
    · exact le_rfl
  · refine mem_Y_one.mpr ⟨rfl, fun i => ?_⟩
    fin_cases i
    · norm_num [yMin]; linarith
    · exact le_rfl
  · exact mem_Y_two.mpr le_rfl

private lemma recourse_min {x : Fin 1 → ℝ} (hx : x ∈ X) (s : Fin 3) :
    IsLeast ((fun y => q s ⬝ᵥ y) '' Y s x) (q s ⬝ᵥ yMin x s) := by
  refine ⟨⟨_, yMin_feasible hx s, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  fin_cases s
  · have hy₀ := (mem_Y_zero.mp hy).1
    have hy₁ := (mem_Y_zero.mp hy).2 1
    simpa [q, yMin, dotProduct, Fin.sum_univ_two, hy₀] using hy₁
  · simp [q, yMin, dotProduct, Fin.sum_univ_two, (mem_Y_one.mp hy).1]
  · simpa [q, yMin, dotProduct, Fin.sum_univ_two] using (mem_Y_two.mp hy) 0

private lemma recourse_value {x : Fin 1 → ℝ} (hx : x ∈ X) (s : Fin 3) :
    Q s x = q s ⬝ᵥ yMin x s := by
  rw [program.recourseValue_eq_sInf]
  exact (recourse_min hx s).csInf_eq

private lemma first_cost {x : Fin 1 → ℝ} (hx : x ∈ X) : F x = 1 + (2 / 3 : ℝ) * x 0 := by
  simp only [program.firstStageCost_eq, recourse_value hx]
  simp [program, c, p, q, yMin, dotProduct, Fin.sum_univ_succ]
  ring

private lemma joint_cost {z : (Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ J) :
    G z = 1 + (2 / 3 : ℝ) * z.1 0 + z.2 0 1 / 3 := by
  have hy := (program.mem_jointFeasible.mp hz).2
  have h₀ := (mem_Y_zero.mp (hy 0)).1
  have h₁ := (mem_Y_one.mp (hy 1)).1
  rw [program.jointCost_eq]
  simp [program, c, p, q, dotProduct, Fin.sum_univ_succ, h₀, h₁]
  ring

private lemma relaxed_cost {z : (Fin 3 → Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ R) :
    H z = 1 + (4 / 3 : ℝ) * z.1 0 0 - (2 / 3 : ℝ) * z.1 1 0 + z.2 0 1 / 3 := by
  have hfeas := program.mem_relaxedFeasible.mp hz
  have h₀ := (mem_Y_zero.mp (hfeas 0).2).1
  have h₁ := (mem_Y_one.mp (hfeas 1).2).1
  rw [program.relaxedCost_eq]
  simp [program, c, p, q, dotProduct, Fin.sum_univ_succ, h₀, h₁]
  ring

private def xStar : Fin 1 → ℝ := ![-1]
private lemma xStar_mem : xStar ∈ X := mem_X.mpr (by norm_num [xStar])

-- The third scenario is deliberately feasible but not optimal for its own recourse cost.
private def yStar : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![2, 0], ![3, 0]]
private lemma star_mem : (xStar, yStar) ∈ J := by
  refine program.mem_jointFeasible.mpr ⟨xStar_mem, fun s => ?_⟩
  fin_cases s
  · refine mem_Y_zero.mpr ⟨by norm_num [xStar, yStar], fun i => ?_⟩
    fin_cases i <;> norm_num [yStar]
  · refine mem_Y_one.mpr ⟨by norm_num [xStar, yStar], fun i => ?_⟩
    fin_cases i <;> norm_num [yStar]
  · refine mem_Y_two.mpr (fun i => ?_)
    fin_cases i <;> norm_num [yStar]

private lemma first_star : F xStar = 1 / 3 := by rw [first_cost xStar_mem]; norm_num [xStar]
private lemma joint_star : G (xStar, yStar) = 1 / 3 := by
  rw [joint_cost star_mem]
  norm_num [xStar, yStar]

-- Exact first-stage minimizers, including the optimal decision with a negative coordinate.
private lemma min_first {x : Fin 1 → ℝ} (hx : x ∈ X) : IsMinOn F X x ↔ x 0 = -1 := by
  rw [isMinOn_iff]
  constructor
  · intro hm
    have hmin := hm _ xStar_mem
    rw [first_cost hx, first_star] at hmin
    linarith [(mem_X.mp hx).1]
  · intro heq x' hx'
    rw [first_cost hx, first_cost hx', heq]
    linarith [(mem_X.mp hx').1]

-- The positive-weight free coordinate must be zero, but there is no such requirement in scenario 2.
private lemma min_joint {z : (Fin 1 → ℝ) × (Fin 3 → Fin 2 → ℝ)} (hz : z ∈ J) :
    IsMinOn G J z ↔ z.1 0 = -1 ∧ z.2 0 1 = 0 := by
  rw [isMinOn_iff]
  obtain ⟨hx, hy⟩ := program.mem_jointFeasible.mp hz
  have ht : 0 ≤ z.2 0 1 := (mem_Y_zero.mp (hy 0)).2 1
  have hx := (mem_X.mp hx).1
  constructor
  · intro hm
    have hmin := hm _ star_mem
    rw [joint_cost hz, joint_star] at hmin
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx', ht'⟩ z' hz'
    obtain ⟨hx'', hy'⟩ := program.mem_jointFeasible.mp hz'
    have ht'' : 0 ≤ z'.2 0 1 := (mem_Y_zero.mp (hy' 0)).2 1
    have hx'' := (mem_X.mp hx'').1
    rw [joint_cost hz, joint_cost hz', hx', ht']
    linarith

example : IsMinOn F X xStar ∧ IsMinOn G J (xStar, yStar) ∧ Q 2 xStar < q 2 ⬝ᵥ yStar 2 := by
  refine ⟨(min_first xStar_mem).mpr rfl, (min_joint star_mem).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [recourse_value xStar_mem 2]
  norm_num [q, yMin, yStar, dotProduct, Fin.sum_univ_two]

example : (⨅ x : X, (F x : EReal)) = ((1 / 3 : ℝ) : EReal) ∧
    (⨅ z : J, (G z : EReal)) = ((1 / 3 : ℝ) : EReal) := by
  constructor
  · refine le_antisymm ?_ (le_iInf fun x => EReal.coe_le_coe_iff.mpr ?_)
    · simpa only [first_star] using iInf_le (fun x : X => (F x : EReal)) ⟨xStar, xStar_mem⟩
    · rw [← first_star]
      exact isMinOn_iff.mp ((min_first xStar_mem).mpr rfl) x x.property
  · refine le_antisymm ?_ (le_iInf fun z => EReal.coe_le_coe_iff.mpr ?_)
    · simpa only [joint_star] using iInf_le (fun z : J => (G z : EReal)) ⟨_, star_mem⟩
    · rw [← joint_star]
      exact isMinOn_iff.mp ((min_joint star_mem).mpr ⟨rfl, rfl⟩) z z.property

example : (⨅ z : R, (H z : EReal)) = ((-1 / 3 : ℝ) : EReal) := by
  let r : R := ⟨(![xStar, 0, xStar], 0), program.mem_relaxedFeasible.mpr fun s => by
    fin_cases s
    · exact ⟨xStar_mem, mem_Y_zero.mpr ⟨by norm_num [xStar], le_rfl⟩⟩
    · exact ⟨mem_X.mpr (by simp), mem_Y_one.mpr ⟨by simp, le_rfl⟩⟩
    · exact ⟨xStar_mem, mem_Y_two.mpr le_rfl⟩⟩
  have hr : H r = -1 / 3 := by rw [relaxed_cost r.property]; norm_num [r, xStar]
  refine le_antisymm ?_ (le_iInf fun z => EReal.coe_le_coe_iff.mpr ?_)
  · simpa only [hr] using iInf_le (fun z : R => (H z : EReal)) r
  · have hfeas := program.mem_relaxedFeasible.mp z.property
    have h₀ := (mem_X.mp (hfeas 0).1).1
    have h₁ := (mem_X.mp (hfeas 1).1).2
    have h₂ : 0 ≤ z.val.2 0 1 := (mem_Y_zero.mp (hfeas 0).2).2 1
    rw [relaxed_cost z.property]
    linarith

private lemma weights_nonneg (s : Fin 3) : 0 ≤ program.p s := by
  fin_cases s <;> norm_num [program, p]

private lemma weights_sum : ∑ s, program.p s = 1 := by
  norm_num [program, p, Fin.sum_univ_three]

private lemma finite_recourse (x : Fin 1 → ℝ) (hx : x ∈ X) (s : Fin 3) :
    (Y s x).Nonempty ∧ BddBelow ((fun y => program.q s ⬝ᵥ y) '' Y s x) :=
  ⟨⟨_, yMin_feasible hx s⟩, (recourse_min hx s).bddBelow⟩

-- Apply the lift and minimizer characterization to the independently checked witnesses.
example : (∃ y, (xStar, y) ∈ J ∧ IsMinOn G J (xStar, y)) ∧ IsMinOn G J (xStar, yStar) := by
  have hmin := (min_first xStar_mem).mpr rfl
  refine ⟨program.exists_joint_minimizer weights_nonneg finite_recourse xStar_mem hmin,
    (program.isMinOn_jointCost_iff weights_nonneg finite_recourse star_mem).mpr ⟨hmin, ?_⟩⟩
  intro s hpos
  rw [recourse_value xStar_mem s]
  fin_cases s
  · norm_num [program, q, yStar, yMin, xStar, dotProduct, Fin.sum_univ_two]
  · norm_num [program, q, yStar, yMin, xStar, dotProduct, Fin.sum_univ_two]
  · norm_num [program, p] at hpos

example : (⨅ z : R, (H z : EReal)) ≤ (⨅ z : J, (G z : EReal)) :=
  program.relaxed_iInf_le_joint_iInf weights_sum

-- A free first-stage scalar, one scenario, and an empty recourse vector with cost zero.
private def unboundedProgram : TwoStageLinearProgram (Fin 1) 1 0 (fun _ => 0) (fun _ => 0) where
  A := 0
  b := 0
  c := ![1]
  W := 0
  h := 0
  T := 0
  q := 0
  p := 1

example :
    (⨅ x : unboundedProgram.firstStageFeasible, (unboundedProgram.firstStageCost x : EReal)) = ⊥ ∧
      (⨅ z : unboundedProgram.jointFeasible, (unboundedProgram.jointCost z : EReal)) = ⊥ := by
  let P := unboundedProgram
  have hx (a : ℝ) : ![a] ∈ P.firstStageFeasible :=
    P.mem_firstStageFeasible.mpr fun i => Fin.elim0 i
  have hy (s : Fin 1) (x : Fin 1 → ℝ) : 0 ∈ P.recourseFeasible s x :=
    P.mem_recourseFeasible.mpr ⟨funext fun i => Fin.elim0 i, le_rfl⟩
  have hleast (s : Fin 1) (x : Fin 1 → ℝ) :
      IsLeast ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x) 0 := by
    refine ⟨⟨0, hy s x, by simp [dotProduct]⟩, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    simp [dotProduct]
  have hQ (s : Fin 1) (x : Fin 1 → ℝ) : P.recourseValue s x = 0 := by
    rw [P.recourseValue_eq_sInf, (hleast s x).csInf_eq]
  have hval : (⨅ x : P.firstStageFeasible, (P.firstStageCost x : EReal)) = ⊥ := by
    by_contra hne
    obtain ⟨a, _, ha⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hne)
    have hb := iInf_le (fun x : P.firstStageFeasible => (P.firstStageCost x : EReal)) ⟨![a], hx a⟩
    have hcost : P.firstStageCost ![a] = a := by
      rw [P.firstStageCost_eq]
      simp only [hQ]
      simp [P, unboundedProgram, dotProduct]
    exact ha.not_ge (by simpa only [hcost] using hb)
  have hp (s : Fin 1) : 0 ≤ P.p s := by norm_num [P, unboundedProgram]
  have hrec (x : Fin 1 → ℝ) (_ : x ∈ P.firstStageFeasible) (s : Fin 1) :
      (P.recourseFeasible s x).Nonempty ∧
        BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x) :=
    ⟨⟨0, hy s x⟩, (hleast s x).bddBelow⟩
  exact ⟨hval, (P.firstStage_iInf_eq_joint_iInf hp hrec).symm.trans hval⟩

end MathlibExtTest.TwoStageStochasticLinearProgramming
