/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AdversarialMeeting
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # A scheduler on the three-leaf star that changes its decision on revisiting a pair -/

noncomputable section
namespace MathlibExtTest.AdversarialMeeting
open MeasureTheory ProbabilityTheory Finset StochasticMatrix
open MathlibExt.Probability.WalkMeeting
open scoped ENNReal ProbabilityTheory

private abbrev V := Fin 4
private abbrev Ω := Fin 3
private def star : StochasticMatrix 3 where
  prob i j := if i = 0 then (if j = 0 then 0 else 1 / 3) else (if j = 0 then 1 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def W : Distribution 3 where
  val i := if i = 0 then 1 / 2 else 1 / 6
  nonneg := by intro i; split_ifs <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]
private lemma db : star.DetailedBalance W := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [star, W]
private lemma irr : star.IsIrreducible := by
  intro i j; fin_cases i <;> fin_cases j <;> first
    | (refine ⟨1, by decide, ?_⟩; rw [matPow_one]; norm_num [star]; done)
    | refine ⟨2, by decide, ?_⟩
      rw [show 2 = 1 + 1 from rfl]
      change 0 < ∑ z, _ * _
      simp_rw [matPow_one]; norm_num [star, Fin.sum_univ_succ]
private def H (i j : V) : ℝ := if i = j then 0 else if j = 0 then 1 else if i = 0 then 5 else 6
private lemma hits (i j : V) : hit star i j = H i j := by
  have eq := ((hit_equations star irr j).2.2 (fun l ↦ H l j)).mp
  apply Eq.symm; apply congrFun (eq ?_) i; constructor
  · simp [H]
  · intro z ne; fin_cases z <;> fin_cases j <;> norm_num [H, star, Fin.sum_univ_succ] at *
private lemma loc (i : V) : targetMean star W i = if i = 0 then 1 / 2 else 9 / 2 := by
  simp only [targetMean, hits]; fin_cases i <;> norm_num [H, W, Fin.sum_univ_succ]

private abbrev μ := Measure.uniformOfFinset (univ : Finset Ω)
private instance : IsProbabilityMeasure μ := by
  constructor; rw [Measure.uniformOfFinset_apply]; norm_num
  exact ENNReal.div_self (by norm_num) (by simp)
private def ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' := by intro i j hij; dsimp only; split_ifs <;> first | exact bot_le | exact le_rfl | omega
  le' := by intro i; split_ifs <;> first | exact bot_le | exact le_rfl
private def X : ℕ → Ω → V × V
  | 0, _ => (0, 1)
  | 1, w => (![1, 2, 3] w, 1)
  | 2, w => ![(1, 1), (0, 1), (3, 0)] w
  | _ + 3, w => if w = 0 then (1, 1) else (0, 0)
private def left : ℕ → Ω → unitInterval
  | 0, _ => 1
  | 1, w => if w = 1 then 1 else 0
  | _ + 2, w => if w = 1 then 0 else 1
private lemma average (f : Ω → ℝ) : (∫ w, f w ∂μ) = (f 0 + f 1 + f 2) / 3 := by
  rw [integral_fintype Integrable.of_finite]; norm_num [μ, measureReal_def, Fin.sum_univ_succ]; ring
private lemma schedule : Scheduled star μ ℱ X := by
  have ad : Adapted ℱ X := fun n ↦ by cases n with
    | zero => exact measurable_const
    | succ k => exact (show Measurable (X (k + 1)) from measurable_of_finite _)
  refine ⟨ad, left, fun n ↦ ?_, fun n g ↦ ?_⟩
  · cases n with
    | zero => exact measurable_const
    | succ k => exact (show Measurable (left (k + 1)) from measurable_of_finite _)
  · cases n with
    | zero =>
      rw [show ℱ 0 = ⊥ from rfl, condExp_bot, average]; apply ae_of_all; intro w _
      norm_num [X, left, star, Fin.sum_univ_succ]; ring
    | succ k =>
      rw [condExp_of_stronglyMeasurable (ℱ.le _)
        (show StronglyMeasurable (fun w ↦ g (X (k + 1 + 1) w)) from
          (measurable_of_finite _).stronglyMeasurable) Integrable.of_finite]
      apply ae_of_all; intro w alive
      have ne : (X (k + 1) w).1 ≠ (X (k + 1) w).2 :=
        notMem_of_lt_hittingAfter (u := X) (s := {s | s.1 = s.2}) (n := 0)
          (show ((k + 1 : ℕ) : WithTop ℕ) < meeting X w from alive) (Nat.zero_le _)
      rcases k with _ | k
      · fin_cases w <;> norm_num [X, left, star, Fin.sum_univ_succ] at *
      · rcases k with _ | k <;> fin_cases w <;> norm_num [X, left, star, Fin.sum_univ_succ] at *

-- The two fixed-token schedules have means 1 or 5 from the same pair depending on
-- which token moves. The reversible hidden vertex can be a leaf but cannot be the center.
example : hit star 0 1 = 5 ∧ hit star 1 0 = 1 ∧
    (∀ z : V, hit star 1 z ≤ hit star z 1) ∧ ¬ (∀ z : V, hit star 0 z ≤ hit star z 0) := by
  simp_rw [hits]; refine ⟨by norm_num [H], by norm_num [H], ?_, ?_⟩
  · intro z; fin_cases z <;> norm_num [H]
  · intro h; have bad := h 1; norm_num [H] at bad

private lemma time (w : Ω) : (show WithTop ℕ from meeting X w) =
    ((if w = 0 then 1 else 3 : ℕ) : WithTop ℕ) := by
  let j : ℕ := if w = 0 then 1 else 3
  have meet : (X j w).1 = (X j w).2 := by fin_cases w <;> norm_num [j, X]
  have no (t : ℕ) (ht : t < j) : (X t w).1 ≠ (X t w).2 := by
    have hj : j ≤ 3 := by unfold j; split_ifs <;> decide
    have ht' : t < 3 := lt_of_lt_of_le ht hj
    interval_cases t <;> fin_cases w <;> norm_num [j, X] at *
  have equal : (show WithTop ℕ from meeting X w) = (j : ℕ) := by
    apply le_antisymm (hittingAfter_le_of_mem (u := X) (s := {s | s.1 = s.2}) (Nat.zero_le j) meet)
    apply le_of_not_gt; rw [hittingAfter_lt_iff]
    rintro ⟨t, ht, h⟩; exact no t ht.2 h
  exact equal

-- On the surviving paths the scheduler acts on the observed leaf at step one. If it
-- revisits (0,1) at step two it chooses the other token. The collision time is 1 or 3.
example : (∫⁻ w, ENat.toENNReal (meeting X w) ∂μ).toReal = 7 / 3 := by
  have eq := (meeting_identity star irr W db schedule 0 1 (ae_of_all _ fun _ ↦ rfl)).2.2
  have final (w : Ω) : (stoppedValue X (fun z ↦ (show WithTop ℕ from meeting X z)) w).1 =
      if w = 0 then 1 else 0 := by
    change (X ((show WithTop ℕ from meeting X w).untopA) w).1 = _; rw [time]
    change (X (if w = 0 then 1 else 3) w).1 = _; fin_cases w <;> norm_num [X]
  rw [eq, hits, loc, average]; simp_rw [final, loc]; norm_num [H]

end MathlibExtTest.AdversarialMeeting
