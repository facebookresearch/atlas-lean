/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Counting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of a good cell and its children

Keep an integral only when its center has small energy. On splitting a good cell,
its integral equals the sum of those on its two children. For every child of large
energy use the integral estimate on the parent instead.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset

/-- Left endpoint of a cell of length `G` in the grid starting at `T / 2`. -/
@[expose] public def edge (T G : ℝ) (i : ℕ) : ℝ := T / 2 + i * G

/-- Center of the grid cell. -/
@[expose] public def center (T G : ℝ) (i : ℕ) : ℝ := height (T / 2 + G / 2) G i

/-- The twelfth moment of the smoothed polynomial on one grid cell. -/
@[expose] public def cell (T G : ℝ) (i : ℕ) : ℝ :=
  ∫ x in edge T G i..edge T G (i + 1), ‖polynomial T x‖ ^ 12

/-- The part of a grid cell's moment kept at the next refinement: zero if the packet
energy at the center exceeds `A` times the common logarithmic majorant. -/
@[expose] public def kept (T A G : ℝ) (i : ℕ) : ℝ :=
  if A * logScale T < energy T G (center T G i) then 0 else cell T G i

private lemma cell_nonneg {T G : ℝ} (hG : 0 < G) (i : ℕ) : 0 ≤ cell T G i := by
  apply intervalIntegral.integral_nonneg _ (fun x _ ↦ by positivity)
  unfold edge
  push_cast
  linarith

private lemma kept_nonneg {T G : ℝ} (A : ℝ) (hG : 0 < G) (i : ℕ) : 0 ≤ kept T A G i := by
  unfold kept
  split
  · exact le_rfl
  · exact cell_nonneg hG i

private lemma cell_good {T G A : ℝ} (hT : 1 ≤ T) (hG : 1 ≤ G) (hA : 0 < A) (i : ℕ)
    (h : energy T G (center T G i) ≤ A * logScale T) :
    cell T G i ≤ 4 ^ 5 * A ^ 6 * G ^ 6 * logScale T ^ 11 := by
  let L := logScale T
  have hl := one_le_logScale hT
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have hg := zero_lt_one.trans_le hG
  let t := center T G i
  have ht : t - G / 2 ≤ t + G / 2 := by linarith
  have hp : Continuous (fun x ↦ ‖polynomial T x‖) := (continuous_polynomial T).norm
  rw [cell, show edge T G i = t - G / 2 by unfold t center height edge; ring,
    show edge T G (i + 1) = t + G / 2 by unfold t center height edge; push_cast; ring]
  calc
    _ ≤ ∫ x in t - G / 2..t + G / 2, (4 * G * L * (A * L)) ^ 5 * ‖polynomial T x‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on ht ((hp.pow 12).intervalIntegrable _ _)
        ((continuous_const.mul (hp.pow 2)).intervalIntegrable _ _) ?_
      intro x hx
      have hpt := (polynomial_pointwise hT hG hl (logScale_upper hT) hx).trans
        (mul_le_mul_of_nonneg_left h (by positivity))
      rw [show ‖polynomial T x‖ ^ 12 = (‖polynomial T x‖ ^ 2) ^ 5 * ‖polynomial T x‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hpt 5) (sq_nonneg _)
    _ ≤ (4 * G * L * (A * L)) ^ 5 * (G * (A * L)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((polynomial_second hg T t).trans
        (mul_le_mul_of_nonneg_left h hg.le)) (by positivity)
    _ = _ := by unfold L; ring

/-- For `T ≥ 1`, `G ≥ 1` and `A > 0`, the retained moment of each cell is at most
`4^5 A^6 G^6 (logScale T)^11`. -/
public lemma kept_le {T G A : ℝ} (hT : 1 ≤ T) (hG : 1 ≤ G) (hA : 0 < A) (i : ℕ) :
    kept T A G i ≤ 4 ^ 5 * A ^ 6 * G ^ 6 * logScale T ^ 11 := by
  unfold kept
  split
  · have := zero_lt_one.trans_le (one_le_logScale hT)
    positivity
  · exact cell_good hT hG hA i (le_of_not_gt ‹_›)

/-- The moment of cell `i` at spacing `2G` is the sum of the moments of cells `2i` and
`2i + 1` at spacing `G`, by `intervalIntegral.integral_add_adjacent_intervals`. -/
public lemma cell_split (T G : ℝ) (i : ℕ) :
    cell T (2 * G) i = cell T G (2 * i) + cell T G (2 * i + 1) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x ↦ ‖polynomial T x‖ ^ 12)
      MeasureTheory.volume a b := ((continuous_polynomial T).norm.pow 12).intervalIntegrable _ _
  unfold cell
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  congr 1 <;> unfold edge <;> push_cast <;> ring

private lemma child_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) = ∑ j ∈ range (2 * N), f j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc]

/-- The cell indices `i < N` whose center energies exceed `A * logScale T`. -/
@[expose] public def bad (T A G : ℝ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i ↦ A * logScale T < energy T G (center T G i)

/-- **Refinement inequality.** For `T ≥ 1`, positive threshold factor `A` and `G ≥ 1`,
the kept integrals on `N` cells of length `2G` sum to at most the kept integrals on the
`2N` children plus `4^5 A^6 (2G)^6 (logScale T)^11` for each child whose center energy
exceeds `A * logScale T`. -/
public lemma refine_kept {T A G : ℝ} (hT : 1 ≤ T) (hA : 0 < A) (hG : 1 ≤ G) (N : ℕ) :
    ∑ i ∈ range N, kept T A (2 * G) i ≤ ∑ j ∈ range (2 * N), kept T A G j +
      (bad T A G (2 * N)).card * (4 ^ 5 * A ^ 6 * (2 * G) ^ 6 * logScale T ^ 11) := by
  let B := 4 ^ 5 * A ^ 6 * (2 * G) ^ 6 * logScale T ^ 11
  let cost j := if A * logScale T < energy T G (center T G j) then B else 0
  have hg := zero_lt_one.trans_le hG
  have hc (j) : 0 ≤ cost j := by
    have := zero_lt_one.trans_le (one_le_logScale hT)
    unfold cost B
    split <;> positivity
  let f j := kept T A G j + cost j
  have he (i : ℕ) : kept T A (2 * G) i ≤ f (2 * i) + f (2 * i + 1) := by
    have h1 := kept_nonneg (T := T) A hg (2 * i)
    have h2 := kept_nonneg (T := T) A hg (2 * i + 1)
    have hu : kept T A (2 * G) i ≤ B := kept_le hT (by linarith) hA i
    unfold f
    by_cases h₁ : A * logScale T < energy T G (center T G (2 * i))
    · have h : cost (2 * i) = B := ite_eq_left h₁
      linarith only [hu, h1, h2, h, hc (2 * i + 1)]
    by_cases h₂ : A * logScale T < energy T G (center T G (2 * i + 1))
    · have h : cost (2 * i + 1) = B := ite_eq_left h₂
      linarith only [hu, h1, h2, h, hc (2 * i)]
    have hp : kept T A (2 * G) i ≤ cell T (2 * G) i := by
      unfold kept
      split
      · exact cell_nonneg (by positivity) i
      · exact le_rfl
    simpa only [kept, cost, ite_eq_right h₁, ite_eq_right h₂, add_zero] using
      hp.trans_eq (cell_split T G i)
  refine (sum_le_sum (fun i _ ↦ he i)).trans_eq ?_
  rw [child_sum, show f = fun j ↦ kept T A G j + cost j from rfl, sum_add_distrib]
  unfold cost bad
  rw [← sum_filter, sum_const, nsmul_eq_mul]

end MetaMathlibExt.ZetaTwelfthMoment
