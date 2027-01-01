/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.PartialDensity
public import MathlibExt.Analysis.Complex.AlternatingValence.TwoValues
import Mathlib.Tactic

/-!
# Summing the area over the observation disk

Use a whole sheet's area for each sector meeting the thin annulus. The remaining
error has uniformly bounded integral per geometric shell, so costs only linearly
in the current index.
-/

noncomputable section
namespace AlternatingValence

open MeasureTheory Filter Finset Metric
open scoped Real

/-- Number of boundary sites on ring `j` strictly inside the observation disk, for
positive radius `r`, expressed by the squared threshold. -/
@[expose] public def hits (j : ℕ) (r : ℝ) : ℝ := (grid (degree j) (threshold j r)).card

/-- Sum of the grid counts through index `i + 3`. -/
@[expose] public def total (i : ℕ) (r : ℝ) : ℝ := ∑ j ∈ range (i + 4), hits j r

private def pieceArea (j k : ℕ) :=
  (sheet j (degree j) k).indicator (fun z => speed j (degree j) z ^ 2)

private def ringArea (j : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  ∑ k ∈ grid (degree j) (threshold j r + 1 / 10 ^ 12), pieceArea j k z

private def shell (j : ℕ) := (ball (0 : ℂ) (radius (j + 1))).indicator
  (fun _ => (10 : ℝ) ^ 38 / radius j ^ 2)

private lemma ring_nonneg (j : ℕ) (r : ℝ) (z : ℂ) : 0 ≤ ringArea j r z := by
  exact sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

private lemma ring_integral (j : ℕ) (r : ℝ) : Integrable (ringArea j r) ∧
    (∫ z, ringArea j r z) ≤ (hits j r + degree j / 10 ^ 5) * π := by
  let s := grid (degree j) (threshold j r + 1 / 10 ^ 12)
  have hi (k : ℕ) (_ : k ∈ s) : Integrable (pieceArea j k) :=
    (sheet_integral j k (degree_pos j)).1.integrable_indicator (measurableSet_sheet _ _ _)
  refine ⟨integrable_finsetSum s hi, ?_⟩
  unfold ringArea
  rw [integral_finsetSum s hi]
  calc
    _ ≤ ∑ _k ∈ s, π := by
      refine sum_le_sum fun k _ => ?_
      rw [pieceArea, integral_indicator (measurableSet_sheet _ _ _)]
      exact (sheet_integral j k (degree_pos j)).2
    _ = (s.card : ℝ) * π := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (grid_enlarge (degree_large j) _) Real.pi_pos.le

private lemma shell_nonneg (j : ℕ) (z : ℂ) : 0 ≤ shell j z := by
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

private lemma shell_integral (j : ℕ) : Integrable (shell j) ∧
    (∫ z, shell j z) ≤ 10 ^ 39 * π := by
  have hp := radius_pos j
  refine ⟨(integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball, ?_⟩
  rw [shell, integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real,
    Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (radius_pos _).le, ENNReal.coe_toReal,
    show (NNReal.pi : ℝ) = π by rfl, radius_succ]
  field_simp
  norm_num

private lemma shell_cover (i : ℕ) (z : ℂ) (hz : ‖z‖ < radius (i + 1)) :
    ∃ j ∈ range (i + 1), ‖z‖ < radius (j + 1) ∧ radius j ≤ 1 + ‖z‖ := by
  induction i with
  | zero => exact ⟨0, by simp, hz, by simp [radius]⟩
  | succ i ih =>
    by_cases h : ‖z‖ < radius (i + 1)
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)), he⟩
    exact ⟨i + 1, mem_range.mpr (Nat.lt_succ_self _), hz, by linarith⟩

private lemma shell_majorant (i : ℕ) (z : ℂ) (hz : ‖z‖ < radius (i + 1)) :
    10 ^ 38 / (1 + ‖z‖) ^ 2 ≤ ∑ j ∈ range (i + 1), shell j z := by
  obtain ⟨j, hj, hl, hu⟩ := shell_cover i z hz
  refine le_trans ?_ (single_le_sum (f := fun a => shell a z) (fun a _ => shell_nonneg a z) hj)
  rw [shell, Set.indicator_of_mem (show z ∈ ball (0 : ℂ) (radius (j + 1)) by simpa using hl)]
  have hp := radius_pos j
  gcongr

private lemma model_majorant {i j : ℕ} {z : ℂ} {r : ℝ} (hj : j < i + 4) (hz : ‖z‖ < r) :
    speed j (degree j) z ^ 2 ≤ (∑ k ∈ range (i + 4), ringArea k r z) +
      10 ^ 36 / (1 + ‖z‖) ^ 2 := by
  by_cases h : ‖coord j z‖ ≤ 1 - 1 / 10 ^ 16 ∨ 1 + 1 / 10 ^ 16 ≤ ‖coord j z‖
  · apply le_add_of_nonneg_of_le (sum_nonneg fun k _ => ring_nonneg k r z)
    have hs : 0 ≤ speed j (degree j) z := by unfold speed; positivity
    have hd := pow_le_pow_left₀ hs (speed_tail (degree_pos j) h) 2
    rw [div_pow, ← pow_mul] at hd
    exact hd
  push Not at h
  obtain ⟨k, hk, hm⟩ := sheet_cover (degree_large j) hz h.1.le h.2.le
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun a => ringArea a r z)
    (fun a _ => ring_nonneg a r z) (mem_range.mpr hj))
  unfold ringArea
  refine le_trans ?_ (single_le_sum (f := fun b => pieceArea j b z)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hk)
  rw [pieceArea, Set.indicator_of_mem hm]

private lemma integral_budget {i : ℕ} {r : ℝ} (hr : r ≤ radius (i + 1)) :
    (∫ z in ball (0 : ℂ) r, ‖deriv witness z‖ ^ 2 / (1 + ‖witness z‖ ^ 2) ^ 2) ≤
      (1 + 1 / 20000) * (∑ j ∈ range (i + 4), (hits j r + degree j / 10 ^ 5) * π) +
        ∑ _j ∈ range (i + 1), 10 ^ 39 * π := by
  let f (z : ℂ) := ‖deriv witness z‖ ^ 2 / (1 + ‖witness z‖ ^ 2) ^ 2
  let g (j : ℕ) := ringArea j r
  let G (z : ℂ) := ∑ j ∈ range (i + 4), g j z
  let H (z : ℂ) := ∑ j ∈ range (i + 1), shell j z
  let c : ℝ := 1 + 1 / 20000
  have hc : 0 ≤ c := by unfold c; norm_num
  have hi (j : ℕ) (_ : j ∈ range (i + 4)) : Integrable (g j) := (ring_integral j r).1
  have hj (j : ℕ) (_ : j ∈ range (i + 1)) : Integrable (shell j) := (shell_integral j).1
  have hg : Integrable G := integrable_finsetSum _ hi
  have hh : Integrable H := integrable_finsetSum _ hj
  have hle : (ball (0 : ℂ) r).indicator f ≤ᵐ[volume] fun z => c * G z + H z := by
    filter_upwards [regular_ae] with z hz
    by_cases hm : z ∈ ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hm]
      have hzr : ‖z‖ < r := by simpa using hm
      have hzi := hzr.trans_le hr
      obtain ⟨j, hji, hfar⟩ := select_index hzi
      have hb : f z ≤ c * speed j (degree j) z ^ 2 + 10 ^ 15 / (1 + ‖z‖) ^ 2 :=
        density_bound hfar hz.1 (hz.2 j).1 (hz.2 j).2
      have hg' : speed j (degree j) z ^ 2 ≤ G z + 10 ^ 36 / (1 + ‖z‖) ^ 2 :=
        model_majorant hji hzr
      have hh' : 10 ^ 38 / (1 + ‖z‖) ^ 2 ≤ H z := shell_majorant i z hzi
      unfold c at hb ⊢
      simp only [div_eq_mul_inv] at hb hg' hh' ⊢
      linarith [show 0 < ((1 + ‖z‖) ^ 2)⁻¹ by positivity]
    rw [Set.indicator_of_notMem hm]
    exact add_nonneg (mul_nonneg hc (sum_nonneg fun j _ => ring_nonneg j r z))
      (sum_nonneg fun j _ => shell_nonneg j z)
  rw [← integral_indicator measurableSet_ball]
  have hn : 0 ≤ᵐ[volume] (ball (0 : ℂ) r).indicator f :=
    Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by unfold f; positivity) _
  refine (integral_mono_of_nonneg hn ((hg.const_mul c).add hh) hle).trans ?_
  change (∫ z, c * G z + H z) ≤ _
  rw [integral_add (hg.const_mul c) hh, integral_const_mul]
  unfold G H
  rw [integral_finsetSum _ hi, integral_finsetSum _ hj]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (ring_integral j r).2) hc)
    (sum_le_sum fun j _ => (shell_integral j).2)

/-- For `r ≤ Rᵢ₊₁`, the normalized area on the open disk is at most
`(1 + 1/20000) · (total i r + 110mᵢ/10⁵) + mᵢ/1000`, where `mᵢ` is the current degree. -/
public lemma area_bound {i : ℕ} {r : ℝ} (hr : r ≤ radius (i + 1)) :
    (1 / π) * (∫ z in ball (0 : ℂ) r, ‖deriv witness z‖ ^ 2 / (1 + ‖witness z‖ ^ 2) ^ 2) ≤
      (1 + 1 / 20000) * (total i r + (110 * degree i : ℝ) / 10 ^ 5) + degree i / 1000 := by
  have h := integral_budget hr
  rw [← sum_mul, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  rw [one_div, inv_mul_le_iff₀ Real.pi_pos]
  refine h.trans ?_
  unfold total
  linarith [mul_le_mul_of_nonneg_left (degree_sum i) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (degree_linear i) Real.pi_pos.le,
    mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) i), Real.pi_pos]

end AlternatingValence
