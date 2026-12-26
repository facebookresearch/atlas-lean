/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.AdaptedFrames
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reducing frames with small nonzero first Gram entry

A reduced projected basis lifts to two columns whose first coordinates
lie in the interval from `-1/2` to `1/2`. If the absolute first entry of
the Gram matrix is at most one, every coordinate of the resulting frame
has an explicit bound in terms of the covolume and the projected minimum.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem lift_coord {q x X y Y t T B : ℝ} (hq : |q| ≤ 1)
    (hb : 0 ≤ B) {i j : ℤ} (h : lengthSq y Y t T i j ≤ B ^ 2) (r : Fin 3) :
    |adaptedFrame q x X y Y t T r 0 * (-round (coord x X i j) : ℤ) +
      adaptedFrame q x X y Y t T r 1 * i + adaptedFrame q x X y Y t T r 2 * j| ≤ B + 1 := by
  unfold lengthSq at h
  have h1 : |coord y Y i j| ≤ B := by
    rw [← sq_le_sq₀ (abs_nonneg _) hb, sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  have h2 : |coord t T i j| ≤ B := by
    rw [← sq_le_sq₀ (abs_nonneg _) hb, sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hr := abs_sub_round (coord x X i j)
  fin_cases r
  · simp only [adaptedFrame, Matrix.of_apply, Int.cast_neg]
    convert hr.trans (show (1 : ℝ) / 2 ≤ B + 1 by linarith) using 2
    simp [coord]
    ring
  · simpa [adaptedFrame, coord] using h1.trans (le_add_of_nonneg_right zero_le_one)
  · have he : |q / 2 * (coord x X i j - round (coord x X i j))| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (coord x X i j - round (coord x X i j)), abs_nonneg q,
        mul_le_mul_of_nonneg_right hq (abs_nonneg (coord x X i j - round (coord x X i j)))]
    have hl := (abs_add_le _ _).trans (add_le_add h2 he)
    convert hl using 2
    simp [adaptedFrame, coord]
    ring

private theorem reduced_frame {q x X y Y t T δ : ℝ} (hδ : 0 < δ) (hq : |q| ≤ 1)
    (h : Thick δ y Y t T) :
    ∃ γ : M3, Change γ ∧
      let f := adaptedFrame q x X y Y t T * γ
      f.col 0 = ![1, 0, q / 2] ∧ ∀ i j, |f i j| ≤ 2 * |y * T - Y * t| / δ + 1 := by
  obtain ⟨-, i, j, k, l, hd, hi, hk⟩ := reduce_plane hδ h
  let r := -round (coord x X i j)
  let s := -round (coord x X k l)
  refine ⟨_, change_liftPlane hd r s, ?_, ?_⟩
  · funext a
    fin_cases a <;> simp [adaptedFrame, liftPlane]
  intro a b
  have h0 : 0 ≤ 2 * |y * T - Y * t| / δ := by positivity
  fin_cases b
  · fin_cases a <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, adaptedFrame, liftPlane, abs_div] <;> linarith
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, liftPlane, r] using
      lift_coord (x := x) (X := X) hq h0 hi a
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, liftPlane, s] using
      lift_coord (x := x) (X := X) hq h0 hk a

/-- Assume the integer values of the frame `g`, scaled by a nonzero `τ`, avoid
`(0,1)`. Let `0 < δ ≤ 1`, with `δ² < |det g|` and `6|τ|δ² < 1`. If the first
Gram entry `q` is nonzero and `|q| ≤ δ²`, there is a frame with first column
`(1,0,q/2)` and all entries bounded in absolute value by `2|det g|/δ + 1`.
Its Gram matrix differs from that of `g` by an integral change of frame. -/
theorem bounded_lift {g : M3} {τ δ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g))
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hs : |τ| * (6 * δ ^ 2) < 1) (hd : δ ^ 2 < |g.det|)
    (hne : gram g 0 0 ≠ 0) (hq : |gram g 0 0| ≤ δ ^ 2) :
    ∃ (f γ : M3), Change γ ∧ gram f = pull (gram g) γ ∧
      f.col 0 = ![1, 0, gram g 0 0 / 2] ∧ ∀ i j, |f i j| ≤ 2 * |g.det| / δ + 1 := by
  obtain ⟨x, X, y, Y, t, T, he, hh⟩ := thick_adapted hτ ho hs hd hne hq
  have he' := congrArg Matrix.det he
  rw [gram_det, gram_det, adapted_det, sq_eq_sq_iff_abs_eq_abs] at he'
  have hq' := hq.trans (show δ ^ 2 ≤ 1 by nlinarith)
  obtain ⟨γ, hγ, hc, hb⟩ := reduced_frame (x := x) (X := X) hδ hq' hh
  exact ⟨_, γ, hγ, (pull_mul J _ γ).trans (congrArg (fun a => pull a γ) he),
    hc, fun i j => (hb i j).trans_eq (by rw [he'])⟩

end MathlibExt.Dynamics.IndefiniteValues
