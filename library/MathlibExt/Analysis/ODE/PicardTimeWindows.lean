/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time windows in the rectangle proof of Picard's theorem -/

public section

open Set Metric
open scoped NNReal

namespace ODE

-- Both the field bound and the Lipschitz bound are forced by values on the state interval.
private theorem affine_bounds {a b t y h : ℝ} (hh : 0 < h) {R M K : ℝ≥0} (hR : 0 < (R : ℝ))
    (H : IsPicardLindelof (fun _ z : ℝ => a * z + b)
      (⟨t, by constructor <;> linarith⟩ : Icc (t - h) (t + h)) y R 0 M K) :
    |a * y + b| + |a| * R ≤ M ∧ |a| ≤ K := by
  have ht : t ∈ Icc (t - h) (t + h) := by constructor <;> linarith
  have hp : y + R ∈ closedBall y (R : ℝ) := by simp [mem_closedBall]
  have hn : y - R ∈ closedBall y (R : ℝ) := by simp [mem_closedBall]
  have h₁ := H.norm_le t ht _ hp
  have h₂ := H.norm_le t ht _ hn
  simp only [Real.norm_eq_abs] at h₁ h₂
  have hK := (H.lipschitzOnWith t ht).dist_le_mul _ hp y (mem_closedBall_self R.coe_nonneg)
  simp only [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg R.coe_nonneg] at hK
  rw [show a * (y + ↑R) + b - (a * y + b) = a * ↑R by ring, abs_mul,
    abs_of_nonneg R.coe_nonneg] at hK
  refine ⟨?_, le_of_mul_le_mul_right hK hR⟩
  have hp' := abs_le.mp h₁
  have hn' := abs_le.mp h₂
  rcases le_total 0 (a * y + b) with hy | hy <;> rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg hy, abs_of_nonneg ha]; linarith only [hp'.2]
  · rw [abs_of_nonneg hy, abs_of_nonpos ha]; linarith only [hn'.2]
  · rw [abs_of_nonpos hy, abs_of_nonneg ha]; linarith only [hn'.1]
  · rw [abs_of_nonpos hy, abs_of_nonpos ha]; linarith only [hp'.1]

private theorem affine_picard {a b t y h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    (hsize : h * (|a * y + b| + 2 * |a| * r) ≤ r) :
    IsPicardLindelof (fun _ z : ℝ => a * z + b)
      (⟨t, by constructor <;> linarith⟩ : Icc (t - h) (t + h)) y ⟨r, hr⟩ 0
      ⟨|a * y + b| + |a| * r, by positivity⟩ ⟨|a|, abs_nonneg a⟩ := by
  constructor
  · intro _ _
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    change |a * z + b - (a * w + b)| ≤ |a| * |z - w|
    rw [show a * z + b - (a * w + b) = a * (z - w) by ring, abs_mul]
  · exact fun _ _ => continuousOn_const
  · intro _ _ z hz
    have hz' : |z - y| ≤ r := hz
    change |a * z + b| ≤ |a * y + b| + |a| * r
    calc
      _ = |a * y + b + a * (z - y)| := by congr 1; ring
      _ ≤ |a * y + b| + |a * (z - y)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hz' (abs_nonneg a)) _
  · change (|a * y + b| + |a| * r) * max (t + h - t) (t - (t - h)) ≤ r - 0
    rw [show t + h - t = h by ring, show t - (t - h) = h by ring, max_self, sub_zero]
    nlinarith [mul_nonneg (mul_nonneg hh.le (abs_nonneg a)) hr]

/-- **Sharp Picard rectangle time windows for an affine scalar field.**
Consider $y'=ay+b$ with $a\ne0$, initial time $t$, initial value $y_0$, and positive time
half-width $h$. On $[t-h,t+h]$ one can choose a Picard rectangle of state radius $R\ge h$,
field bound $M>0$, and state Lipschitz bound $K$, centered at $y_0$, satisfying
$h(M+KR)\le R$ if and only if $2h|a|<1$, or $2h|a|=1$ and $ay_0+b=0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §6.3, proof of
Theorem 6.3.2, p. 247, gives the rectangle step estimate. Example 6.3.3, p. 250, and
Exercise 6.3.7, p. 252, leave the radius choice for $y'=y$ and $0<h<1/2$ as an exercise.
The affine criterion, its converse and its boundary case are derived here. -/
theorem exists_picard_rectangle_affine_iff {a : ℝ} (ha : a ≠ 0) (b t y₀ : ℝ) {h : ℝ}
    (hh : 0 < h) :
    (∃ R M K : ℝ≥0, 0 < M ∧ h ≤ R ∧ h * ((M : ℝ) + K * R) ≤ R ∧
      IsPicardLindelof (fun _ z : ℝ => a * z + b)
        (⟨t, by constructor <;> linarith⟩ : Icc (t - h) (t + h)) y₀ R 0 M K) ↔
    2 * h * |a| < 1 ∨ 2 * h * |a| = 1 ∧ a * y₀ + b = 0 := by
  constructor
  · rintro ⟨R, M, K, _, hR, hsize, H⟩
    have hr := hh.trans_le hR
    obtain ⟨hM, hK⟩ := affine_bounds hh hr H
    have hb : h * |a * y₀ + b| + (2 * h * |a|) * R ≤ R := by
      nlinarith [mul_le_mul_of_nonneg_left hM hh.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hr.le) hh.le]
    have hle : 2 * h * |a| ≤ 1 := le_of_mul_le_mul_right (b := 2 * h * |a|) (c := 1)
      (by nlinarith [mul_nonneg hh.le (abs_nonneg (a * y₀ + b))] : _ * (R : ℝ) ≤ _) hr
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩
      rw [heq, one_mul] at hb
      apply abs_eq_zero.mp
      by_contra! hn
      nlinarith [mul_pos hh (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn))]
  · intro H
    obtain ⟨r, hr, hs⟩ : ∃ r : ℝ, h ≤ r ∧ h * (|a * y₀ + b| + 2 * |a| * r) ≤ r := by
      rcases H with hlt | ⟨heq, hz⟩
      · let r := max h (h * |a * y₀ + b| / (1 - 2 * h * |a|))
        have hbound : h * |a * y₀ + b| ≤ r * (1 - 2 * h * |a|) :=
          (div_le_iff₀ (sub_pos.mpr hlt)).mp (le_max_right _ _)
        exact ⟨r, le_max_left _ _, by nlinarith [hbound]⟩
      · refine ⟨h, le_rfl, ?_⟩
        rw [hz, abs_zero, zero_add]
        nlinarith [congrArg (· * h) heq]
    have hpos := hh.trans_le hr
    refine ⟨⟨r, hpos.le⟩, ⟨|a * y₀ + b| + |a| * r, by positivity⟩, ⟨|a|, abs_nonneg a⟩,
      ?_, hr, ?_, affine_picard hh hpos.le hs⟩
    · change 0 < |a * y₀ + b| + |a| * r
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (abs_pos.mpr ha) hpos)
    · change h * (|a * y₀ + b| + |a| * r + |a| * r) ≤ r
      linarith only [hs]

end ODE
