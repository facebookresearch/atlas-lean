/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Card
import Mathlib.Tactic.Linarith

/-! # Counting logarithms in strips and disks -/

public section

open Set Real

namespace Complex

private noncomputable def sheet (w : ℂ) (k : ℤ) : ℂ := log w + k * (2 * π * I)

private lemma sheet_re (w : ℂ) (k : ℤ) : (sheet w k).re = Real.log ‖w‖ := by
  simp [sheet, mul_re, mul_im, Complex.log_re]

private lemma sheet_im (w : ℂ) (k : ℤ) : (sheet w k).im = w.arg + k * (2 * π) := by
  simp [sheet, mul_im, mul_re, Complex.log_im]

private lemma sheet_inj (w : ℂ) : Function.Injective (sheet w) := by
  intro k l h
  have hi := congrArg Complex.im h
  simp only [sheet_im, add_right_inj, mul_left_inj' (by positivity : 2 * π ≠ 0)] at hi
  exact_mod_cast hi

private lemma fiber_eq_image {w : ℂ} (hw : w ≠ 0) (P : ℂ → Prop) :
    {z | exp z = w ∧ P z} = sheet w '' {k | P (sheet w k)} := by
  ext z
  constructor
  · rintro ⟨h, hP⟩
    obtain ⟨k, he⟩ := exp_eq_exp_iff_exists_int.mp (h.trans (exp_log hw).symm)
    change z = sheet w k at he
    exact ⟨k, show P (sheet w k) from he ▸ hP, he.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩).trans (exp_log hw), hk⟩

/-- **Exact logarithm count in a half-open horizontal strip.** Let $w\ne0$ be complex,
$A,B$ real, and $\theta=\arg(w)$ the principal argument. The set of $z$ with $e^z=w$ and
$A<\operatorname{Im}z\le B$ is finite. Its size is the nonnegative part of
$\lfloor(B-\theta)/(2\pi)\rfloor-\lfloor(A-\theta)/(2\pi)\rfloor$.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.4,
Exercise 11.4.4, p. 168, asks for surjectivity onto the nonzero complex numbers and infinitely
many preimages of each. The count with restricted imaginary part is derived here. -/
theorem finite_ncard_exp_fiber_strip {w : ℂ} (hw : w ≠ 0) (A B : ℝ) :
    let S := {z : ℂ | exp z = w ∧ z.im ∈ Ioc A B}
    S.Finite ∧ S.ncard = (⌊(B - w.arg) / (2 * π)⌋ - ⌊(A - w.arg) / (2 * π)⌋).toNat := by
  dsimp only
  rw [fiber_eq_image hw]
  have hp : 0 < 2 * π := by positivity
  have he : {k : ℤ | (sheet w k).im ∈ Ioc A B} =
      Ioc ⌊(A - w.arg) / (2 * π)⌋ ⌊(B - w.arg) / (2 * π)⌋ := by
    ext k
    simp only [mem_ofPred_eq, mem_Ioc, sheet_im, Int.floor_lt, Int.le_floor,
      div_lt_iff₀ hp, le_div_iff₀ hp]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [he, ncard_image_of_injective _ (sheet_inj w), ncard_Ioc, Int.card_Ioc]
  exact ⟨(finite_Ioc _ _).image _, rfl⟩

private lemma sheet_dist_sq (w c : ℂ) (k : ℤ) :
    dist (sheet w k) c ^ 2 = (Real.log ‖w‖ - c.re) ^ 2 + ((sheet w k).im - c.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, sheet_re]; ring

/-- **Exact logarithm count in a closed disk.** Let $w\ne0$ and $c$ be complex, $R$ real,
$D=\log|w|-\operatorname{Re}c$, and $H=\sqrt{R^2-D^2}$. Only finitely many logarithms of $w$
lie in the closed disk of center $c$ and radius $R$. If $|D|>R$ there are none. Otherwise their
number is $\max(0,U+1-L)$, where $U=\lfloor(\operatorname{Im}c+H-\arg w)/(2\pi)\rfloor$
and $L=\lceil(\operatorname{Im}c-H-\arg w)/(2\pi)\rceil$. A tangent point is counted only if
it is a logarithm of $w$.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.4,
Exercise 11.4.4, p. 168, asks for infinitely many logarithms without a disk restriction.
The closed-disk count is derived here. -/
theorem finite_ncard_exp_fiber_closedBall {w : ℂ} (hw : w ≠ 0) (c : ℂ) (R : ℝ) :
    let S := {z : ℂ | exp z = w ∧ z ∈ Metric.closedBall c R}
    let D := Real.log ‖w‖ - c.re
    let H := Real.sqrt (R ^ 2 - D ^ 2)
    S.Finite ∧ S.ncard = if |D| ≤ R then
      (⌊(c.im + H - w.arg) / (2 * π)⌋ + 1 - ⌈(c.im - H - w.arg) / (2 * π)⌉).toNat else 0 := by
  intro S D H
  have hs : S = sheet w '' {k | sheet w k ∈ Metric.closedBall c R} := fiber_eq_image hw _
  have hp : 0 < 2 * π := by positivity
  by_cases h : |D| ≤ R
  · rw [ite_eq_left h, hs]
    have hR := (abs_nonneg D).trans h
    have hd : D ^ 2 ≤ R ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg D) hR).mpr h
    have hH : H ^ 2 = R ^ 2 - D ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hd)
    have he : {k : ℤ | sheet w k ∈ Metric.closedBall c R} =
        Icc ⌈(c.im - H - w.arg) / (2 * π)⌉ ⌊(c.im + H - w.arg) / (2 * π)⌋ := by
      ext k
      simp only [mem_ofPred_eq, Metric.mem_closedBall, mem_Icc, Int.ceil_le, Int.le_floor,
        div_le_iff₀ hp, le_div_iff₀ hp]
      rw [← sq_le_sq₀ dist_nonneg hR, sheet_dist_sq]
      change D ^ 2 + ((sheet w k).im - c.im) ^ 2 ≤ R ^ 2 ↔ _
      have hchord : D ^ 2 + ((sheet w k).im - c.im) ^ 2 ≤ R ^ 2 ↔
          |(sheet w k).im - c.im| ≤ H := by
        rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hH]
        constructor <;> intro hsq <;> linarith only [hsq]
      rw [hchord, abs_le, sheet_im]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [he, ncard_image_of_injective _ (sheet_inj w), ncard_Icc, Int.card_Icc]
    exact ⟨(finite_Icc _ _).image _, rfl⟩
  · rw [ite_eq_right h]
    have he : S = ∅ := by
      rw [hs]; apply image_eq_empty.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hr : dist (sheet w k) c ≤ R := hk
      apply h
      calc |D| = |(sheet w k - c).re| := by rw [sub_re, sheet_re]
           _ ≤ ‖sheet w k - c‖ := abs_re_le_norm _
           _ ≤ R := by simpa only [dist_eq_norm] using hr
    simp [he]

end Complex
