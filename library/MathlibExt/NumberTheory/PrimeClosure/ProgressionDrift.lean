/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.MeshInequality
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Progressions with a slowly changing phase

For naturals `A ≤ B`, a residue class modulo `m > 0` and a real frequency `β`, average the
Fourier sum on `[A,B)` over all shifts in one period. Each shift changes the sum only at the
two ends and through the drift of the real phase.
-/

open Finset
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem boundary (A B i : ℕ) (hab : A ≤ B) (f : ℕ → ℂ) (h : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ x ∈ Ico A B, f x) - ∑ x ∈ Ico A B, f (i + x)‖ ≤ 2 * (i : ℝ) := by
  have h₁ (a : ℕ) : ‖∑ x ∈ range i, f (a + x)‖ ≤ (i : ℝ) := by
    simpa using norm_sum_le_of_le (range i) (f := fun x => f (a + x)) (n := fun _ => 1)
      (fun x _ => h _)
  rw [sum_Ico_add, sum_Ico_eq_sub _ hab, sum_Ico_eq_sub _ (Nat.add_le_add_right hab i),
    sum_range_add _ B i, sum_range_add _ A i]
  convert (norm_sub_le (∑ x ∈ range i, f (A + x)) (∑ x ∈ range i, f (B + x))).trans
    (add_le_add (h₁ A) (h₁ B)) using 2 <;> ring

private theorem shift_bound (A B i : ℕ) (hab : A ≤ B) (f : ℕ → ℂ)
    (h : ∀ n, ‖f n‖ ≤ 1) (β : ℝ) :
    ‖(∑ x ∈ Ico A B, f x * (𝐞 (β * x) : ℂ)) -
      ∑ x ∈ Ico A B, f (i + x) * (𝐞 (β * x) : ℂ)‖ ≤
      i * (2 + 2 * Real.pi * |β| * ((B - A : ℕ) : ℝ)) := by
  let g (x : ℕ) := f x * (𝐞 (β * x) : ℂ)
  have hg (x) : ‖g x‖ ≤ 1 := by simpa [g] using h x
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ Ico A B, g (i + x)) _).trans
    (le_trans (add_le_add (boundary A B i hab g hg)
      (show _ ≤ ((B - A : ℕ) : ℝ) * (2 * Real.pi * (|β| * i)) from ?_)) ?_)
  · rw [← sum_sub_distrib]
    have h₁ (x : ℕ) :
        ‖g (i + x) - f (i + x) * (𝐞 (β * x) : ℂ)‖ ≤ 2 * Real.pi * (|β| * i) := by
      unfold g
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans ?_
      have e : β * ((i + x : ℕ) : ℝ) - β * x = β * i := by push_cast; ring
      simpa only [e, abs_mul, Nat.abs_cast] using norm_fourierChar_sub_le
        (β * ((i + x : ℕ) : ℝ)) (β * x)
    simpa [Nat.card_Ico] using norm_sum_le_of_le (Ico A B) (fun x _ => h₁ x)
  · exact le_of_eq (by ring)

variable {m : ℕ} [NeZero m]

private theorem period (x : ℕ) (r : ZMod m) :
    (∑ i ∈ range m, if ((i + x : ℕ) : ZMod m) = r then (1 : ℂ) else 0) = 1 := by
  have h (i : ℕ) (hi : i ∈ range m) :
      ((i + x : ℕ) : ZMod m) = r ↔ (r - x).val = i := by
    rw [Nat.cast_add, ← eq_sub_iff_add_eq]
    constructor
    · intro he
      rw [← he, ZMod.val_natCast_of_lt (mem_range.mp hi)]
    · intro he
      rw [← he, ZMod.natCast_zmod_val]
  trans ∑ i ∈ range m, if (r - x).val = i then (1 : ℂ) else 0
  · exact sum_congr rfl fun i hi => by simp only [h i hi]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (ZMod.val_lt _))]

/-- For `A ≤ B` and a residue `r` modulo a positive integer `m`, the
Fourier sum of real frequency `β` on the progression in `[A,B)` differs
from one `m`th of the full sum by at most `m(2+2π|β|(B-A))`. -/
public theorem progression_drift (A B : ℕ) (hab : A ≤ B) (r : ZMod m) (β : ℝ) :
    ‖(∑ x ∈ Ico A B with ((x : ℕ) : ZMod m) = r, (𝐞 (β * x) : ℂ)) -
      (∑ x ∈ Ico A B, (𝐞 (β * x) : ℂ)) / m‖ ≤
      m * (2 + 2 * Real.pi * |β| * ((B - A : ℕ) : ℝ)) := by
  let f (n : ℕ) := if (n : ZMod m) = r then (1 : ℂ) else 0
  let g (i : ℕ) := ∑ x ∈ Ico A B, f (i + x) * (𝐞 (β * x) : ℂ)
  have h (n) : ‖f n‖ ≤ 1 := by unfold f; split <;> simp
  have he : ∑ i ∈ range m, g i = ∑ x ∈ Ico A B, (𝐞 (β * x) : ℂ) := by
    unfold g f
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← sum_mul, period, one_mul]
  have h₀ : (∑ x ∈ Ico A B with ((x : ℕ) : ZMod m) = r, (𝐞 (β * x) : ℂ)) = g 0 := by
    simp [sum_filter, g, f, ite_mul]
  rw [h₀, ← he]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_mul_le_mul_left _ hm
  have hc : (m : ℂ) * g 0 = ∑ _i ∈ range m, g 0 := by simp
  rw [← Complex.norm_natCast, ← norm_mul, mul_sub,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m)),
    hc, ← sum_sub_distrib, Complex.norm_natCast]
  let D := 2 + 2 * Real.pi * |β| * ((B - A : ℕ) : ℝ)
  have hi (i : ℕ) (hi : i ∈ range m) : ‖g 0 - g i‖ ≤ m * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hi).le) (by unfold D; positivity))
    simpa only [g, zero_add] using shift_bound A B i hab f h β
  simpa [D] using norm_sum_le_of_le (range m) hi

end MathlibExt.NumberTheory.PrimeClosure
