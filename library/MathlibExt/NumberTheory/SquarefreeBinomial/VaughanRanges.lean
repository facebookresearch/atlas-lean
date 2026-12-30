/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.FactorWeights
public import Mathlib.Analysis.Complex.Basic

/-!
# Product ranges in Vaughan's identity

After changing the order of summation the three terms have the same product
restriction. For fixed first factor `x`, the second factor ranges from just
above `P/x` up to and including `2P/x`.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- Restrict a sequence to the integers in `(P,2P]`, extending by zero. -/
noncomputable def window (P : ℕ) (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ Ioc P (2 * P) then z n else 0

/-- A bilinear sum with first factors in `T`, second factors in `[1,2P]`,
and product restricted to `(P,2P]`. -/
noncomputable def boxSum (P : ℕ) (T : Finset ℕ) (A B : ℕ → ℝ) (z : ℕ → ℂ) : ℂ :=
  ∑ x ∈ T, ∑ y ∈ Icc 1 (2 * P), (A x : ℂ) * B y * window P z (x * y)

private lemma reindex (P : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ n ∈ Ioc P (2 * P), ∑ x ∈ n.divisors, f x (n / x) =
      ∑ x ∈ Icc 1 (2 * P), ∑ y ∈ Icc 1 (2 * P),
        if x * y ∈ Ioc P (2 * P) then f x y else 0 := by
  simp only [← sum_filter]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun v _ => ⟨v.2, v.1 / v.2⟩) (fun w _ => ⟨w.1 * w.2, w.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, x⟩ h
    obtain ⟨hn, hx⟩ := mem_sigma.mp h
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx)
    have hp := Nat.pos_of_mem_divisors hx
    have hle := (mem_Ioc.mp hn).2
    have hdiv : 0 < n / x := Nat.div_pos (Nat.divisor_le hx) hp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.divisor_le hx).trans hle⟩, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hdiv, (Nat.div_le_self _ _).trans hle⟩, by simpa only [he] using hn⟩⟩
  · rintro ⟨x, y⟩ h
    have hn := (mem_filter.mp (mem_sigma.mp h).2).2
    exact mem_sigma.mpr ⟨hn, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      (Nat.zero_le P |>.trans_lt (mem_Ioc.mp hn).1).ne'⟩⟩
  · rintro ⟨n, x⟩ h
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)
    simp only [he]
  · rintro ⟨x, y⟩ h
    have hx : 0 < x := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp only [Nat.mul_div_cancel_left y hx]
  · intros
    rfl

/-- The sum of the von Mangoldt function times any complex sequence over
`(P,2P]`, given a decomposition as in `vaughan_weights` for `n > U` and
`U ≤ P`. Each of the three terms has the same product restriction. -/
theorem vaughan_split {U P : ℕ} (hU : U ≤ P) (z : ℕ → ℂ) {A B C D : ℕ → ℝ}
    (hw : ∀ n > U, Λ n = ∑ m ∈ n.divisors,
      (A m * Real.log (n / m : ℕ) - B m + C m * D (n / m))) :
    ∑ n ∈ Ioc P (2 * P), (Λ n : ℂ) * z n =
      boxSum P (Icc 1 (2 * P)) A (fun y => Real.log y) z -
      boxSum P (Icc 1 (2 * P)) B (fun _ => 1) z + boxSum P (Icc 1 (2 * P)) C D z := by
  let f (x y : ℕ) : ℂ := ((A x : ℂ) * Real.log y - B x + (C x : ℂ) * D y) * z (x * y)
  refine Eq.trans ?_ ((reindex P f).trans ?_)
  · refine sum_congr rfl fun n hn => ?_
    rw [hw n (hU.trans_lt (mem_Ioc.mp hn).1), Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    simp only [f, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx), Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
  · unfold boxSum
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [window, f]
    split <;> simp [add_mul, sub_mul]

/-- For a positive first factor the product condition gives an interval
with endpoints computed by natural division. -/
theorem window_interval (P : ℕ) {x : ℕ} (hx : 0 < x) (b z : ℕ → ℂ) :
    ∑ y ∈ Icc 1 (2 * P), b y * window P z (x * y) =
      ∑ y ∈ Ioc (P / x) (2 * P / x), b y * z (x * y) := by
  simp only [window, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_Icc, mem_Ioc, Nat.div_lt_iff_lt_mul hx, Nat.le_div_iff_mul_le hx,
    mul_comm y x]
  refine and_iff_right_of_imp fun h => ?_
  have hy : 0 < y := Nat.pos_of_mul_pos_left ((Nat.zero_le P).trans_lt h.1)
  exact ⟨hy, (Nat.le_mul_of_pos_left y hx).trans h.2⟩

end MathlibExt.NumberTheory.SquarefreeBinomial
