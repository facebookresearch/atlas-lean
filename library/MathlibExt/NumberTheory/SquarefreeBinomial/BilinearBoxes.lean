/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.FactorCancellation
public import MathlibExt.NumberTheory.SquarefreeBinomial.VaughanRanges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear cancellation on a dyadic range of first factors

For `X ≤ i < j < 2X`, the two product conditions on the second factor
intersect in `(P/i, 2P/j]`. The unrestricted second factor can be
truncated at `2P/X` before applying Cauchy–Schwarz.
-/

public section

open Finset
open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma pair_window {P X i j : ℕ} (hx : 0 < X) (hi : X ≤ i) (hij : i < j)
    (z : ℕ → ℂ) :
    ∑ y ∈ Icc 1 (2 * P / X), window P z (i * y) * conj (window P z (j * y)) =
      ∑ y ∈ Ioc (P / i) (2 * P / j), z (i * y) * conj (z (j * y)) := by
  have he (y : ℕ) :
      window P z (i * y) * conj (window P z (j * y)) =
        if P < i * y ∧ j * y ≤ 2 * P then z (i * y) * conj (z (j * y)) else 0 := by
    have h := Nat.mul_le_mul_right y hij.le
    simp only [window, mem_Ioc]
    by_cases hy : P < i * y ∧ j * y ≤ 2 * P
    · simp [hy, h.trans hy.2, hy.1.trans_le h]
    · by_cases hi : P < i * y
      · have hj : ¬j * y ≤ 2 * P := fun hh => hy ⟨hi, hh⟩
        simp [hj]
      · simp [hi]
  simp_rw [he]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_Icc, mem_Ioc, Nat.div_lt_iff_lt_mul (hx.trans_le hi),
    Nat.le_div_iff_mul_le (hx.trans_le hi |>.trans hij), Nat.le_div_iff_mul_le hx,
    mul_comm y]
  refine and_iff_right_of_imp fun h => ?_
  exact ⟨Nat.pos_of_mul_pos_left ((Nat.zero_le P).trans_lt h.1),
    (Nat.mul_le_mul_right _ (hi.trans hij.le)).trans h.2⟩

private lemma restrict_second {P X : ℕ} (hx : 0 < X) {T : Finset ℕ} (ht : T ⊆ Ico X (2 * X))
    (A B : ℕ → ℝ) (z : ℕ → ℂ) :
    boxSum P T A B z = ∑ y ∈ Icc 1 (2 * P / X), (B y : ℂ) *
      ∑ i ∈ T, (A i : ℂ) * window P z (i * y) := by
  unfold boxSum
  simp_rw [mul_sum]
  rw [sum_comm]
  have hsub : Icc 1 (2 * P / X) ⊆ Icc 1 (2 * P) :=
    Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  rw [← sum_subset hsub (f := fun y => ∑ x ∈ T, (A x : ℂ) * B y * window P z (x * y))]
  · exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  · intro y hy hn
    have hy' : 2 * P < y * X := (Nat.div_lt_iff_lt_mul hx).mp
      (lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hy).1, h⟩))
    refine sum_eq_zero fun i hi => ?_
    have h : 2 * P < i * y := by
      rw [mul_comm i y]; exact hy'.trans_le (Nat.mul_le_mul_left _ (mem_Ico.mp (ht hi)).1)
    simp [window, h.not_ge]

/-- On a finite set of first factors in `[X,2X)` up to `M`, suppose
`X > 0`, `Q > 0` and `Q² ≤ X`. For coefficients bounded by `L ≥ 0`
on the first set and on `[1,2P]`, and a sequence of norm at most one
satisfying `FactorCancellation P M Q`, the sum is bounded by `4L²P/Q`. -/
theorem box_bound {P M X : ℕ} {Q L : ℝ} {z : ℕ → ℂ} (hz : FactorCancellation P M Q z)
    (hn : ∀ n, ‖z n‖ ≤ 1) (hl : 0 ≤ L) (hq : 0 < Q) (hx : 0 < X) (hX : Q ^ 2 ≤ X)
    {T : Finset ℕ} (ht : T ⊆ Ico X (2 * X)) (ht' : T ⊆ Icc 1 M)
    {A B : ℕ → ℝ} (ha : ∀ i ∈ T, |A i| ≤ L) (hb : ∀ y ∈ Icc 1 (2 * P), |B y| ≤ L) :
    ‖boxSum P T A B z‖ ≤ 4 * L ^ 2 * P / Q := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have hs : ((Icc 1 (2 * P / X)).card : ℝ) ≤ 2 * (P / (X : ℝ)) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, ← mul_div_assoc]
    simpa using Nat.cast_div_le (α := ℝ) (m := 2 * P) (n := X)
  have ht₁ : (T.card : ℝ) ≤ X := by
    have hh := card_le_card ht
    rw [Nat.card_Ico, two_mul, Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  rw [restrict_second hx ht]
  refine (bilinear_bound _ _ (fun i y => (A i : ℂ) * window P z (i * y))
    (fun y => (B y : ℂ)) hl hl zero_le_one hq hs ht₁ hX ?_ ?_ ?_).trans (le_of_eq ?_)
  · intro y hy
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb y (Icc_subset_Icc le_rfl (Nat.div_le_self _ _) hy)
  · intro i hi y _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (ha i hi)
    unfold window
    split
    · exact hn _
    · simp
  · intro i hi j hj hij
    have hi₁ := (mem_Ico.mp (ht hi)).1
    have he (y : ℕ) :
        (A i : ℂ) * window P z (i * y) * conj ((A j : ℂ) * window P z (j * y)) =
        ((A i : ℂ) * A j) * (window P z (i * y) * conj (window P z (j * y))) := by
      rw [map_mul, Complex.conj_ofReal]; ring
    simp_rw [he]
    rw [← mul_sum, pair_window hx hi₁ hij z, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := hz.pair i (ht' hi) j hij (mem_Icc.mp (ht' hj)).2 _ (2 * P / j) le_rfl
      (Nat.div_le_div_left hij.le (hx.trans_le hi₁))
    rw [mul_one, mul_div_assoc, sq L]
    refine mul_le_mul (mul_le_mul (ha i hi) (ha j hj) (abs_nonneg _) hl) (h.trans ?_)
      (norm_nonneg _) (by positivity)
    gcongr
  · field_simp
    ring

end MathlibExt.NumberTheory.SquarefreeBinomial
