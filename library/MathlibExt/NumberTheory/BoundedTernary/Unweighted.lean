/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignCoefficients
public import MathlibExt.NumberTheory.BoundedTernary.MainTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Unweighted sums of real character coefficients

For `1 ≤ Y ≤ X`, cutting the character variable at `Y` leaves at most `⌊X/Y⌋` outer
terms in the discarded part. Each costs at most twice the prefix sum bound. This also
gives positivity of the value at one for each fixed sign character.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.SignCharacter

open Finset Real ArithmeticFunction

variable (ψ : SignCharacter) {X Y : ℕ} {Q : ℝ}

private lemma zero_discrepancy (X : ℕ) : discrepancy 0 X = 0 := by
  have hf : {x ∈ Icc 1 X | ¬x = 0} = Icc 1 X :=
    filter_eq_self.mpr fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1
  simp [discrepancy, series, natCoe_apply, zeta_apply, sum_ite, hf, Nat.card_Icc]

private lemma short_part (hy : Y ≤ X) :
    |series (cut ψ.seq Y * ↑zeta : ArithmeticFunction ℝ) 0 X -
      X * series ψ.value 1 Y| ≤ Y := by
  have h := main_term (cut ψ.seq Y) le_rfl zero_lt_one (fun _ h => cut_zero ψ.seq h)
    (Y := Y) (Z := 1) (by decide) (X := X) (by simpa using hy)
  have he : series (cut ψ.seq Y) 1 X = series ψ.value 1 Y := by
    rw [series_cut, min_eq_right hy]
    simp only [series, seq_apply]
  rw [zero_discrepancy, he, zero_mul, sub_zero, sub_zero, one_mul, rpow_one, Nat.cast_one,
    one_rpow, mul_one] at h
  refine h.trans ?_
  have hu : mass (cut ψ.seq Y) 0 X = mass ψ.seq 0 Y := by
    let f : ArithmeticFunction ℝ := ⟨fun d => |ψ.seq d|, by simp⟩
    have h' := series_cut f 0 X Y
    rw [min_eq_right hy] at h'
    simpa [f, mass, cut, apply_ite abs] using h'
  rw [hu]
  unfold mass series
  simp only [neg_zero, rpow_zero, mul_one, seq_apply]
  simpa [Nat.card_Icc] using sum_le_sum (s := Icc 1 Y) (fun d _ => ψ.abs_value d)

private lemma long_part (h : BoundedSums ψ.value Q) (hy : 0 < Y) (X : ℕ) :
    |series ψ.coeff 0 X - series (cut ψ.seq Y * ↑zeta : ArithmeticFunction ℝ) 0 X| ≤
      2 * Q * (X : ℝ) / Y := by
  have hq : 0 ≤ Q := (abs_nonneg _).trans (h 0)
  have hh : BoundedSums ψ.seq Q := by simpa only [BoundedSums, seq_apply] using h
  rw [coeff, mul_comm (cut ψ.seq Y), ← series_sub, ← mul_sub, series_mul]
  let f (d : ℕ) := (↑zeta : ArithmeticFunction ℝ) d * (d : ℝ) ^ (-(0 : ℝ)) *
    series (ψ.seq - cut ψ.seq Y : ArithmeticFunction ℝ) 0 (X / d)
  have e : ∑ d ∈ Icc 1 X, f d = ∑ d ∈ Icc 1 (X / Y), f d := by
    symm
    refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self _ _)) fun i hi hi' => ?_
    have hz : X / i ≤ Y := by
      by_contra! he
      have h₁ := (Nat.le_div_iff_mul_le (mem_Icc.mp hi).1).mp he.le
      exact hi' (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (Nat.le_div_iff_mul_le hy).mpr
        (by rwa [mul_comm])⟩)
    unfold f
    rw [series_sub, series_cut, min_eq_left hz, sub_self, mul_zero]
  change |∑ d ∈ Icc 1 X, f d| ≤ _
  rw [e]
  have hb (d) (hd : d ∈ Icc 1 (X / Y)) : |f d| ≤ 2 * Q := by
    have hd₀ := Nat.ne_of_gt (mem_Icc.mp hd).1
    unfold f
    rw [series_sub, series_cut, natCoe_apply, zeta_apply_ne hd₀]
    simpa using
      hh.tail (show (0 : ℝ) ≤ 0 by simp) (min_le_left (X / d) Y)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < (Y : ℝ))).mpr
    (by exact_mod_cast Nat.div_mul_le_self X Y)) (by positivity)

/-- For `1 ≤ Y ≤ X` and character prefix sums bounded by `Q`, the sum of its
divisor sums through `X` differs from `X L(1)` by at most `Y + 4Q X/Y`. -/
public theorem summatory_error (h : BoundedSums ψ.value Q) (hy : 0 < Y) (hx : Y ≤ X) :
    |(∑ m ∈ Icc 1 X, ψ.coeff m) - X * ψ.L 1| ≤ Y + 4 * Q * X / Y := by
  have hq : 0 ≤ Q := (abs_nonneg _).trans (h 0)
  have h₁ := ψ.long_part h hy X
  have h₂ := ψ.short_part hx
  have h₃ : |(X : ℝ) * series ψ.value 1 Y - X * ψ.L 1| ≤ 2 * Q * X / Y := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (ψ.remainder h zero_lt_one Y) (Nat.cast_nonneg X)).trans ?_
    rw [rpow_neg_one, ← div_eq_mul_inv, ← mul_div_assoc, mul_comm (X : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; omega)
  have he : ∑ m ∈ Icc 1 X, ψ.coeff m = series ψ.coeff 0 X := by simp [series]
  rw [he]
  have h₄ := (abs_sub_le _ _ _).trans (add_le_add h₁ ((abs_sub_le _ _ _).trans
    (add_le_add h₂ h₃)))
  exact h₄.trans_eq (by ring)

/-- The value at one of a nonprincipal sign character is strictly positive. -/
public theorem L_one_pos : 0 < ψ.L 1 := by
  by_contra! h
  have h' : 0 < -ψ.L 1 := neg_pos.mpr (lt_of_le_of_ne h ψ.L_one_ne)
  obtain ⟨Y, hy⟩ := exists_nat_gt ((1 + 4 * (ψ.q : ℝ)) / (-ψ.L 1))
  have hY : 0 < (Y : ℝ) := lt_trans (by positivity) hy
  have hp : 0 < Y := by exact_mod_cast hY
  rw [div_lt_iff₀ h'] at hy
  have ht := (le_abs_self _).trans (ψ.summatory_error ψ.bounded hp
    (Nat.le_mul_of_pos_right Y hp))
  push_cast at ht
  rw [show 4 * (ψ.q : ℝ) * (Y * (Y : ℝ)) / Y = 4 * ψ.q * Y by field_simp] at ht
  have ha := sum_nonneg (s := Icc 1 (Y * Y)) (fun n _ => ψ.coeff_nonneg n)
  linarith [mul_lt_mul_of_pos_right hy hY]

end MathlibExt.NumberTheory.BoundedTernary.SignCharacter
