/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.UniformRefutersDefs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Size
import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-! Growth estimates for quasi-polynomial and subexponential bounds. -/

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted.Internal

open Filter Asymptotics

-- Exponentials dominate polynomials: `C * y ^ K ≤ 2 ^ y` for all large `y`.
private theorem exists_mul_pow_le_two_pow (K C : ℕ) :
    ∃ Y : ℕ, ∀ y, Y ≤ y → C * y ^ K ≤ 2 ^ y := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K (r := 2) one_lt_two).def
    (show (0 : ℝ) < 1 / (C + 1) by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h
  refine ⟨Y, fun y hy => ?_⟩
  have h₁ := hY y hy
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h₁
  have h₂ : (C : ℝ) * (y : ℝ) ^ K ≤ 2 ^ y := by
    have h₃ : ((C : ℝ) + 1) * (y : ℝ) ^ K ≤ 2 ^ y := by
      have := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ C + 1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) y) K]
  exact_mod_cast h₂

-- `2 ^ ℓ + c ≤ 2 ^ (ℓ + c)`.
public theorem two_pow_add_le (ℓ c : ℕ) : 2 ^ ℓ + c ≤ 2 ^ (ℓ + c) := by
  have h₁ : c < 2 ^ c := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

-- Some `J ≥ 1` satisfies `(J * (ℓ + 1)) ^ K + A + P (2 ^ ℓ) ≤ 2 ^ (J * (ℓ + 1))` for every `ℓ`.
public theorem exists_size_param (K A : ℕ) (P : Polynomial ℕ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ ℓ : ℕ, (J * (ℓ + 1)) ^ K + A + P.eval (2 ^ ℓ) ≤ 2 ^ (J * (ℓ + 1)) := by
  obtain ⟨c, e, -, hP⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow P
  obtain ⟨Y, hY⟩ := exists_mul_pow_le_two_pow K 4
  let J := Y + 4 * A + e * (c + 1) + 2
  refine ⟨J, by omega, fun ℓ => ?_⟩
  have hJ : J ≤ J * (ℓ + 1) := Nat.le_mul_of_pos_right J (by omega)
  have h₁ : 4 * (J * (ℓ + 1)) ^ K ≤ 2 ^ (J * (ℓ + 1)) := hY _ (by omega)
  have h₂ : 4 * A ≤ 2 ^ (J * (ℓ + 1)) := by
    have : 4 * A < 2 ^ (4 * A) := Nat.lt_two_pow_self
    have : 2 ^ (4 * A) ≤ 2 ^ (J * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h₃ : 4 * P.eval (2 ^ ℓ) ≤ 2 ^ (J * (ℓ + 1)) := by
    have hp : P.eval (2 ^ ℓ) ≤ 2 ^ ((ℓ + c) * e) :=
      (hP _).trans ((Nat.pow_le_pow_left (two_pow_add_le ℓ c) e).trans_eq (pow_mul ..).symm)
    have hle : (ℓ + c) * e + 2 ≤ J * (ℓ + 1) := by
      have h₅ : (e * (c + 1) + 2) * (ℓ + 1) ≤ J * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      have h₆ : (ℓ + c) * e + 2 ≤ (e * (c + 1) + 2) * (ℓ + 1) := by
        ring_nf; nlinarith [Nat.zero_le (e * c * ℓ), Nat.zero_le e, Nat.zero_le ℓ]
      exact h₆.trans h₅
    calc 4 * P.eval (2 ^ ℓ) ≤ 2 ^ 2 * 2 ^ ((ℓ + c) * e) := by norm_num; omega
      _ = 2 ^ ((ℓ + c) * e + 2) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (J * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) hle
  omega

-- If `1 ≤ K * δ`, `1 ≤ y` and `y ^ K ≤ m`, then `2 ^ y ≤ 2 ^ (m ^ δ)`.
public theorem two_pow_le_two_rpow {δ : ℝ} (hδ : 0 < δ) {K y m : ℕ} (hK : 1 ≤ (K : ℝ) * δ)
    (hy : 1 ≤ y) (hm : y ^ K ≤ m) : (2 : ℝ) ^ y ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  calc (y : ℝ) = (y : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (y : ℝ) ^ ((K : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hy' hK
    _ = ((y : ℝ) ^ K) ^ δ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hδ.le

-- A polynomial in `ℓ` is eventually at most `2 ^ ((ℓ - 1) * ε)`.
private theorem exists_eval_le_two_rpow {ε : ℝ} (hε : 0 < ε) (B : Polynomial ℕ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ((B.eval ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((ℓ : ℝ) - 1) * ε) := by
  obtain ⟨c, e, -, hP⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow B
  set r : ℝ := (2 : ℝ) ^ ε with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) e hr₁).def
    (show (0 : ℝ) < 1 / (2 ^ e * r) by positivity)
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.mp h
  refine ⟨max ℓ₁ c, fun ℓ hℓ => ?_⟩
  have h₁ := hℓ₁ ℓ (le_of_max_le_left hℓ)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h₁
  have hc : c ≤ ℓ := le_of_max_le_right hℓ
  have h₂ : ((B.eval ℓ : ℕ) : ℝ) ≤ 2 ^ e * (ℓ : ℝ) ^ e := by
    have h₄ : B.eval ℓ ≤ (2 * ℓ) ^ e :=
      (hP ℓ).trans (Nat.pow_le_pow_left (by omega) e)
    have h₅ : ((B.eval ℓ : ℕ) : ℝ) ≤ (((2 * ℓ) ^ e : ℕ) : ℝ) := by exact_mod_cast h₄
    simpa [mul_pow] using h₅
  have h₃ : (2 : ℝ) ^ (((ℓ : ℝ) - 1) * ε) = r ^ ℓ / r := by
    rw [mul_comm, Real.rpow_mul (by norm_num), ← hr, Real.rpow_sub hr₀, Real.rpow_natCast,
      Real.rpow_one]
  calc ((B.eval ℓ : ℕ) : ℝ) ≤ 2 ^ e * (ℓ : ℝ) ^ e := h₂
    _ ≤ 2 ^ e * (1 / (2 ^ e * r) * r ^ ℓ) := by gcongr
    _ = r ^ ℓ / r := by field_simp
    _ = _ := h₃.symm

-- A function bounded by `2 ^ B (size N)` for a polynomial `B` is bounded by the rounded
-- subexponential bound `⌈2 ^ (N ^ ε)⌉` up to an additive constant.
public theorem exists_le_subexponentialTime {ε : ℝ} (hε : 0 < ε) (B : Polynomial ℕ)
    (U : ℕ → ℕ) (hU : ∀ N, U N ≤ 2 ^ B.eval N.size) :
    ∃ C : ℕ, ∀ N, U N ≤ subexponentialTime ε N + C := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eval_le_two_rpow hε B
  refine ⟨∑ N ∈ Finset.range (2 ^ ℓ₀), U N, fun N => ?_⟩
  rcases Nat.lt_or_ge N (2 ^ ℓ₀) with hN | hN
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hN)).trans
      (Nat.le_add_left _ _)
  · refine le_add_right ((hU N).trans ?_)
    have hs : ℓ₀ < N.size := Nat.lt_size.mpr hN
    have hN' : 2 ^ (N.size - 1) ≤ N := Nat.lt_size.mp (by omega)
    have h₁ := hℓ₀ N.size hs.le
    have h₂ : (2 : ℝ) ^ (((N.size : ℝ) - 1) * ε) ≤ (N : ℝ) ^ ε := by
      have : ((N.size : ℝ) - 1) = ((N.size - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN') hε.le
    have h₃ : ((2 ^ B.eval N.size : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) ^ ε) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h₁.trans h₂)
    exact_mod_cast h₃.trans (Nat.le_ceil _)

end Cslib.UniformRefutersWanted.Internal
