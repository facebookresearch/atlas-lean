/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.PrimeEstimate
public import MathlibExt.NumberTheory.Kloosterman.StationaryCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Complete sums with a unit coefficient

For a prime `p` and exponent `d ≥ 1`, assume an injective complex additive character
modulo `p^d` and a unit inverse coefficient. Exponent one uses the prime estimate.
For odd `p` and `d ≥ 2`, quadratic averaging removes the loss from rounding half
the exponent. At two, use the trivial bound for exponents two and three and count
stationary units for larger exponents.
-/

namespace MetaMathlibExt.Kloosterman

open Finset

/-- The trivial bound for a complete sum modulo any positive natural number
with any complex additive character and any coefficients. -/
public theorem norm_complete_le_card {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)
    (a b : ZMod N) : ‖complete ψ a b‖ ≤ N := by
  unfold complete
  refine (norm_sum_le _ _).trans ?_
  have h := Fintype.card_le_of_injective (Units.val : (ZMod N)ˣ → ZMod N) Units.val_injective
  rw [ZMod.card] at h
  simp only [AddChar.norm_apply, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast h

private theorem two_bound {d : ℕ} (hd : 4 ≤ d) :
    4 * (2 : ℝ) ^ (d - d / 2) ≤ (d + 1 : ℝ) * Real.sqrt (2 ^ d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  rcases eq_or_lt_of_le hd with rfl | h
  · norm_num
  have he : 2 ^ ((d - d / 2) * 2) ≤ (2 : ℝ) ^ (d + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (4 : ℝ))).trans ?_
  rw [pow_succ (2 : ℝ) d, ← mul_assoc, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : (5 : ℝ) ≤ d := by exact_mod_cast h
  nlinarith

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

private theorem norm_complete_odd (ψ : AddChar (ZMod (p ^ d)) ℂ) (hψ : ψ.IsPrimitive)
    (a b : ZMod (p ^ d)) (hb : IsUnit b) (hp : p ≠ 2) (hd : 2 ≤ d) :
    ‖complete ψ a b‖ ≤ 2 * Real.sqrt ((p : ℝ) ^ d) := by
  let m := d / 2
  let k := d - m
  have hk : k < d := by unfold k m; omega
  have hkm : k + m = d := by unfold k m; omega
  have hmp : m * 2 ≤ d := by unfold m; omega
  have hz (i : ℕ) (hi : d ≤ i) : (p : ZMod (p ^ d)) ^ i = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p hi
  have he := stationary_quadratic ψ hψ a b (p ^ k) (p ^ m)
    (by rw [← pow_mul]; exact hz _ (by omega))
    (by rw [← pow_mul]; exact hz _ (by unfold m; omega))
    (by rw [← pow_add]; exact hz _ hkm.ge) ((isUnit_two hp).mul hb)
  have hc := card_stationary a b hb hk
  have hker := card_translation_kernel (h := p ^ (m * 2))
    (pow_dvd_pow p hmp) (0 : ZMod (p ^ d))
  simp only [hp, ↓reduceIte] at hc
  simp only [sub_zero, Nat.cast_pow, pow_mul] at hker
  rw [ZMod.card, Nat.cast_pow] at he
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (NeZero.pos p)
  apply le_of_mul_le_mul_left _ (pow_pos hpos d)
  refine he.trans ?_
  calc
    _ ≤ (2 * p ^ k : ℝ) * Real.sqrt ((p : ℝ) ^ d * ((p : ℝ) ^ m) ^ 2) := by
      gcongr
      · exact_mod_cast hc
      · exact_mod_cast hker
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      conv_rhs => lhs; rw [← hkm, pow_add]
      ring

/-- For a positive prime power and an injective complex additive character, the complete
sum with unit inverse coefficient is bounded by the square root of the modulus times
one more than its exponent. -/
public theorem norm_complete_unit (ψ : AddChar (ZMod (p ^ d)) ℂ) (hψ : Function.Injective ψ)
    (a b : ZMod (p ^ d)) (hb : IsUnit b) :
    ‖complete ψ a b‖ ≤ ((d : ℝ) + 1) * Real.sqrt ((p : ℝ) ^ d) := by
  have hd := NeZero.pos d
  by_cases hd1 : d = 1
  · subst d
    have : Fact (p ^ 1).Prime := ⟨by simpa using (Fact.out : p.Prime)⟩
    simpa only [Nat.cast_pow, Nat.cast_one, one_add_one_eq_two] using
      norm_complete_prime ψ a b hψ (Or.inr hb.ne_zero)
  have hprim : ψ.IsPrimitive := by
    intro c hc h
    apply hc
    apply hψ
    simpa [AddChar.mulShift_apply] using congrArg (fun χ : AddChar (ZMod (p ^ d)) ℂ ↦ χ 1) h
  by_cases hp : p = 2
  · subst p
    by_cases hd4 : 4 ≤ d
    · let k := d - d / 2
      have hz : ((2 : ZMod (2 ^ d)) ^ k) ^ 2 = 0 := by
        rw [← pow_mul, ← Nat.cast_ofNat (R := ZMod (2 ^ d)) (n := 2),
          ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow 2 (by unfold k; omega)
      refine (norm_complete_stationary ψ hprim a b _ hz).trans ?_
      have hc := card_stationary a b hb (show k < d by unfold k; omega)
      simp only [ite_true, Nat.cast_ofNat] at hc
      rw [Nat.cast_ofNat]
      exact le_trans (by exact_mod_cast hc) (two_bound hd4)
    refine (norm_complete_le_card ψ a b).trans ?_
    push_cast
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> norm_num
  refine (norm_complete_odd ψ hprim a b hb hp (by omega)).trans ?_
  gcongr
  exact_mod_cast (show 2 ≤ d + 1 by omega)

end MetaMathlibExt.Kloosterman
