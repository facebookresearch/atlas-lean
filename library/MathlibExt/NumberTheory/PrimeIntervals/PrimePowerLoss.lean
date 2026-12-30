/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.DigammaPairing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss from proper prime powers in a short interval

At each exponent at least two, the square roots of the powers of positive
integers are spaced at least one apart. This bounds the contribution of
proper powers to the von Mangoldt sum weighted by a tent.
-/

open Real
open ArithmeticFunction hiding log

namespace MetaMathlibExt.PrimeIntervals

open Tent

variable {n d a x σ : ℝ}

private theorem sqrt_pow_gap {p q k : ℕ} (hp : 0 < p) (hpq : p < q) (hk : 2 ≤ k) :
    √((p : ℝ) ^ k) + 1 ≤ √((q : ℝ) ^ k) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hu : 1 ≤ √((p : ℝ) ^ j) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using one_le_pow₀ h1 (n := j))
  calc
    _ ≤ ((p : ℝ) + 1) * √((p : ℝ) ^ j) := by rw [add_mul, one_mul]; gcongr
    _ ≤ _ := by gcongr

private theorem power_card_bound (hn : 1 ≤ n) (hd : 0 < d)
    {S : Finset ℕ} (hS : ∀ m ∈ S, ∃ p k : ℕ, 0 < p ∧ 2 ≤ k ∧ p ^ k = m ∧
      k ≤ 3 * log (n + d) ∧ n < √(m : ℝ) ∧ √(m : ℝ) < n + d) :
    (S.card : ℝ) ≤ 3 * log (n + d) * (d + 1) := by
  classical
  choose! p k hp hk he hk' hlo hhi using hS
  let b (m : ℕ) := ⌊√(m : ℝ) - n⌋₊
  let J := ⌊3 * log (n + d)⌋₊
  have hlt (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (heq : k u = k v)
      (hlt : p u < p v) : b u < b v := by
    have hg := sqrt_pow_gap (hp u hu) hlt (hk u hu)
    have hgu : (p u : ℝ) ^ k u = u := by exact_mod_cast he u hu
    have hgv : (p v : ℝ) ^ k u = v := by rw [heq]; exact_mod_cast he v hv
    rw [hgu, hgv] at hg
    apply Nat.le_floor
    rw [Nat.cast_succ]
    have h := Nat.floor_le (sub_nonneg.mpr (hlo u hu).le)
    unfold b
    linarith
  have hcard : S.card ≤ ((Finset.Icc 1 J) ×ˢ (Finset.range (⌊d⌋₊ + 1))).card := by
    apply Finset.card_le_card_of_injOn (fun m => (k m, b m))
    · intro m hm
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_trans (by decide : 1 ≤ 2) (hk m hm), Nat.le_floor (hk' m hm)⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hhi m hm])))⟩
    · intro u hu v hv huv
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj huv
      rcases lt_trichotomy (p u) (p v) with h | h | h
      · exact ((hlt u v hu hv h₁ h).ne h₂).elim
      · exact (he u hu).symm.trans (by rw [h, h₁, he v hv])
      · exact ((hlt v u hv hu h₁.symm h).ne h₂.symm).elim
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range] at hcard
  have hj : 0 ≤ 3 * log (n + d) := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  apply (Nat.cast_le (α := ℝ) |>.mpr hcard).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (Nat.floor_le hj) (add_le_add_left (Nat.floor_le hd.le) 1)
    (by positivity) hj

private theorem primeTerm_support (hn : 1 ≤ n) (hd : 0 < d) (ha : 0 < a)
    (hl : x - a = 2 * log n) (hu : x + a = 2 * log (n + d))
    (hs : 1 / 2 ≤ σ)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ (p : ℝ) < (n + d) ^ 2)
    (m : ℕ) (hm : primeTerm a σ x m ≠ 0) :
    primeTerm a σ x m ≤ log (n + d) / n ∧
      ∃ p k : ℕ, 0 < p ∧ 2 ≤ k ∧ p ^ k = m ∧ k ≤ 3 * log (n + d) ∧
        n < √(m : ℝ) ∧ √(m : ℝ) < n + d := by
  have hn0 : 0 < n := by linarith
  have hΛ : Λ m ≠ 0 := fun h0 => hm (by rw [primeTerm, h0, zero_mul, zero_mul])
  have ht : |x - log m| < a := lt_of_not_ge fun h0 =>
    hm (by rw [primeTerm, tent_eq_zero ha h0, mul_zero])
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast he ▸ pow_pos hp.pos k
  obtain ⟨h1, h2⟩ := abs_lt.mp ht
  have hm1 : n ^ 2 < (m : ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hm0, Real.log_pow]
    push_cast
    linarith
  have hm2 : (m : ℝ) < (n + d) ^ 2 := by
    rw [← Real.log_lt_log_iff hm0 (by positivity), Real.log_pow]
    push_cast
    linarith
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have he1 : k = 1 := by omega
    rw [he1, pow_one] at he
    exact h ⟨m, he ▸ hp, hm1, hm2⟩
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog : 2 / 3 < log p :=
    (show 2 / 3 < log 2 by linarith [Real.log_two_gt_d9]).trans_le
      (Real.log_le_log (by norm_num) hp2)
  have he' : log m = k * log p := by rw [← he, Nat.cast_pow, Real.log_pow]
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk2
  constructor
  · have hlp : Λ m ≤ log (n + d) := by
      rw [← he, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
      nlinarith
    have hex : Real.exp (-σ * log m) ≤ 1 / n := by
      rw [neg_mul, Real.exp_neg, one_div]
      apply (inv_le_inv₀ (Real.exp_pos _) hn0).mpr
      rw [← Real.log_le_log_iff hn0 (Real.exp_pos _), Real.log_exp]
      nlinarith [Real.log_nonneg hn]
    rw [primeTerm]
    apply (mul_le_of_le_one_right (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
      (tent_le_one ha _)).trans
    rw [div_eq_mul_inv]
    rw [one_div] at hex
    exact mul_le_mul hlp hex (Real.exp_pos _).le (vonMangoldt_nonneg.trans hlp)
  · exact ⟨p, k, hp.pos, hk2, he, by nlinarith, (Real.lt_sqrt hn0.le).mpr hm1,
      (Real.sqrt_lt hm0.le (by positivity)).mpr hm2⟩

/-- Let `n ≥ 1`, `d > 0`, `a > 0`, `x - a = 2 log n`, `x + a = 2 log (n + d)`, and `σ ≥ 1/2`.
If the open interval from `n²` to `(n + d)²` contains no prime, then for every natural `N`
the sum of `primeTerm a σ x m` over `m < N` is at most `3 (log (n + d))² (d + 1) / n`. -/
public theorem sum_primeTerm_le_of_no_prime (hn : 1 ≤ n) (hd : 0 < d) (ha : 0 < a)
    (hl : x - a = 2 * log n) (hu : x + a = 2 * log (n + d))
    (hs : 1 / 2 ≤ σ)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ (p : ℝ) < (n + d) ^ 2) (N : ℕ) :
    (∑ m ∈ Finset.range N, primeTerm a σ x m) ≤ 3 * log (n + d) ^ 2 * (d + 1) / n := by
  classical
  let S := (Finset.range N).filter fun m => primeTerm a σ x m ≠ 0
  have hh (m) (hm : m ∈ S) :=
    primeTerm_support hn hd ha hl hu hs h m (Finset.mem_filter.mp hm).2
  have hc := power_card_bound hn hd (S := S) (fun m hm => (hh m hm).2)
  have h0 := Real.log_nonneg (show 1 ≤ n + d by linarith)
  have hn0 : 0 < n := by linarith
  rw [← Finset.sum_filter_ne_zero]
  apply (Finset.sum_le_card_nsmul S _ _ fun m hm => (hh m hm).1).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ log (n + d) / n)).trans
  exact le_of_eq (by ring)

end MetaMathlibExt.PrimeIntervals
