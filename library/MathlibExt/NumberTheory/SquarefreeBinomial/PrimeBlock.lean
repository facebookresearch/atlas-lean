/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primes on a doubling interval

Apply the prime number theorem at both endpoints. We use a lower bound
for the number of primes times the logarithm of the left endpoint, and
a weaker power lower bound for the moment estimate.
-/

@[expose] public section

open Finset Filter Real
open MathlibExt.NumberTheory.PrimeNumberTheoremWanted

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- The primes in `(P,2P]`. -/
def primeBlock (P : ℕ) : Finset ℕ := (Ioc P (2 * P)).filter Nat.Prime

private lemma count_eq (P : ℕ) :
    ((primeBlock P).card : ℝ) = ((2 * P).primeCounting : ℝ) - P.primeCounting := by
  have h : primeBlock P = (2 * P).primesLE \ P.primesLE := by
    ext p
    rw [primeBlock, mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    grind
  have hp : P ≤ 2 * P := by omega
  rw [h, card_sdiff_of_subset (Nat.primesLE_mono hp), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (Nat.monotone_primeCounting hp)]

/-- Apply `prime_number_theorem` with relative error `1/10` and clear the logarithm. -/
private lemma count_close :
    ∀ᶠ n : ℕ in atTop, 9 * (n : ℝ) ≤ 10 * n.primeCounting * log n ∧
      10 * n.primeCounting * log n ≤ 11 * (n : ℝ) := by
  filter_upwards [prime_number_theorem.isLittleO.bound (by norm_num : 0 < (1 : ℝ) / 10),
    eventually_ge_atTop 2] with n h hn
  have hl : 0 < log n := log_pos (by exact_mod_cast show 1 < n from hn)
  change ‖(n.primeCounting : ℝ) - n / log n‖ ≤ 1 / 10 * ‖(n : ℝ) / log n‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) / log n), Real.norm_eq_abs, abs_le] at h
  obtain ⟨h₁, h₂⟩ := h
  field_simp at h₁ h₂
  constructor <;> linarith

/-- Eventually the primes in `(P,2P]` number at least `P/(2 log P)`,
by the prime number theorem at both endpoints. -/
theorem primeBlock_lower :
    ∀ᶠ P : ℕ in atTop, (P : ℝ) ≤ 2 * (primeBlock P).card * log P := by
  have h₂ : Tendsto (fun P : ℕ => 2 * P) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun P => show P ≤ 2 * P by omega) tendsto_id
  filter_upwards [count_close, h₂.eventually count_close,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 10),
    eventually_ge_atTop 1] with P h h' hl hp
  change 10 ≤ log P at hl
  have ht : 10 * log (↑(2 * P) : ℝ) ≤ 11 * log P := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := h'.1
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh ht
  rw [count_eq]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (2 * P).primeCounting),
    h.2, Nat.cast_nonneg (α := ℝ) P]

/-- At scale `P = R^64` the number of primes in `(P,2P]` is at least
`R^56` for all sufficiently large natural `R`. -/
theorem primeBlock_card :
    ∀ᶠ R : ℕ in atTop, R ^ 56 ≤ (primeBlock (R ^ 64)).card := by
  filter_upwards [(tendsto_pow_atTop (by decide : 64 ≠ 0)).eventually primeBlock_lower,
    eventually_ge_atTop 128] with R h hr
  have hr' : 128 ≤ (R : ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (R : ℝ) := by linarith
  have hl : 2 * log (↑(R ^ 64) : ℝ) ≤ (R : ℝ) ^ 8 := by
    rw [Nat.cast_pow, log_pow]
    norm_num
    refine le_trans ?_ (pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 8))
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (R : ℝ))]
  have he : (R : ℝ) ^ 56 * (R : ℝ) ^ 8 ≤ (primeBlock (R ^ 64)).card * (R : ℝ) ^ 8 := by
    rw [← pow_add, ← Nat.cast_pow]
    have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (primeBlock (R ^ 64)).card)
    exact h.trans (by linarith)
  exact_mod_cast le_of_mul_le_mul_right he (by positivity)

end MathlibExt.NumberTheory.SquarefreeBinomial
