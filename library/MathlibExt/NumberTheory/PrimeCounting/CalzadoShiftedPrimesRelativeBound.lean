/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimes
import MathlibExt.NumberTheory.PrimeCounting.CalzadoParitySieveCalzadoShiftedPrimesSiftedAsymp
import Mathlib.Tactic.FieldSimp

/-!
# A relative bound for sifted shifted primes

The absolute bound for multiples and the lower estimate for the full count have the
same factor `x / (log x)²`. Their common tail is independent of the prime modulus.
-/

open Filter

namespace MetaMathlibExt

open Classical in
/-- **Relative bound for sifted shifted primes divisible by a large prime.** Let $a$ be a nonzero
even integer. For real $x$ let $S(x)$ be the number of primes $n \le x$ such that no prime
$q < x^{1/5}$ divides $n + a$, and for a prime $\ell$ let $S_\ell(x)$ be the number of those $n$
for which moreover $\ell$ divides $n + a$. There is a constant $C$ such that for all sufficiently
large $x$ and every prime $\ell$ with $x^{1/5} < \ell \le x^{1/2}$,
$S_\ell(x) \le C S(x) / \varphi(\ell)$, where $\varphi$ is Euler's totient function.

Source: Angel Calzado, *A Bombieri-Vinogradov Result to Address the Parity
Problem*, INTEGERS 26 (2026), Article A117, Lemma 6
(`integers-2026-A117-lem-6`). -/
public theorem calzado_shifted_primes_sifted_multiple_le_sifted (a : ℤ)
    (ha : Even a) (ha0 : a ≠ 0) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      x ^ ((1 : ℝ) / 5) < (ℓ : ℝ) → (ℓ : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
      (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ (ℓ : ℤ) ∣ (n : ℤ) + a ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ)
        ≤ C * (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) →
              ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ) / (Nat.totient ℓ : ℝ) := by
  obtain ⟨A, hA⟩ := calzado_shifted_primes_sifted_multiple_le a ha ha0
  obtain ⟨B, _, hB, _, hS⟩ := calzado_shifted_primes_sifted_asymp a ha ha0
  refine ⟨max A 0 / B, ?_⟩
  filter_upwards [hA, hS, eventually_gt_atTop (1 : ℝ)] with x hx hs h1
  intro ℓ hp hlo hhi
  have hx0 := zero_lt_one.trans h1
  have hlog := Real.log_pos h1
  have ht : 0 < (Nat.totient ℓ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  refine (hx ℓ hp hlo hhi).trans ?_
  calc
    _ ≤ max A 0 * x / ((Nat.totient ℓ : ℝ) * Real.log x ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le)
        (mul_nonneg ht.le (sq_nonneg _))
    _ = (max A 0 / B) * (B * x / Real.log x ^ 2) / (Nat.totient ℓ : ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.1.le (div_nonneg (le_max_right _ _) hB.le)) ht.le

end MetaMathlibExt
