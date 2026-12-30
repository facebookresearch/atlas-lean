/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.PrimeBlock
public import MathlibExt.NumberTheory.SquarefreeBinomial.MangoldtPhase
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal exponential sums over primes

Remove the proper prime powers using Chebyshev's estimate for `ψ - θ`.
Then replace the logarithm on the doubling interval by its value at the
left endpoint. The resulting error is at most one per prime.
-/

public section

open Finset Filter Real Chebyshev
open scoped FourierTransform ArithmeticFunction

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma remove_weights {P : ℕ} (hp : 1 < P) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) :
    log P * ‖∑ n ∈ primeBlock P, z n‖ ≤ (primeBlock P).card +
      (ψ (↑(2 * P) : ℝ) - θ (↑(2 * P) : ℝ)) +
      ‖∑ n ∈ Ioc P (2 * P), (Λ n : ℂ) * z n‖ := by
  let w (n : ℕ) := (Λ n : ℂ) * z n
  have h₁ : ‖(log P : ℂ) * ∑ n ∈ primeBlock P, z n - ∑ n ∈ primeBlock P, w n‖ ≤
      (primeBlock P).card := by
    rw [mul_sum, ← sum_sub_distrib]
    have h (n) (hn : n ∈ primeBlock P) : ‖(log P : ℂ) * z n - w n‖ ≤ 1 := by
      obtain ⟨hn, hn'⟩ := mem_filter.mp hn
      obtain ⟨hlo, hup⟩ := mem_Ioc.mp hn
      have hl := log_le_log (by positivity : 0 < (P : ℝ)) (Nat.cast_le.mpr hlo.le)
      have hu := log_le_log (by exact_mod_cast (Nat.zero_le P).trans_lt hlo : 0 < (n : ℝ))
        (Nat.cast_le.mpr hup)
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hu
      unfold w
      rw [ArithmeticFunction.vonMangoldt_apply_prime hn', ← sub_mul, norm_mul, hz, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa using norm_sum_le_of_le _ h
  have h₂ : ‖∑ n ∈ Ioc P (2 * P) with ¬n.Prime, w n‖ ≤
      ψ (↑(2 * P) : ℝ) - θ (↑(2 * P) : ℝ) := by
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine (norm_sum_le_of_le _ (n := fun n => Λ n) ?_).trans ?_
    · intro n _
      simp [w, hz, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · exact sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl))
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have he := sum_filter_add_sum_filter_not (Ioc P (2 * P)) Nat.Prime w
  have h₃ : ‖∑ n ∈ primeBlock P, w n‖ ≤ ‖∑ n ∈ Ioc P (2 * P), w n‖ +
      (ψ (↑(2 * P) : ℝ) - θ (↑(2 * P) : ℝ)) := by
    rw [← he, primeBlock]
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl (by
      rw [add_sub_cancel_left]; exact h₂))
  rw [← Real.norm_of_nonneg (log_nonneg (by exact_mod_cast hp.le : 1 ≤ (P : ℝ))),
    ← Complex.norm_real, ← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₃).trans ?_)
  exact le_of_eq (by unfold w; ring)

private lemma nonprime_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop,
      ψ (↑(2 * P) : ℝ) - θ (↑(2 * P) : ℝ) ≤ ε / 8 * P := by
  have h : Tendsto (fun P : ℕ => (↑(2 * P) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
      (fun P => show P ≤ 2 * P by omega) tendsto_id)
  filter_upwards [h.eventually (isLittleO_psi_sub_theta_id.bound
    (by positivity : 0 < ε / 16))] with P hP
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * P))] at hP
  exact (le_abs_self _).trans (hP.trans (le_of_eq (by push_cast; ring)))

/-- For fixed nonzero integer `a`, `1 ≤ d ≤ 3`, and `ε > 0`, put `P = R^64`.
Eventually in the natural scale `R`, the exponential sum of `a v / p^d`
over primes `P < p ≤ 2P` has norm at most `ε` times the prime count,
uniformly for all natural `P^4 ≤ v ≤ P^70`. -/
theorem prime_phase {a : ℤ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ‖∑ p ∈ primeBlock (R ^ 64), (𝐞 (a * (v : ℝ) / (p : ℝ) ^ d) : ℂ)‖ ≤
        ε * (primeBlock (R ^ 64)).card := by
  have ht := tendsto_pow_atTop (α := ℕ) (by decide : 64 ≠ 0)
  have hl : Tendsto (fun R : ℕ => log R) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mangoldt_phase ha hd hd', ht.eventually primeBlock_lower,
    ht.eventually (nonprime_error hε), hl.eventually (eventually_ge_atTop (8 / ε)),
    ht.eventually (hl.eventually (eventually_ge_atTop (8 / ε))),
    ht.eventually (eventually_ge_atTop 2)] with R h hp hn hr he hR
  intro v hv hv'
  let P := R ^ 64
  have h₀ : 0 < log P := (by positivity : 0 < 8 / ε).trans_le he
  have hr' : 0 < log R := (by positivity : 0 < 8 / ε).trans_le hr
  have h₁ : (P : ℝ) / log R ≤ ε / 8 * P := by
    rw [div_le_iff₀ hr']
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hr) (Nat.cast_nonneg (α := ℝ) P)]
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he)
    (Nat.cast_nonneg (α := ℝ) (primeBlock P).card)
  have h₃ := mul_le_mul_of_nonneg_left hp hε.le
  apply le_of_mul_le_mul_left _ h₀
  refine (remove_weights (P := P) hR (fun n => 𝐞 (a * (v : ℝ) / (n : ℝ) ^ d))
    (fun _ => Circle.norm_coe _)).trans ?_
  have hm := (h v hv hv').trans h₁
  unfold P at *
  linarith

end MathlibExt.NumberTheory.SquarefreeBinomial
