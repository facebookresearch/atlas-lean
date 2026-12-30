/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocals of primes in a reduced residue class

Partial summation of the Brun–Titchmarsh inequality gives a bound uniform in the modulus
when the lower endpoint is at least its fourth power.
-/

open Finset MeasureTheory Real

namespace MathlibExt.NumberTheory.OneModDivisorDensity

private theorem count_le {m a : ℕ} (hm : 2 ≤ m) (hc : a.Coprime m) {t : ℝ}
    (ht : (m : ℝ) ^ 4 ≤ t) :
    (Nat.primeCountingMod ⌊t⌋₊ m a : ℝ) ≤ 4 * t / (m.totient * log t) := by
  let n := ⌊t⌋₊
  have hmn : m ^ 4 ≤ n := Nat.le_floor (by exact_mod_cast ht)
  have hm2 : 2 ≤ m ^ 2 := by nlinarith
  have hmn' : 2 * m ^ 2 ≤ n := (Nat.mul_le_mul_right (m ^ 2) hm2).trans
    ((by ring_nf : m ^ 2 * m ^ 2 = m ^ 4) ▸ hmn)
  have hmnlt : m < n := by nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnle : (n : ℝ) ≤ t := Nat.floor_le ((by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4).trans ht)
  have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : t ≤ ((n : ℝ) / m) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hmpos)]
    have h2 : 2 * (m : ℝ) ^ 2 ≤ n := by exact_mod_cast hmn'
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ 2 * n by linarith) (sq_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left h2 hnpos.le]
  have hlog : log t ≤ 2 * log ((n : ℝ) / m) := by
    simpa [log_pow] using log_le_log (hnpos.trans_le hnle) hsq
  have hφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogt : 0 < log t := log_pos (hn1.trans_le hnle)
  have hlogn : 0 < log ((n : ℝ) / m) := by linarith
  apply (MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshWanted.brun_titchmarsh n m a hc
    (by omega) hmnlt).trans
  rw [div_le_div_iff₀ (mul_pos hφ hlogn) (mul_pos hφ hlogt)]
  nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hnpos.le hφ.le),
    mul_le_mul_of_nonneg_right hnle (mul_nonneg hφ.le hlogn.le)]

private def apWeight (m a k : ℕ) : ℝ := if k.Prime ∧ k ≡ a [MOD m] then 1 else 0

private theorem sum_apWeight (m a n : ℕ) :
    ∑ k ∈ Icc 0 n, apWeight m a k = Nat.primeCountingMod n m a := by
  rw [Nat.primeCountingMod_eq_card_filter_range]
  simp [apWeight, Nat.range_succ_eq_Icc_zero]

private theorem reciprocal_abel (m a : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∑ k ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD m]), (k : ℝ)⁻¹ =
      v⁻¹ * (Nat.primeCountingMod ⌊v⌋₊ m a : ℝ) - u⁻¹ * (Nat.primeCountingMod ⌊u⌋₊ m a : ℝ) +
      ∫ t in u..v, (t ^ 2)⁻¹ * (Nat.primeCountingMod ⌊t⌋₊ m a : ℝ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc u v) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun t ht ↦ pow_ne_zero _ (hu.trans_le ht.1).ne')
  have hab := sum_mul_eq_sub_sub_integral_mul (apWeight m a) (f := fun t : ℝ ↦ t⁻¹) hu.le huv
    (fun t ht ↦ (hasDerivAt_inv (hu.trans_le ht.1).ne').differentiableAt)
    (by simpa only [deriv_inv', Pi.neg_def] using hcont.neg.integrableOn_Icc)
  simp only [sum_apWeight, deriv_inv, neg_mul, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_neg, sub_neg_eq_add] at hab
  rw [← hab, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [apWeight, mul_ite, mul_one, mul_zero]

private theorem integral_count_le {m a : ℕ} (hm : 2 ≤ m) (hc : a.Coprime m) {u v : ℝ}
    (hu : (m : ℝ) ^ 4 ≤ u) (hu' : 1 < u) (huv : u ≤ v) :
    (∫ t in u..v, (t ^ 2)⁻¹ * (Nat.primeCountingMod ⌊t⌋₊ m a : ℝ)) ≤
      (4 / m.totient) * (log (log v) - log (log u)) := by
  have hp {t : ℝ} (ht : t ∈ Set.Icc u v) : 0 < t := (zero_lt_one.trans hu').trans_le ht.1
  have hl {t : ℝ} (ht : t ∈ Set.Icc u v) : 0 < log t := log_pos (hu'.trans_le ht.1)
  have hs : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ / log t) (Set.uIcc u v) := by
    rw [hs]
    exact (continuousOn_id.inv₀ fun _ h ↦ (hp h).ne').div
      (continuousOn_id.log fun _ h ↦ (hp h).ne') fun _ h ↦ (hl h).ne'
  have heval : (∫ t in u..v, t⁻¹ / log t) = log (log v) - log (log u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
    intro t ht
    rw [hs] at ht
    exact (hasDerivAt_log (hp ht).ne').log (hl ht).ne'
  rw [← heval, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on huv _ (continuousOn_const.mul hcont).intervalIntegrable
  · intro t ht
    have hb := mul_le_mul_of_nonneg_left (count_le hm hc (hu.trans ht.1))
      (inv_nonneg.mpr (sq_nonneg t))
    apply hb.trans_eq
    simp only [Pi.mul_apply]
    have hφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    field_simp [(hp ht).ne', (hl ht).ne', hφ.ne']
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    simp_rw [← sum_apWeight]
    apply integrableOn_mul_sum_Icc _ (zero_lt_one.trans hu').le
    exact ((continuous_id.pow 2).continuousOn.inv₀ fun t ht ↦
      pow_ne_zero _ (hp ht).ne').integrableOn_Icc

/-- **A reciprocal Brun–Titchmarsh bound.** If $m\ge2$, $a$ is coprime to $m$, and
$m^4\le u\le v$, the sum of $1/p$ over primes $u<p\le v$ congruent to $a$ modulo $m$
is at most $4(1+\log(\log v/\log u))/\varphi(m)$. -/
public theorem sum_prime_reciprocals_mod_le {m a : ℕ} (hm : 2 ≤ m) (hc : a.Coprime m)
    {u v : ℝ} (hu : (m : ℝ) ^ 4 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD m]), (p : ℝ)⁻¹ ≤
      4 / (m.totient : ℝ) * (1 + log (log v / log u)) := by
  have h16 : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hu16 : (16 : ℝ) ≤ u := (show (16 : ℝ) ≤ (m : ℝ) ^ 4 by exact_mod_cast h16).trans hu
  have hu' : 1 < u := by linarith
  have hu0 : 0 < u := zero_lt_one.trans hu'
  have hv0 := hu0.trans_le huv
  have hlv : 1 ≤ log v := (le_log_iff_exp_le hv0).mpr (by linarith [exp_one_lt_d9])
  have hφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hend : v⁻¹ * (Nat.primeCountingMod ⌊v⌋₊ m a : ℝ) ≤ 4 / (m.totient : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (count_le hm hc (hu.trans huv)) (inv_nonneg.mpr hv0.le)).trans
    have hlog : 0 < log v := zero_lt_one.trans_le hlv
    field_simp [hv0.ne', hlog.ne', hφ.ne']
    linarith
  rw [reciprocal_abel _ _ hu0 huv, log_div (log_pos (hu'.trans_le huv)).ne' (log_pos hu').ne']
  have hlow : 0 ≤ u⁻¹ * (Nat.primeCountingMod ⌊u⌋₊ m a : ℝ) := by positivity
  linarith [integral_count_le hm hc hu hu' huv]

/-- **Reciprocals of primes in an inverse residue class.** If $m\ge2$ and $m^4\le u\le v$,
then for every integer $a\ge0$ the sum of $1/p$ over primes $u<p\le v$ with $ap\equiv1\pmod m$
is at most $4(1+\log(\log v/\log u))/\varphi(m)$. -/
public theorem sum_inverse_prime_reciprocals_le {m : ℕ} (hm : 2 ≤ m) {u v : ℝ}
    (hu : (m : ℝ) ^ 4 ≤ u) (huv : u ≤ v) (a : ℕ) :
    (∑ p ∈ ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).filter (fun p ↦ a * p ≡ 1 [MOD m]), (p : ℝ)⁻¹) ≤
      4 / (m.totient : ℝ) * (1 + log (log v / log u)) := by
  classical
  let A := ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).filter (fun p ↦ a * p ≡ 1 [MOD m])
  by_cases hn : A.Nonempty
  · obtain ⟨b, hb⟩ := hn
    have hab := (mem_filter.mp hb).2
    have hbc := Nat.coprime_of_mul_modEq_one a (by rwa [mul_comm] : b * a ≡ 1 [MOD m])
    apply le_trans _ (sum_prime_reciprocals_mod_le hm hbc hu huv)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro p hp
    obtain ⟨hpr, hap⟩ := mem_filter.mp hp
    obtain ⟨hi, hp'⟩ := mem_filter.mp hpr
    exact mem_filter.mpr ⟨hi, hp', Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_of_mul_modEq_one b hab).symm (hap.trans hab.symm)⟩
  · change (∑ p ∈ A, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact (sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)).trans
      (sum_prime_reciprocals_mod_le hm (Nat.coprime_one_left m) hu huv)

end MathlibExt.NumberTheory.OneModDivisorDensity
