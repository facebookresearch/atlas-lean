/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.BigOperators.HomogeneousGeomSum
public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import MathlibExt.NumberTheory.ArithmeticFunction.WeightedDirichletConvolution
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.WeightedDirichletConvolution
public import MathlibExt.NumberTheory.WeightedDirichletConvolutionBFreeCoprimeIndicatorMulMoebius
public import MathlibExt.NumberTheory.WeightedDirichletBFreeMoebius

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniBounds

/-!
# Divisor sums over k-free integers

`MetaMathlibExt.kFree_divisor_sum_asymptotic` gives the two-term asymptotic for the
divisor sum over `k`-free integers. For `k = 2, 3` the error exponent is `1 / k`, up to
an arbitrarily small power loss. For `k ≥ 4` it transfers any ordinary divisor error
exponent at least `1 / 4`, with the same power loss.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Corollary 1.
-/

namespace MetaMathlibExt

open ArithmeticFunction Filter Asymptotics Finset
open scoped ArithmeticFunction.Moebius

private noncomputable abbrev divisorCount : ArithmeticFunction ℝ := ↑(sigma 0)

private noncomputable abbrev restrictedCount (k : ℕ) : ArithmeticFunction ℝ :=
  (↑(bFreeIndicator (fun _ => k)) : ArithmeticFunction ℝ).pmul divisorCount

private noncomputable abbrev mobiusReal : ArithmeticFunction ℝ := ↑μ

-- Convolving twice with Möbius removes the two zeta factors of the divisor function.
private noncomputable def divisorCorrection (k : ℕ) : ArithmeticFunction ℝ :=
  mobiusReal * (mobiusReal * restrictedCount k)

private lemma restrictedCount_mult {k : ℕ} (hk : 2 ≤ k) :
    (restrictedCount k).IsMultiplicative := by
  apply IsMultiplicative.pmul _ isMultiplicative_sigma.natCast
  apply IsMultiplicative.intCast
  classical
  refine IsMultiplicative.iff_ne_zero.mpr ⟨bFreeIndicator_one (fun _ _ => by omega), ?_⟩
  intro m n hm hn hmn
  let free (a : ℕ) := ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ a
  have hmnp : m * n ≠ 0 := mul_ne_zero hm hn
  have hf : free (m * n) ↔ free m ∧ free n := by
    have hd {p : ℕ} (hp : p.Prime) : p ^ k ∣ m * n ↔ p ^ k ∣ m ∨ p ^ k ∣ n :=
      hmn.isPrimePow_dvd_mul ⟨p, k, hp.prime, by omega, rfl⟩
    refine ⟨fun h => ⟨fun p hp hpm => h p hp ((hd hp).2 (.inl hpm)),
      fun p hp hpn => h p hp ((hd hp).2 (.inr hpn))⟩, ?_⟩
    exact fun h p hp hprod => ((hd hp).1 hprod).elim (h.1 p hp) (h.2 p hp)
  change (if m * n ≠ 0 ∧ free (m * n) then (1 : ℤ) else 0) =
    (if m ≠ 0 ∧ free m then 1 else 0) * (if n ≠ 0 ∧ free n then 1 else 0)
  simp only [and_iff_right hmnp, and_iff_right hm, and_iff_right hn, hf]
  by_cases h₁ : free m <;> by_cases h₂ : free n <;> simp [h₁, h₂]

private lemma restrictedCount_prime_pow {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (e : ℕ) :
    restrictedCount k (p ^ e) = if e < k then (e : ℝ) + 1 else 0 := by
  classical
  simp only [restrictedCount, pmul_apply, intCoe_apply, natCoe_apply, sigma_zero_apply_prime_pow hp]
  change (↑(if p ^ e ≠ 0 ∧ (∀ q : ℕ, q.Prime → ¬ q ^ k ∣ p ^ e) then (1 : ℤ) else 0) : ℝ)
    * (↑(e + 1) : ℝ) = _
  by_cases he : e < k
  · have h (q : ℕ) (hq : q.Prime) (hd : q ^ k ∣ p ^ e) : False := by
      have hqp := hq.dvd_of_dvd_pow ((dvd_pow_self q (by omega : k ≠ 0)).trans hd)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst q
      exact (not_le_of_gt he) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd)
    rw [ite_eq_left ⟨pow_ne_zero _ hp.ne_zero, h⟩, ite_eq_left he]
    simp
  · have h : ¬ (∀ q : ℕ, q.Prime → ¬ q ^ k ∣ p ^ e) := fun H =>
      H p hp ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr (le_of_not_gt he))
    rw [ite_eq_right (fun hfree => h hfree.2), ite_eq_right he]
    simp

private lemma mobius_mul_succ_pow (f : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    (mobiusReal * f) (p ^ (e + 1)) = f (p ^ (e + 1)) - f (p ^ e) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => mobiusReal a * f b),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ i ∈ range e, mobiusReal (p ^ (i + 1 + 1)) *
      f (p ^ (e + 1) / p ^ (i + 1 + 1)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [intCoe_apply, moebius_apply_prime_pow hp (by omega : i + 1 + 1 ≠ 0)]
  rw [hz]
  have hdiv : p ^ (e + 1) / p = p ^ e := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp [intCoe_apply, moebius_apply_prime hp, hdiv, sub_eq_add_neg, add_comm]

private lemma divisorCorrection_mult {k : ℕ} (hk : 2 ≤ k) :
    (divisorCorrection k).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul
    (isMultiplicative_moebius.intCast.mul (restrictedCount_mult hk))

private lemma divisorCorrection_prime_pow {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (e : ℕ) (he : 0 < e) :
    divisorCorrection k (p ^ e) = if e = k then -(k + 1 : ℝ) else if e = k + 1 then k else 0 := by
  obtain _ | _ | e := e
  · omega
  · have h : 1 < k := by omega
    rw [divisorCorrection, mobius_mul_succ_pow _ hp 0, mobius_mul_succ_pow _ hp 0,
      restrictedCount_prime_pow hk hp, pow_zero,
      ((isMultiplicative_moebius.intCast (R := ℝ)).mul (restrictedCount_mult hk)).map_one,
      (restrictedCount_mult hk).map_one, ite_eq_left h, ite_eq_right (by omega : 1 ≠ k),
      ite_eq_right (by omega : 1 ≠ k + 1)]
    norm_num
  · simp only [divisorCorrection, mobius_mul_succ_pow _ hp, restrictedCount_prime_pow hk hp]
    push_cast
    split_ifs <;> first
      | omega
      | have h : (e : ℝ) + 2 = k := by exact_mod_cast (by omega : e + 2 = k)
        linarith
      | have h : (e : ℝ) + 1 = k := by exact_mod_cast (by omega : e + 1 = k)
        linarith
      | linarith

private lemma divisorCorrection_convolution (k : ℕ) :
    divisorCorrection k * divisorCount = restrictedCount k := by
  let z : ArithmeticFunction ℝ := ↑zeta
  have hτ : divisorCount = z * z := by
    change (↑(sigma 0) : ArithmeticFunction ℝ) = z * z
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    exact natCoe_mul
  have hμ : mobiusReal * z = 1 := coe_moebius_mul_coe_zeta
  calc
    divisorCorrection k * divisorCount = (mobiusReal * z) * (mobiusReal * z) *
        restrictedCount k := by rw [divisorCorrection, hτ]; ac_rfl
    _ = restrictedCount k := by simp [hμ]

private noncomputable def weight {s : ℝ} (hs : 0 < s) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) ^ (-s), by simp [Real.zero_rpow (neg_ne_zero.mpr hs.ne')]⟩

private lemma weight_mult {s : ℝ} (hs : 0 < s) : (weight hs).IsMultiplicative := by
  refine ⟨by simp [weight], ?_⟩
  intro m n _
  change ((m * n : ℕ) : ℝ) ^ (-s) = (m : ℝ) ^ (-s) * (n : ℝ) ^ (-s)
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma correction_summable {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 1 / (k : ℝ) < s) :
    Summable fun n : ℕ => ‖divisorCorrection k n‖ * (n : ℝ) ^ (-s) := by
  classical
  have hs₀ : 0 < s := (by positivity : 0 < 1 / (k : ℝ)).trans hs
  let f := (divisorCorrection k).pmul (weight hs₀)
  let F : ArithmeticFunction ℂ := ⟨fun n => (f n : ℂ), by simp⟩
  have hF : F.IsMultiplicative := by
    have hf := (divisorCorrection_mult hk).pmul (weight_mult hs₀)
    have hf₁ : f 1 = 1 := hf.map_one
    exact ⟨by change (f 1 : ℂ) = 1; rw [hf₁, Complex.ofReal_one], fun {m n} h => by
      change (f (m * n) : ℂ) = (f m : ℂ) * (f n : ℂ)
      rw [hf.map_mul_of_coprime h, Complex.ofReal_mul]⟩
  have hnorm (n : ℕ) : ‖F n‖ = ‖divisorCorrection k n‖ * (n : ℝ) ^ (-s) := by
    change ‖(f n : ℂ)‖ = _
    rw [Complex.norm_real, pmul_apply, norm_mul]
    exact congrArg (_ * ·) (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let b (p : ℕ) := ((k : ℝ) + 1) * (p : ℝ) ^ (-(k * s))
  let d (e : ℕ) : ℝ := if e + 1 = k ∨ e + 1 = k + 1 then 1 else 0
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hks : 1 < (k : ℝ) * s := by
    simpa [mul_comm] using (div_lt_iff₀ hk₀).mp hs
  have hb : Summable b :=
    (Real.summable_nat_rpow.mpr (neg_lt_neg hks)).mul_left _
  have hd : Summable d := summable_of_ne_finset_zero (s := {k - 1, k}) (by
    intro e he
    have he₁ : e + 1 ≠ k := by
      intro h
      exact he (by simp [show e = k - 1 by omega])
    have he₂ : e + 1 ≠ k + 1 := by simpa using (fun h : e = k => he (by simp [h]))
    exact ite_eq_right (not_or_intro he₁ he₂))
  rw [← funext hnorm]
  apply summable_of_prime_power_bound hF hb hd (fun _ => by dsimp [b]; positivity)
    (fun e => by dsimp [d]; split_ifs <;> norm_num)
  intro p e hp
  rw [hnorm, divisorCorrection_prime_pow hk hp _ (Nat.succ_pos _), Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  change ‖if e + 1 = k then -(k + 1 : ℝ) else if e + 1 = k + 1 then k else 0‖ *
    (p : ℝ) ^ (((e + 1 : ℕ) : ℝ) * -s) ≤ b p * d e
  dsimp only [d]
  by_cases h₁ : e + 1 = k
  · rw [ite_eq_left h₁, ite_eq_left (Or.inl h₁), mul_one, h₁, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    simp only [b, mul_neg]
    exact le_rfl
  by_cases h₂ : e + 1 = k + 1
  · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left (Or.inr h₂), mul_one, h₂,
      Real.norm_of_nonneg (Nat.cast_nonneg k)]
    change (k : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * -s) ≤
      ((k : ℝ) + 1) * (p : ℝ) ^ (-(k * s))
    apply mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le hp₁ ?_) (by positivity) (by positivity)
    push_cast
    nlinarith
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (not_or_intro h₁ h₂),
      norm_zero, zero_mul, mul_zero]

private noncomputable def leadingCoefficient (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (k + 1) / (p : ℝ) ^ k + k / (p : ℝ) ^ (k + 1))

private lemma correction_dirichlet_at_one {k : ℕ} (hk : 2 ≤ k) :
    (∑' n : ℕ, divisorCorrection k n / n) = leadingCoefficient k := by
  classical
  let f := (divisorCorrection k).pmul (weight (zero_lt_one : (0 : ℝ) < 1))
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 / (k : ℝ) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hf (n : ℕ) : f n = divisorCorrection k n / n := by
    change divisorCorrection k n * (n : ℝ) ^ (-(1 : ℝ)) = _
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hsum : Summable (fun n => ‖f n‖) := by
    refine (correction_summable hk hs).congr fun n => ?_
    rw [hf, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.rpow_neg_one, div_eq_mul_inv]
  have hmult : f.IsMultiplicative := (divisorCorrection_mult hk).pmul (weight_mult zero_lt_one)
  have heuler := hmult.eulerProduct_tprod hsum
  rw [← funext hf, ← heuler]
  apply tprod_congr
  intro p
  change (∑' e : ℕ, f ((p : ℕ) ^ e)) = _
  rw [tsum_eq_sum (s := {0, k, k + 1})]
  · have h₁ : f 1 = 1 := ((divisorCorrection_mult hk).pmul (weight_mult zero_lt_one)).map_one
    rw [sum_insert (by simp; omega), sum_insert (by simp), sum_singleton, pow_zero, h₁,
      hf, hf, divisorCorrection_prime_pow hk p.2 k (by omega), ite_eq_left rfl,
      divisorCorrection_prime_pow hk p.2 (k + 1) (by omega),
      ite_eq_right (by omega : k + 1 ≠ k), ite_eq_left rfl]
    push_cast
    ring
  · intro e he
    simp only [mem_insert, mem_singleton, not_or] at he
    rw [hf, divisorCorrection_prime_pow hk p.2 _ (Nat.pos_of_ne_zero he.1),
      ite_eq_right he.2.1, ite_eq_right he.2.2, zero_div]

private noncomputable abbrev linearTerm : ℝ := 2 * Real.eulerMascheroniConstant - 1

private noncomputable abbrev divisorTotal (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

private noncomputable abbrev divisorError (x : ℝ) : ℝ :=
  divisorTotal x - x * Real.log x - linearTerm * x

private lemma divisorError_half :
    divisorError =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := divisor_summatory_asymptotic
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [divisorError, divisorTotal, linearTerm, ← sub_sub, Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg x)] using hC x hx

private lemma rpow_majorant {r s : ℝ} (hrs : r ≤ s) :
    (fun x : ℝ => x ^ r) =O[atTop] fun x => x ^ s := by
  apply IsBigO.of_bound (1 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact Real.rpow_le_rpow_of_exponent_le hx hrs

private lemma divisorError_uniform {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    (h : divisorError =O[atTop] fun x : ℝ => x ^ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖divisorError x‖ ≤ C * x ^ s := by
  obtain ⟨A, hA, hbound⟩ := h.exists_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hbound.bound
  obtain ⟨B, hB⟩ := divisor_summatory_asymptotic
  have hB₀ : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 1 le_rfl)
  let C := A + B * Real.sqrt (max 1 Y) + (1 - s)⁻¹ + |linearTerm|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₀ : 0 ≤ B * Real.sqrt (max 1 Y) := by positivity
  have hC₁ : 0 ≤ (1 - s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hs₁.le)
  refine ⟨C, hC, fun x hx => ?_⟩
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx.le _
  by_cases hxy : Y ≤ x
  · refine (hY x hxy).trans ?_
    rw [Real.norm_of_nonneg hxs]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg linearTerm]) hxs
  by_cases hx₁ : 1 ≤ x
  · have hc : B * Real.sqrt x ≤ C := by
      have hl := Real.sqrt_le_sqrt ((le_of_not_ge hxy).trans (le_max_right 1 Y))
      dsimp [C]
      calc
        B * Real.sqrt x ≤ B * Real.sqrt (max 1 Y) := mul_le_mul_of_nonneg_left hl hB₀
        _ ≤ _ := by linarith [abs_nonneg linearTerm]
    have hr := Real.one_le_rpow hx₁ hs₀
    exact (by simpa only [divisorError, divisorTotal, ← sub_sub, Real.norm_eq_abs]
      using hB x hx₁ : ‖divisorError x‖ ≤ B * Real.sqrt x).trans
        (hc.trans (le_mul_of_one_le_right hC hr))
  have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hx₁)
  have hl : Real.log x ≤ 0 := Real.log_nonpos hx.le (le_of_not_ge hx₁)
  have hlog : x * |Real.log x| ≤ (1 - s)⁻¹ * x ^ s := by
    rw [abs_of_nonpos hl]
    calc
      _ ≤ x * (x ^ (-(1 - s)) / (1 - s)) := by
        gcongr
        exact neg_le.mp (by simpa only [neg_div] using
          Real.neg_rpow_div_le_log hx.le (sub_pos.mpr hs₁))
      _ = _ := by
        have hp : x * x ^ (-(1 - s)) = x ^ s := by
          conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx]
          ring_nf
        rw [← mul_div_assoc, hp, div_eq_mul_inv, mul_comm]
  have hxpow : x ≤ x ^ s := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx (le_of_not_ge hx₁) hs₁.le
  simp only [divisorError, divisorTotal, hf, Icc_eq_empty_of_lt Nat.zero_lt_one,
    sum_empty, zero_sub, Real.norm_eq_abs]
  calc
    _ ≤ x * |Real.log x| + |linearTerm| * x := by
      simpa only [← sub_eq_add_neg, abs_mul, abs_neg, abs_of_pos hx] using
        abs_add_le (-(x * Real.log x)) (-(linearTerm * x))
    _ ≤ (1 - s)⁻¹ * x ^ s + |linearTerm| * x ^ s :=
      add_le_add hlog (mul_le_mul_of_nonneg_left hxpow (abs_nonneg _))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg linearTerm]) hxs

private noncomputable abbrev firstMoment (k n : ℕ) : ℝ := divisorCorrection k n / n

private noncomputable abbrev logMoment (k n : ℕ) : ℝ :=
  firstMoment k n * (linearTerm - Real.log n)

private lemma summable_moments {k : ℕ} (hk : 2 ≤ k) :
    Summable (firstMoment k) ∧ Summable (logMoment k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hs : 1 / (k : ℝ) < 1 := (div_lt_iff₀ hk₀).mpr (by linarith)
  have ha : Summable (firstMoment k) := by
    apply Summable.of_norm
    change Summable (fun n : ℕ => ‖divisorCorrection k n / (n : ℝ)‖)
    refine (correction_summable hk hs).congr fun n => ?_
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.rpow_neg_one, div_eq_mul_inv]
  obtain ⟨s, hs₀, hs₁⟩ := exists_between hs
  have hl : Summable (fun n : ℕ => firstMoment k n * Real.log n) := by
    apply Summable.of_norm
    let C := (1 - s)⁻¹
    have hs' := (correction_summable hk hs₀).mul_left C
    apply hs'.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have he := Real.log_natCast_le_rpow_div n (sub_pos.mpr hs₁)
    simp only [firstMoment, norm_mul, norm_div, Real.norm_of_nonneg (Real.log_nonneg hn₁),
      Real.norm_of_nonneg hn₀.le]
    calc
      _ ≤ ‖divisorCorrection k n‖ / n * ((n : ℝ) ^ (1 - s) / (1 - s)) := by gcongr
      _ = C * (‖divisorCorrection k n‖ * (n : ℝ) ^ (-s)) := by
        have hpow : (n : ℝ) ^ (1 - s) = n * (n : ℝ) ^ (-s) := by
          rw [sub_eq_add_neg, Real.rpow_add hn₀, Real.rpow_one]
        rw [hpow]
        dsimp [C]
        field_simp
  refine ⟨ha, ?_⟩
  change Summable (fun n : ℕ => firstMoment k n * (linearTerm - Real.log n))
  exact ((ha.mul_right linearTerm).sub hl).congr fun n => (mul_sub ..).symm

private lemma restrictedTotal_eq_tsum (k : ℕ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, restrictedCount k n) =
      ∑' d : ℕ, divisorCorrection k d * divisorTotal (x / d) := by
  have hI (N : ℕ) : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  simp only [divisorTotal, hI, Nat.floor_div_natCast, ← sigma_zero_apply, ← natCoe_apply]
  rw [← divisorCorrection_convolution k, sum_Ioc_mul_eq_sum_sum, tsum_eq_sum]
  intro d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd₀
  · simp
  have hdn : ⌊x⌋₊ < d := by
    simp only [mem_Ioc, hd₀, true_and, not_le] at hd
    exact hd
  simp [Nat.div_eq_of_lt hdn]

private lemma transfer_divisor_error {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 1 / (k : ℝ) < s) (hs₁ : s < 1)
    (h : divisorError =O[atTop] fun x : ℝ => x ^ s) :
    (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, restrictedCount k n) -
        leadingCoefficient k * x * Real.log x - (∑' n, logMoment k n) * x)
      =O[atTop] fun x => x ^ s := by
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ 1 / (k : ℝ)).trans hs.le
  obtain ⟨C, hC, hE⟩ := divisorError_uniform hs₀ hs₁ h
  obtain ⟨ha, hb⟩ := summable_moments hk
  let w (n : ℕ) := ‖divisorCorrection k n‖ * (n : ℝ) ^ (-s)
  have hw : Summable w := correction_summable hk hs
  apply IsBigO.of_bound (C * ∑' n, w n)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let E (n : ℕ) := divisorCorrection k n * divisorError (x / n)
  have hbound (n : ℕ) : ‖E n‖ ≤ (C * x ^ s) * w n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [E, w]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show E n = _ from rfl, norm_mul]
    calc
      _ ≤ ‖divisorCorrection k n‖ * (C * (x / n) ^ s) :=
        mul_le_mul_of_nonneg_left (hE _ (div_pos hx hn')) (norm_nonneg _)
      _ = _ := by
        dsimp only [w]
        rw [Real.div_rpow hx.le hn'.le, Real.rpow_neg hn'.le]
        ring
  have he : Summable (fun n => ‖E n‖) :=
    (hw.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have heq (n : ℕ) : divisorCorrection k n * divisorTotal (x / n) =
      firstMoment k n * (x * Real.log x) + logMoment k n * x + E n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [E, firstMoment, logMoment]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [E, divisorError, firstMoment, logMoment]
    simp only [Real.log_div hx.ne' hn'.ne']
    ring
  have hsum : (∑' n, divisorCorrection k n * divisorTotal (x / n)) =
      leadingCoefficient k * (x * Real.log x) + (∑' n, logMoment k n) * x + ∑' n, E n := by
    simp only [heq, ((ha.mul_right _).add (hb.mul_right _)).tsum_add he.of_norm,
      (ha.mul_right _).tsum_add (hb.mul_right _), ha.tsum_mul_right, hb.tsum_mul_right,
      firstMoment, correction_dirichlet_at_one hk]
  rw [restrictedTotal_eq_tsum, hsum]
  have hcancel : leadingCoefficient k * (x * Real.log x) + (∑' n, logMoment k n) * x +
      (∑' n, E n) - leadingCoefficient k * x * Real.log x - (∑' n, logMoment k n) * x =
      ∑' n, E n := by ring
  rw [hcancel, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    _ ≤ ∑' n, ‖E n‖ := norm_tsum_le_tsum_norm he
    _ ≤ ∑' n, (C * x ^ s) * w n := he.tsum_le_tsum hbound (hw.mul_left _)
    _ = _ := by rw [hw.tsum_mul_left]; ring

private noncomputable abbrev centeredFract (u : ℝ) := Int.fract u - 1 / 2

private lemma abs_centeredFract (u : ℝ) : |centeredFract u| ≤ 1 / 2 := by
  change |Int.fract u - 1 / 2| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg u], by linarith [Int.fract_lt_one u]⟩

private lemma abs_sum_centeredFract_regular (a : ℝ) {q : ℕ} (hq : 0 < q) :
    |∑ j ∈ range q, centeredFract (a + (j : ℝ) / q)| ≤ 1 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : (∑ j ∈ range q, (j : ℝ)) * 2 = q * ((q : ℝ) - 1) := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two q)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hq, Nat.cast_succ,
      Nat.cast_zero, zero_add] using he
  have hsum' : (∑ j ∈ range q, (j : ℝ)) / q = ((q : ℝ) - 1) / 2 := by
    apply (div_eq_iff hqR.ne').2
    linarith only [hsum]
  have hfloor : (∑ j ∈ range q, ((⌊a + (j : ℝ) / q⌋ : ℤ) : ℝ)) = ⌊(q : ℝ) * a⌋ := by
    exact_mod_cast (Int.sum_floor_add_div a q)
  simp only [centeredFract, Int.fract, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const,
    card_range, nsmul_eq_mul, hsum', hfloor]
  have he : (q : ℝ) * a + ((q : ℝ) - 1) / 2 - ↑⌊↑q * a⌋ - (q : ℝ) * 1 / 2 =
      centeredFract ((q : ℝ) * a) := by unfold centeredFract Int.fract; ring
  rw [he]
  exact abs_centeredFract _

private lemma abs_sum_centeredFract_rat (a : ℝ) (r : ℚ) :
    |∑ j ∈ range r.den, centeredFract (a + (j : ℝ) * r)| ≤ 1 / 2 := by
  let q := r.den
  let t (j : ℕ) : ℤ := (r.num * j) % q
  let u (j : ℕ) : ℕ := (t j).toNat
  have hq : (0 : ℤ) < q := Int.natCast_pos.mpr r.pos
  have ht (j : ℕ) : 0 ≤ t j := Int.emod_nonneg _ hq.ne'
  have hcast (j : ℕ) : (u j : ℤ) = t j := Int.toNat_of_nonneg (ht j)
  have hmem : ∀ j : ℕ, u j ∈ range q := fun j =>
    mem_range.mpr (by exact_mod_cast (show (u j : ℤ) < q by
      rw [hcast]; exact Int.emod_lt_of_pos _ hq))
  have hinj : Set.InjOn u (range q : Finset ℕ) := by
    intro i hi j hj hij
    have hh : t i = t j := by rw [← hcast, ← hcast, hij]
    have hh' : r.num * (i : ℤ) ≡ r.num * (j : ℤ) [ZMOD (q : ℤ)] := hh
    have hc : Int.gcd (q : ℤ) r.num = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
      exact r.reduced
    have he := hh'.cancel_left_div_gcd hq
    rw [hc, Nat.cast_one, Int.ediv_one] at he
    have hi' : (i : ℤ) < q := by exact_mod_cast mem_range.mp hi
    have hj' : (j : ℤ) < q := by exact_mod_cast mem_range.mp hj
    change (i : ℤ) % q = (j : ℤ) % q at he
    rw [Int.emod_eq_of_lt (by positivity) hi', Int.emod_eq_of_lt (by positivity) hj'] at he
    exact_mod_cast he
  have himage : (range q).image u = range q := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => hmem j)
    rw [card_image_of_injOn hinj]
  have hterm (j : ℕ) : centeredFract (a + (j : ℝ) * r) =
      centeredFract (a + (u j : ℝ) / q) := by
    have ht' : ((r.num * (j : ℤ) : ℤ) : ℝ) =
        ((u j : ℤ) : ℝ) + (q : ℝ) * ((r.num * (j : ℤ) / q : ℤ) : ℝ) := by
      have hZ : r.num * (j : ℤ) = (u j : ℤ) + q * (r.num * j / q) := by
        rw [hcast]
        exact (Int.emod_add_mul_ediv _ _).symm
      exact_mod_cast hZ
    push_cast at ht'
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr r.pos
    have hEq : a + (j : ℝ) * (r : ℝ) = a + (u j : ℝ) / q +
        ((r.num * (j : ℤ) / q : ℤ) : ℝ) := by
      rw [Rat.cast_def]
      change a + (j : ℝ) * ((r.num : ℝ) / q) = _
      field_simp
      linarith only [ht']
    rw [hEq]
    simp [Int.fract_add_intCast]
  simp only [hterm]
  change |∑ j ∈ range q, centeredFract (a + (u j : ℝ) / q)| ≤ 1 / 2
  rw [← sum_image hinj (f := fun j : ℕ => centeredFract (a + (j : ℝ) / q)), himage]
  exact abs_sum_centeredFract_regular a r.pos

-- Shift the rational progression both ways to control the jumps of the fractional part.
private lemma abs_sum_centeredFract_approx {f : ℕ → ℝ} (a : ℝ) (r : ℚ) {δ : ℝ}
    (h : ∀ j < r.den, |f j - (a + (j : ℝ) * r)| ≤ δ) :
    |∑ j ∈ range r.den, centeredFract (f j)| ≤ 1 / 2 + 2 * δ * r.den := by
  have hl (j : ℕ) (hj : j ∈ range r.den) :
      centeredFract (a + δ + (j : ℝ) * r) - 2 * δ ≤ centeredFract (f j) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h j (mem_range.mp hj))
    have hf : (⌊f j⌋ : ℝ) ≤ ⌊a + δ + (j : ℝ) * r⌋ := by
      exact_mod_cast Int.floor_mono (by linarith : f j ≤ a + δ + (j : ℝ) * r)
    simp only [centeredFract, Int.fract]
    linarith
  have hu (j : ℕ) (hj : j ∈ range r.den) :
      centeredFract (f j) ≤ centeredFract (a - δ + (j : ℝ) * r) + 2 * δ := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h j (mem_range.mp hj))
    have hf : (⌊a - δ + (j : ℝ) * r⌋ : ℝ) ≤ ⌊f j⌋ := by
      exact_mod_cast Int.floor_mono (by linarith : a - δ + (j : ℝ) * r ≤ f j)
    simp only [centeredFract, Int.fract]
    linarith
  have hL := sum_le_sum hl
  have hU := sum_le_sum hu
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hL
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hU
  have h₁ := (abs_le.mp (abs_sum_centeredFract_rat (a + δ) r)).1
  have h₂ := (abs_le.mp (abs_sum_centeredFract_rat (a - δ) r)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bounded_blocks (v : ℕ → ℝ) (q : ℕ → ℕ) (Q a b : ℕ) (hab : a ≤ b)
    (hq : ∀ n ∈ Ico a b, 0 < q n ∧ q n ≤ Q)
    (hv : ∀ n, |v n| ≤ 1 / 2)
    (hblock : ∀ n ∈ Ico a b, n + q n ≤ b → |∑ j ∈ range (q n), v (n + j)| ≤ 5) :
    ∃ S ⊆ Ico a b, (∀ i ∈ S, ∀ j ∈ S, i < j → i + q i ≤ j) ∧
      |∑ n ∈ Ico a b, v n| ≤ 5 * S.card + Q := by
  induction hL : b - a using Nat.strong_induction_on generalizing a with
  | ind L ih =>
    by_cases h : a + q a ≤ b ∧ a < b
    · have ha : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl, h.2⟩
      have hqa := (hq a ha).1
      let c := a + q a
      have hlt : b - c < L := by dsimp [c]; omega
      have hsub : Ico c b ⊆ Ico a b := fun n hn =>
        mem_Ico.mpr ⟨(by dsimp [c]; omega : a ≤ c).trans (mem_Ico.mp hn).1,
          (mem_Ico.mp hn).2⟩
      obtain ⟨S, hS, hsep, hsum⟩ := ih (b - c) hlt c h.1
        (fun n hn => hq n (hsub hn)) (fun n hn => hblock n (hsub hn)) rfl
      have haS : a ∉ S := fun haS => by
        have := (mem_Ico.mp (hS haS)).1
        dsimp [c] at this
        omega
      refine ⟨insert a S, insert_subset ha (hS.trans hsub), ?_, ?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hiS
        · have hj' : j ∈ S := (mem_insert.mp hj).resolve_left (ne_of_gt hij)
          exact (mem_Ico.mp (hS hj')).1
        · rcases mem_insert.mp hj with rfl | hj
          · exact False.elim (not_lt_of_ge (mem_Ico.mp (hsub (hS hiS))).1 hij)
          · exact hsep i hiS j hj hij
      · have hmain : |∑ n ∈ Ico a c, v n| ≤ 5 := by
          rw [sum_Ico_eq_sum_range, show c - a = q a by dsimp [c]; omega]
          simpa only [add_comm] using hblock a ha h.1
        rw [← sum_Ico_consecutive v (by dsimp [c]; omega : a ≤ c) h.1, card_insert_of_notMem haS]
        have := (abs_add_le _ _).trans (add_le_add hmain hsum)
        push_cast
        linarith
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      have hlen : b - a ≤ Q := by
        by_cases ha : a < b
        · have hqa := (hq a (mem_Ico.mpr ⟨le_rfl, ha⟩)).2
          omega
        · omega
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_add]
      calc
        _ ≤ ∑ n ∈ Ico a b, |v n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Ico a b, (1 / 2 : ℝ) := sum_le_sum fun n _ => hv n
        _ ≤ _ := by
          simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hr : ((b - a : ℕ) : ℝ) ≤ Q := by exact_mod_cast hlen
          linarith

private lemma spaced_card_le {q : ℕ} (hq : 0 < q) (S : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i + q ≤ j)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → (j : ℝ) - i ≤ D) :
    (S.card : ℝ) ≤ D / q + 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [card_empty, Nat.cast_zero]
    positivity
  let a := S.min' hS
  let b := S.max' hS
  have ha := min'_mem S hS
  have hb := max'_mem S hS
  have hsub : S.image (fun n => n / q) ⊆ Icc (a / q) (b / q) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hn),
      Nat.div_le_div_right (le_max' _ _ hn)⟩
  have hinj : Set.InjOn (fun n : ℕ => n / q) (S : Set ℕ) := by
    intro i hi j hj he
    have hlt (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : i / q < j / q := by
      have hp := Nat.div_le_div_right (c := q) (hsep i hi j hj hij)
      rw [Nat.add_div_right _ hq] at hp
      omega
    exact le_antisymm (le_of_not_gt fun h => (hlt j i hj hi h).ne he.symm)
      (le_of_not_gt fun h => (hlt i j hi hj h).ne he)
  have hcard₀ := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hcard₀
  have hab : a ≤ b := min'_le S b hb
  have hdiv : a / q ≤ b / q := Nat.div_le_div_right hab
  have hcard : (S.card : ℝ) + ((a / q : ℕ) : ℝ) ≤ ((b / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.le_sub_iff_add_le (by omega : a / q ≤ b / q + 1)).mp hcard₀
  have h₁ : ((b / q : ℕ) : ℝ) ≤ (b : ℝ) / q := Nat.cast_div_le
  have h₂ : (a : ℝ) / q < ((a / q : ℕ) : ℝ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((a : ℝ) / q)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₃ : (b : ℝ) / q - (a : ℝ) / q ≤ D / q := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hdiam a ha b hb hab) hq'.le
  linarith

private lemma count_rationals {s : Finset ℚ} {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ r ∈ s, r.den = d ∧ -(d : ℝ) * L - 1 ≤ r.num ∧ (r.num : ℝ) ≤ 1) :
    (s.card : ℝ) ≤ d * L + 3 := by
  have hsub : s.image Rat.num ⊆ Icc ⌈-(d : ℝ) * L - 1⌉ (1 : ℤ) := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (h r hr).2.1, by exact_mod_cast (h r hr).2.2⟩
  have hinj : Set.InjOn Rat.num (s : Set ℚ) := by
    intro r hr t ht he
    exact Rat.ext he ((h r hr).1.trans (h t ht).1.symm)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  have hceil : ⌈-(d : ℝ) * L - 1⌉ ≤ (2 : ℤ) :=
    Int.ceil_le.mpr (by
      rw [neg_mul, Int.cast_ofNat]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hL])
  have hI : ((Icc ⌈-(d : ℝ) * L - 1⌉ (1 : ℤ)).card : ℝ) =
      2 - (⌈-(d : ℝ) * L - 1⌉ : ℝ) := by
    let z : ℤ := ⌈-(d : ℝ) * L - 1⌉
    change ((Icc z (1 : ℤ)).card : ℝ) = 2 - (z : ℝ)
    have he : ((Icc z (1 : ℤ)).card : ℤ) = 2 - z := Int.card_Icc_of_le z 1 hceil
    exact_mod_cast he
  have hleft := Int.le_ceil (-(d : ℝ) * L - 1)
  have hcard' : (s.card : ℝ) ≤ ((Icc ⌈-(d : ℝ) * L - 1⌉ (1 : ℤ)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma reciprocal_slope_separation {x : ℝ} (hx : 0 ≤ x) {N i j : ℕ}
    (hN : 0 < N) (hi : N ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * N) :
    x / (8 * (N : ℝ) ^ 3) * ((j : ℝ) - i) ≤
      -x / (j : ℝ) ^ 2 - (-x / (i : ℝ) ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj
  have hi₀ := hN'.trans_le hi'
  have hj₀ := hi₀.trans_le hij'
  have hprod : (i : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ (8 * (N : ℝ) ^ 3) * ((j : ℝ) + i) := by
    calc
      _ ≤ (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ)) ^ 2 := by gcongr; exact hij'.trans hj'
      _ = (8 * (N : ℝ) ^ 3) * (N + N) := by ring
      _ ≤ _ := by gcongr; exact hi.trans hij
  have he : -x / (j : ℝ) ^ 2 - (-x / (i : ℝ) ^ 2) =
      (x * ((j : ℝ) - i) * ((j : ℝ) + i)) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
    field_simp
    ring
  rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    x * ((j : ℝ) - i) * ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) ≤
        x * ((j : ℝ) - i) * (8 * (N : ℝ) ^ 3 * ((j : ℝ) + i)) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg hx (sub_nonneg.mpr hij'))
    _ = _ := by ring

private lemma approximate_reciprocal_block {x : ℝ} (hx : 0 ≤ x) {N Q n : ℕ}
    (hN : 0 < N) (hn : N ≤ n) (hQ : 0 < Q)
    (hscale : x * (Q : ℝ) ^ 3 ≤ (N : ℝ) ^ 3) (r : ℚ) (hr : r.den ≤ Q)
    (ha : |-x / (n : ℝ) ^ 2 - r| ≤ 1 / (((Q : ℝ) + 1) * r.den)) :
    |∑ j ∈ range r.den, centeredFract (x / (n + j : ℕ))| ≤ 5 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := hN'.trans_le hn'
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr' : (r.den : ℝ) ≤ Q := by exact_mod_cast hr
  apply (abs_sum_centeredFract_approx (x / n) r (δ := 2 / Q) ?_).trans
  · calc
      _ ≤ 1 / 2 + 2 * (2 / (Q : ℝ)) * Q := by gcongr
      _ ≤ _ := by field_simp; linarith
  intro j hj
  have hj' : (j : ℝ) ≤ r.den := by exact_mod_cast hj.le
  have hjQ := hj'.trans hr'
  have he : x / (n + j : ℕ) - (x / n + (j : ℝ) * r) =
      x * (j : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) + j)) +
        (j : ℝ) * (-x / (n : ℝ) ^ 2 - r) := by
    push_cast
    have hnj : (0 : ℝ) < (n : ℝ) + j := by positivity
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity :
    0 ≤ x * (j : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) + j))),
    abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  have hnum : x * (j : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) + j)) ≤ 1 / Q := by
    rw [div_le_div_iff₀ (by positivity) hQ']
    calc
      _ ≤ x * (Q : ℝ) ^ 2 * Q := by gcongr
      _ = x * (Q : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) ^ 3 := hscale
      _ ≤ _ := by
        rw [one_mul, pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ hN'.le hn' 2)
          (hn'.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))) hN'.le (sq_nonneg _)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hrat : (j : ℝ) * |-x / (n : ℝ) ^ 2 - r| ≤ 1 / Q := by
    calc
      _ ≤ (r.den : ℝ) * (1 / (((Q : ℝ) + 1) * r.den)) :=
        mul_le_mul hj' ha (abs_nonneg _) hden.le
      _ = 1 / ((Q : ℝ) + 1) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le hQ' (by linarith)
  calc
    _ ≤ 1 / (Q : ℝ) + 1 / Q := add_le_add hnum hrat
    _ = _ := by ring

-- Group block starts by their approximating slope, then count slopes of each denominator.
private lemma count_rational_blocks {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    {x : ℝ} (hx : 0 < x) (r : ℕ → ℚ) (S : Finset ℕ)
    (hS : S ⊆ Icc N (2 * N))
    (hr : ∀ n ∈ S, (r n).den ≤ Q ∧
      |-x / (n : ℝ) ^ 2 - (r n : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (r n).den))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i + (r i).den ≤ j) :
    let L := x / (N : ℝ) ^ 2
    let D := 16 * (N : ℝ) ^ 3 / (x * Q)
    (S.card : ℝ) ≤ (L * D + 3 * D) * (harmonic Q : ℝ) + (2 * L * Q + 6) * Q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let L := x / (N : ℝ) ^ 2
  let slope := x / (8 * (N : ℝ) ^ 3)
  let D := 16 * (N : ℝ) ^ 3 / (x * Q)
  change (S.card : ℝ) ≤ (L * D + 3 * D) * (harmonic Q : ℝ) + (2 * L * Q + 6) * Q
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hSlope : 0 < slope := by dsimp [slope]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDSlope : D * slope = 2 / Q := by
    dsimp [D, slope]
    field_simp
    ring
  let T := S.image r
  have hnum (t : ℚ) (ht : t ∈ T) :
      -(t.den : ℝ) * L - 1 ≤ t.num ∧ (t.num : ℝ) ≤ 1 := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    let d : ℝ := (r n).den
    have hd : 0 < d := Nat.cast_pos.mpr (r n).pos
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (hS hn)).1
    have hn₀ := hN'.trans_le hnR
    have hs : -L ≤ -x / (n : ℝ) ^ 2 := by
      dsimp [L]
      rw [neg_div]
      exact neg_le_neg (by gcongr)
    have hg : -x / (n : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le)
      (sq_nonneg _)
    have hb := (hr n hn).2
    rw [Rat.cast_def, ← div_div] at hb
    have hc : |(-x / (n : ℝ) ^ 2) * d - (r n).num| ≤ 1 := by
      have hq₁ : (1 : ℝ) ≤ (Q : ℝ) + 1 := by linarith
      calc
        _ = |(-x / (n : ℝ) ^ 2 - (r n).num / d) * d| := by
          rw [sub_mul, div_mul_cancel₀ _ hd.ne']
        _ = |-x / (n : ℝ) ^ 2 - (r n).num / d| * d := by rw [abs_mul, abs_of_pos hd]
        _ ≤ (1 / ((Q : ℝ) + 1) / d) * d := mul_le_mul_of_nonneg_right hb hd.le
        _ ≤ _ := by rw [div_mul_cancel₀ _ hd.ne']; exact div_le_self zero_le_one hq₁
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
    have hl' := mul_le_mul_of_nonneg_right hs hd.le
    have hu' := mul_nonpos_of_nonpos_of_nonneg hg hd.le
    change -d * L - 1 ≤ (r n).num ∧ ((r n).num : ℝ) ≤ 1
    constructor <;> linarith
  have hcard (t : ℚ) :
      ((S.filter fun n => r n = t).card : ℝ) ≤ D / (t.den : ℝ) ^ 2 + 2 := by
    have ht : (0 : ℝ) < t.den := Nat.cast_pos.mpr t.pos
    have hE : 0 ≤ D / (t.den : ℝ) := by positivity
    have he := spaced_card_le t.pos (S.filter fun n => r n = t) (D / t.den) hE
    rw [pow_two, ← div_div]
    apply he
    · intro i hi j hj hij
      obtain ⟨hiS, hiR⟩ := mem_filter.mp hi
      rw [← hiR]
      exact hsep i hiS j (mem_filter.mp hj).1 hij
    intro i hi j hj hij
    obtain ⟨hiS, hiR⟩ := mem_filter.mp hi
    obtain ⟨hjS, hjR⟩ := mem_filter.mp hj
    have h₁ := (hr i hiS).2
    have h₂ := (hr j hjS).2
    rw [hiR] at h₁
    rw [hjR] at h₂
    have hsep' := reciprocal_slope_separation hx.le hN (mem_Icc.mp (hS hiS)).1
      hij (mem_Icc.mp (hS hjS)).2
    have hcomp : 1 / (((Q : ℝ) + 1) * t.den) ≤ 1 / ((Q : ℝ) * t.den) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    apply (le_div_iff₀ ht).2
    apply (le_of_mul_le_mul_left ?_ hSlope)
    have hstep : slope * ((j : ℝ) - i) ≤ 2 / ((Q : ℝ) * t.den) := by
      have hupper := (abs_le.mp (h₂.trans hcomp)).2
      have hlower := (abs_le.mp (h₁.trans hcomp)).1
      calc
        _ ≤ _ := hsep'
        _ ≤ 1 / ((Q : ℝ) * t.den) + 1 / ((Q : ℝ) * t.den) := by linarith only [hupper, hlower]
        _ = _ := by ring
    have hre : 2 / ((Q : ℝ) * t.den) * t.den = slope * D := by
      rw [mul_comm slope, hDSlope, ← div_div, div_mul_cancel₀ _ ht.ne']
    rw [← mul_assoc, ← hre]
    exact mul_le_mul_of_nonneg_right hstep ht.le
  have hT (t : ℚ) (ht : t ∈ T) : t.den ∈ Icc 1 Q := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨(r n).pos, (hr n hn).1⟩
  have hbound : (S.card : ℝ) ≤ ∑ d ∈ Icc 1 Q, ((d : ℝ) * L + 3) *
      (D / (d : ℝ) ^ 2 + 2) := by
    calc
      _ = ∑ t ∈ T, ((S.filter fun n => r n = t).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise (fun n hn => mem_image_of_mem r hn)
      _ ≤ ∑ t ∈ T, (D / (t.den : ℝ) ^ 2 + 2) := sum_le_sum fun t _ => hcard t
      _ = ∑ d ∈ Icc 1 Q, ((T.filter fun t => t.den = d).card : ℝ) *
          (D / (d : ℝ) ^ 2 + 2) := by
        refine (sum_fiberwise_of_maps_to' hT (fun d : ℕ => D / (d : ℝ) ^ 2 + 2)).symm.trans ?_
        refine sum_congr rfl fun d _ => ?_
        rw [sum_const]
        exact nsmul_eq_mul _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro d _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact count_rationals hL fun t ht => ⟨(mem_filter.mp ht).2,
          (mem_filter.mp ht).2 ▸ hnum t (mem_filter.mp ht).1⟩
  refine hbound.trans ?_
  have hterm (d : ℕ) (hd : d ∈ Icc 1 Q) : ((d : ℝ) * L + 3) *
      (D / (d : ℝ) ^ 2 + 2) ≤ (L * D + 3 * D) * (d : ℝ)⁻¹ + (2 * L * Q + 6) := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hdQ : (d : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hd).2
    have hd₀ : (0 : ℝ) < d := by linarith
    have hdinv : 1 / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) :=
      one_div_le_one_div_of_le hd₀ (by nlinarith)
    calc
      _ = L * D * (d : ℝ)⁻¹ + 3 * D * (1 / (d : ℝ) ^ 2) + (2 * L * d + 6) := by
        field_simp
        ring
      _ ≤ _ := by
        rw [add_mul, ← one_div (d : ℝ)]
        gcongr
  refine (sum_le_sum hterm).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact le_of_eq (by ring)

private lemma dyadic_reciprocal_error {x : ℝ} (hx : 1 ≤ x) {H N b : ℕ}
    (hH : 0 < H) (hxH : x ≤ (H : ℝ) ^ 3) (hHN : H ≤ N)
    (hN : (N : ℝ) ^ 2 ≤ x) (hNb : N ≤ b) (hb : b ≤ 2 * N) :
    |∑ n ∈ Ico N b, centeredFract (x / (n : ℝ))| ≤
      700 * H * (1 + Real.log x) := by
  classical
  let Q := N / H
  have hQ : 0 < Q := Nat.div_pos hHN hH
  have hN₀ := hH.trans_le hHN
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQH : (Q : ℝ) * H ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N H
  have hNQ : (N : ℝ) ≤ 2 * Q * H := by
    have h := Nat.lt_mul_div_succ N hH
    have hn : N ≤ (Q + 1) * H := by
      dsimp [Q]
      simpa only [mul_comm H] using h.le
    have hh : (Q + 1) * H ≤ (2 * Q) * H :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hn.trans hh
  have hscale : x * (Q : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := calc
    _ ≤ (H : ℝ) ^ 3 * (Q : ℝ) ^ 3 := by gcongr
    _ = ((Q : ℝ) * H) ^ 3 := by ring
    _ ≤ _ := by gcongr
  have hlim : (Q : ℝ) ≤ H := by
    have hh : (H : ℝ) ^ 3 ≤ ((H : ℝ) ^ 2) ^ 2 := by
      calc
        _ ≤ (H : ℝ) ^ 3 * H := le_mul_of_one_le_right (by positivity) hH₁
        _ = _ := by ring
    have hn : (N : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hm : (Q : ℝ) * H ≤ (H : ℝ) * H := by simpa only [pow_two] using hQH.trans hn
    exact le_of_mul_le_mul_right hm hH'
  choose r hr hden using fun n : ℕ => Real.exists_rat_abs_sub_le_and_den_le
    (-x / (n : ℝ) ^ 2) hQ
  obtain ⟨S, hS, hsep, hsum⟩ := bounded_blocks
    (fun n => centeredFract (x / (n : ℝ))) (fun n => (r n).den) Q N b hNb
    (fun n _ => ⟨(r n).pos, hden n⟩) (fun n => abs_centeredFract _) (fun n hn _ =>
      approximate_reciprocal_block hx₀.le hN₀ (mem_Ico.mp hn).1 hQ hscale (r n) (hden n) (hr n))
  have hS' : S ⊆ Icc N (2 * N) := fun n hn =>
    mem_Icc.mpr ⟨(mem_Ico.mp (hS hn)).1, (mem_Ico.mp (hS hn)).2.le.trans hb⟩
  have hcard := count_rational_blocks hN₀ hQ hx₀ r S hS'
    (fun n _ => ⟨hden n, hr n⟩) hsep
  let L := x / (N : ℝ) ^ 2
  let D := 16 * (N : ℝ) ^ 3 / (x * Q)
  change (S.card : ℝ) ≤ (L * D + 3 * D) * (harmonic Q : ℝ) + (2 * L * Q + 6) * Q at hcard
  have hLD : L * D ≤ 32 * H := by
    have hEq : L * D = 16 * (N : ℝ) / Q := by dsimp [L, D]; field_simp
    rw [hEq, div_le_iff₀ hQ']
    linarith only [hNQ]
  have hD : D ≤ 32 * H := by
    have hL : 1 ≤ L := (one_le_div (by positivity)).2 hN
    exact (le_mul_of_one_le_left (by dsimp [D]; positivity) hL).trans hLD
  have hLQ : L * (Q : ℝ) ^ 2 ≤ H := by
    dsimp [L]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hq : ((Q : ℝ) * H) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
    have hh : x * (Q : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 * (Q : ℝ) ^ 2 := by gcongr
    have hp := mul_le_mul_of_nonneg_left hq hH'.le
    nlinarith only [hh, hp]
  have hlog : (harmonic Q : ℝ) ≤ 1 + Real.log x := by
    have hQx : (Q : ℝ) ≤ x := by
      have hQN : (Q : ℝ) ≤ N := (le_mul_of_one_le_right hQ'.le hH₁).trans hQH
      refine hQN.trans ((le_trans ?_ hN) : (N : ℝ) ≤ x)
      have hN₁ : (1 : ℝ) ≤ N := hH₁.trans (by exact_mod_cast hHN)
      nlinarith
    exact (harmonic_le_one_add_log Q).trans
      (by linarith [Real.log_le_log hQ' hQx])
  have hlog₀ := Real.log_nonneg hx
  have hh₀ : 0 ≤ (harmonic Q : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    positivity
  have hfirst : (L * D + 3 * D) * (harmonic Q : ℝ) ≤
      128 * H * (1 + Real.log x) := by
    apply mul_le_mul (by linarith only [hLD, hD]) hlog hh₀ (by positivity)
  have hsecond : (2 * L * Q + 6) * Q ≤ 8 * H := by
    nlinarith only [hLQ, hlim]
  have hmain := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hcard (by norm_num)) le_rfl)
  nlinarith only [hmain, hfirst, hsecond, hlim, mul_nonneg hH'.le hlog₀]

private lemma reciprocal_fract_bound {x : ℝ} (hx : 1 ≤ x) (B : ℕ)
    (hB : (B : ℝ) ^ 2 ≤ x) :
    |∑ n ∈ Icc 1 B, centeredFract (x / (n : ℝ))| ≤
      5000 * x ^ (1 / 3 : ℝ) * (1 + Real.log x) ^ 2 := by
  let z := x ^ (1 / 3 : ℝ)
  let H := ⌈z⌉₊
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hH : 0 < H := by
    have : z ≤ (H : ℝ) := Nat.le_ceil _
    exact_mod_cast (zero_lt_one.trans_le (hz.trans this))
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hz₃ : z ^ 3 = x := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx)]
    norm_num
  have hxH : x ≤ (H : ℝ) ^ 3 := hz₃ ▸ pow_le_pow_left₀ (by positivity) (Nat.le_ceil z) _
  have hHle : (H : ℝ) ≤ 2 * z := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
    linarith
  have hlo := Real.log_nonneg hx
  have hI (K : ℕ) : Icc 1 K = Ico 1 (K + 1) := by ext n; simp
  have hall (j B : ℕ) (hB : (B : ℝ) ^ 2 ≤ x) (h : B < H * 2 ^ j) :
      |∑ n ∈ Icc 1 B, centeredFract (x / (n : ℝ))| ≤ H + 700 * H * (1 + Real.log x) * j := by
    induction j generalizing B with
    | zero =>
      simp only [pow_zero, mul_one] at h
      calc
        _ ≤ ∑ n ∈ Icc 1 B, |centeredFract (x / (n : ℝ))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Icc 1 B, (1 / 2 : ℝ) := sum_le_sum fun n _ => abs_centeredFract _
        _ ≤ _ := by
          simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
            Nat.cast_zero, mul_zero, add_zero]
          have hh : (B : ℝ) ≤ H := by exact_mod_cast h.le
          linarith
    | succ j ih =>
      let N := H * 2 ^ j
      by_cases hBN : B < N
      · exact (ih B hB hBN).trans (by
          push_cast
          nlinarith [mul_nonneg (zero_le_one.trans hH₁) hlo])
      have hNB := le_of_not_gt hBN
      have h₁ : 1 ≤ N := (Nat.mul_pos hH (by positivity))
      have hHN : H ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
      have h₂ : (N : ℝ) ^ 2 ≤ x :=
        (pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.cast_le.mpr hNB) 2).trans hB
      have htail : |∑ n ∈ Ico N (B + 1), centeredFract (x / (n : ℝ))| ≤
          700 * H * (1 + Real.log x) := by
        apply dyadic_reciprocal_error hx hH hxH hHN h₂ (by omega)
        rw [pow_succ, ← mul_assoc] at h
        exact Nat.succ_le_of_lt (by simpa only [N, mul_comm 2 (H * 2 ^ j)] using h)
      have hhead := ih (N - 1) (le_trans (by
        gcongr
        exact_mod_cast (show N - 1 ≤ B by omega)) hB) (by dsimp [N] at *; omega)
      have he : N - 1 + 1 = N := by omega
      rw [hI, he] at hhead
      rw [hI, ← sum_Ico_consecutive _ h₁ (by omega : N ≤ B + 1)]
      refine ((abs_add_le _ _).trans (add_le_add hhead htail)).trans ?_
      push_cast
      ring_nf
      exact le_rfl
  rcases Nat.eq_zero_or_pos B with rfl | hB₀
  · rw [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, abs_zero]
    positivity
  let j := Nat.log 2 B + 1
  have hj : B < H * 2 ^ j :=
    (Nat.lt_pow_succ_log_self (by decide) B).trans_le (Nat.le_mul_of_pos_left _ hH)
  have hb₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB₀
  have hBx : (B : ℝ) ≤ x := (by nlinarith : (B : ℝ) ≤ (B : ℝ) ^ 2).trans hB
  have hjlog : (j : ℝ) ≤ 1 + 2 * Real.log x := by
    have hp : (2 : ℝ) ^ Nat.log 2 B ≤ x :=
      (show (2 : ℝ) ^ Nat.log 2 B ≤ B by exact_mod_cast Nat.pow_log_le_self 2 hB₀.ne').trans hBx
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh
    have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h ⊢
      linarith
    have h := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 B))
    dsimp [j]
    push_cast
    linarith
  refine (hall j B hB hj).trans ?_
  calc
    _ ≤ 2 * z + 700 * (2 * z) * (1 + Real.log x) * (1 + 2 * Real.log x) := by gcongr
    _ ≤ _ := by
      change _ ≤ 5000 * z * (1 + Real.log x) ^ 2
      nlinarith only [hz, hlo, mul_nonneg (show 0 ≤ z by linarith) hlo,
        mul_nonneg (show 0 ≤ z by linarith) (sq_nonneg (Real.log x))]

private lemma divisorTotal_hyperbola (x : ℝ) (B : ℕ)
    (hB : B * B ≤ ⌊x⌋₊) (hN : ⌊x⌋₊ < (B + 1) * (B + 1)) :
    divisorTotal x + (B : ℝ) ^ 2 = 2 * ∑ i ∈ Icc 1 B, (⌊x / i⌋₊ : ℝ) := by
  let N := ⌊x⌋₊
  let A := Icc 1 B
  let L := Ioc B N
  let T := Icc 1 N
  let c (i j : ℕ) : ℕ := if i * j ≤ N then 1 else 0
  have hBN : B ≤ N := by nlinarith
  have hsplit : T = A ∪ L := by
    ext i
    simp only [T, A, L, mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint A L := disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  have hrow (i : ℕ) (hi : 0 < i) : ∑ j ∈ T, c i j = N / i := by
    have he : T.filter (fun j => i * j ≤ N) = Icc 1 (N / i) := by
      ext j
      simp only [T, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hi, mul_comm j i]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, (Nat.le_mul_of_pos_left j hi).trans h.2⟩, h.2⟩
    simp only [c, ← card_filter, he, Nat.card_Icc, Nat.add_sub_cancel]
  have hLL (i : ℕ) (hi : i ∈ L) : ∑ j ∈ L, c i j = 0 := by
    refine sum_eq_zero fun j hj => ite_eq_right (not_le.mpr ?_)
    exact hN.trans_le (Nat.mul_le_mul (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1)
  have hAA (i : ℕ) (hi : i ∈ A) : ∑ j ∈ A, c i j = B := by
    have h (j : ℕ) (hj : j ∈ A) : c i j = 1 :=
      ite_eq_left ((Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp hj).2).trans hB)
    simp [sum_congr rfl h, A]
  have hcross : ∑ i ∈ L, ∑ j ∈ A, c i j = ∑ j ∈ A, ∑ i ∈ L, c j i := by
    rw [sum_comm]
    simp only [c, mul_comm]
  have hshort : ∑ i ∈ A, N / i = B * B + ∑ i ∈ A, ∑ j ∈ L, c i j := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ T, c i j :=
        sum_congr rfl fun i hi => (hrow i (mem_Icc.mp hi).1).symm
      _ = _ := by
        rw [hsplit]
        simp_rw [sum_union hd, sum_add_distrib]
        rw [sum_congr rfl hAA]
        simp [A]
  have hlarge : ∑ i ∈ L, N / i = ∑ j ∈ A, ∑ i ∈ L, c j i := by
    rw [← hcross]
    refine sum_congr rfl fun i hi => ?_
    rw [← hrow i (Nat.zero_le B |>.trans_lt (mem_Ioc.mp hi).1), hsplit, sum_union hd, hLL i hi,
      add_zero]
  have htot : ∑ i ∈ T, i.divisors.card = ∑ i ∈ T, N / i := by
    have ht : T = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N
    simpa only [ht, sigma_zero_apply] using sum_Ioc_sigma0_eq_sum_div N
  have he : (∑ i ∈ T, i.divisors.card) + B * B = 2 * ∑ i ∈ A, N / i := by
    rw [htot, hsplit, sum_union hd, hlarge]
    omega
  simp only [divisorTotal, Nat.floor_div_natCast, pow_two]
  exact_mod_cast he

-- The half-term in the harmonic expansion cancels the mean of the fractional parts.
private lemma smooth_divisor_error {x : ℝ} (hx : 1 ≤ x) (B : ℕ)
    (hB : 1 ≤ B) (hlo : (B : ℝ) ^ 2 ≤ x) (hhi : x ≤ ((B : ℝ) + 1) ^ 2) :
    |2 * x * (harmonic B : ℝ) - B - (B : ℝ) ^ 2 - x * Real.log x - linearTerm * x| ≤ 20 := by
  let b : ℝ := B
  have hb : 1 ≤ b := by dsimp [b]; exact_mod_cast hB
  have hb₀ : 0 < b := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  change b ^ 2 ≤ x at hlo
  change x ≤ (b + 1) ^ 2 at hhi
  have hxb : x ≤ 4 * b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hdiff : x - b ^ 2 ≤ 3 * b := by nlinarith
  have hH := abs_le.mp (Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hB)
  let R := (harmonic B : ℝ) - Real.log b - Real.eulerMascheroniConstant - 1 / (2 * b)
  have hR : |2 * x * R| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * x)]
    calc
      2 * x * |R| ≤ 2 * x * (1 / b ^ 2) := by
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hH) (by positivity)
      _ ≤ 8 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hlin : |x / b - b| ≤ 3 := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hb₀]
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hb₀]
      nlinarith
  let v := x / b ^ 2
  have hv : 0 < v := by dsimp [v]; positivity
  have hlogv : Real.log v = Real.log x - 2 * Real.log b := by
    dsimp only [v]
    rw [Real.log_div hx₀.ne' (pow_ne_zero _ hb₀.ne'), Real.log_pow]
    norm_num
  have hrem : |x * Real.log v - (x - b ^ 2)| ≤ 9 := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hv) hx₀.le
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hx₀.le
    have he₁ : x * (1 - v⁻¹) = x - b ^ 2 := by dsimp [v]; field_simp
    have he₂ : x * (v - 1) - (x - b ^ 2) = (x - b ^ 2) ^ 2 / b ^ 2 := by
      dsimp [v]
      field_simp
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hlo) hdiff 2
    have h₃ : (x - b ^ 2) ^ 2 / b ^ 2 ≤ 9 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [he₁] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  change |2 * x * (harmonic B : ℝ) - b - b ^ 2 - x * Real.log x - linearTerm * x| ≤ 20
  have he : 2 * x * (harmonic B : ℝ) - b - b ^ 2 - x * Real.log x - linearTerm * x =
      2 * x * R + (x / b - b) - (x * Real.log v - (x - b ^ 2)) := by
    rw [hlogv]
    dsimp [R, linearTerm]
    field_simp
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hR hlin)) hrem).trans
    (by norm_num))

private lemma divisorError_third {s : ℝ} (hs : 1 / 3 < s) :
    divisorError =O[atTop] fun x : ℝ => x ^ s := by
  let t := (s - 1 / 3) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  apply IsBigO.of_bound (20 + 10000 * (1 + 1 / t) ^ 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let B := Nat.sqrt ⌊x⌋₊
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hB : 1 ≤ B := Nat.le_sqrt.mpr (by simpa using hfloor)
  have hbb : B * B ≤ ⌊x⌋₊ := Nat.sqrt_le _
  have hnext : ⌊x⌋₊ < (B + 1) * (B + 1) := Nat.lt_succ_sqrt _
  have hlo : (B : ℝ) ^ 2 ≤ x := by
    simpa only [Nat.cast_mul, pow_two] using (Nat.le_floor_iff hx₀.le).mp hbb
  have hhi : x ≤ ((B : ℝ) + 1) ^ 2 := by
    refine (Nat.lt_floor_add_one x).le.trans ?_
    exact_mod_cast (show ⌊x⌋₊ + 1 ≤ (B + 1) ^ 2 by
      simpa only [pow_two] using Nat.succ_le_of_lt hnext)
  let F := ∑ i ∈ Icc 1 B, centeredFract (x / i)
  have hsum : (∑ i ∈ Icc 1 B, (⌊x / i⌋₊ : ℝ)) = x * (harmonic B : ℝ) - F - B / 2 := by
    have hterm (i : ℕ) : (⌊x / i⌋₊ : ℝ) = x * (i : ℝ)⁻¹ - centeredFract (x / i) - 1 / 2 := by
      rw [natCast_floor_eq_intCast_floor (div_nonneg hx₀.le (Nat.cast_nonneg i))]
      simp only [centeredFract, Int.fract, div_eq_mul_inv]
      ring
    simp only [hterm, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, F]
    ring
  have htotal := divisorTotal_hyperbola x B hbb hnext
  rw [hsum] at htotal
  have hmain : divisorError x =
      (2 * x * (harmonic B : ℝ) - B - (B : ℝ) ^ 2 - x * Real.log x - linearTerm * x) - 2 * F := by
    unfold divisorError
    linarith only [htotal]
  have hF : |F| ≤ 5000 * x ^ (1 / 3 : ℝ) * (1 + Real.log x) ^ 2 :=
    reciprocal_fract_bound hx _ hlo
  have hlog : 1 + Real.log x ≤ (1 + 1 / t) * x ^ t := by
    have h₁ := Real.one_le_rpow hx ht.le
    have h₂ := Real.log_le_rpow_div hx₀.le ht
    rw [div_eq_mul_inv] at h₂
    rw [add_mul, one_mul, one_div, mul_comm t⁻¹]
    linarith
  have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hlog 2
  have hpow : x ^ (1 / 3 : ℝ) * (x ^ t) ^ 2 = x ^ s := by
    rw [sq, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
    congr 1
    dsimp [t]
    ring
  have hprod : 10000 * x ^ (1 / 3 : ℝ) * (1 + Real.log x) ^ 2 ≤
      10000 * (1 + 1 / t) ^ 2 * x ^ s := by
    calc
      _ ≤ 10000 * x ^ (1 / 3 : ℝ) * ((1 + 1 / t) * x ^ t) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by rw [← hpow]; ring
  rw [Real.norm_eq_abs, hmain, Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le s)]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ 20 + 2 * |F| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (smooth_divisor_error hx B hB hlo hhi) le_rfl
    _ ≤ _ := by
      nlinarith only [hF, hprod, Real.one_le_rpow hx (by linarith : 0 ≤ s)]

/-- **Asymptotic for the divisor function summed over $k$-free integers.** Let $k \ge 2$ be a
natural number, let $q_k$ be the indicator of $k$-free integers (the indicator of
$B_\kappa$-free integers for the constant function $\kappa = k$), let $\tau(n)$ be the number of
positive divisors of $n$, let $\gamma$ be the Euler–Mascheroni constant, let
$\Delta(x) = \sum_{1 \le n \le x} \tau(n) - x \log x - (2\gamma - 1) x$ be the Dirichlet divisor
error term, and put

$$c_k = \prod_p \Bigl(1 - \frac{k + 1}{p^k} + \frac{k}{p^{k+1}}\Bigr),$$

the product running over all primes $p$. Then there is a real constant $\beta_k$ such that
$E(x) = \sum_{1 \le n \le x} q_k(n) \tau(n) - c_k x \log x - \beta_k x$ satisfies the following
as $x \to \infty$. If $k \le 3$, then $E(x) = O(x^{1/k + \varepsilon})$ for every
$\varepsilon > 0$. If $k \ge 4$, then for every real $\eta \ge 1/4$ with $\Delta(x) = O(x^\eta)$,
$E(x) = O(x^{\eta + \varepsilon})$ for every $\varepsilon > 0$.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Corollary 1 (`integers-2024-A75-cor-1`). -/
public theorem kFree_divisor_sum_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    ∃ β : ℝ,
      let err : ℝ → ℝ := fun x =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (bFreeIndicator (fun _ => k) n : ℝ) * n.divisors.card) -
          (∏' p : Nat.Primes, (1 - (k + 1) / (p : ℝ) ^ k + k / (p : ℝ) ^ (k + 1))) *
            x * Real.log x - β * x
      (k ≤ 3 → ∀ ε : ℝ, 0 < ε → err =O[atTop] fun x => x ^ ((1 : ℝ) / k + ε)) ∧
        (4 ≤ k → ∀ η : ℝ, 1 / 4 ≤ η →
          ((fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) - x * Real.log x -
              (2 * Real.eulerMascheroniConstant - 1) * x) =O[atTop] fun x => x ^ η) →
            ∀ ε : ℝ, 0 < ε → err =O[atTop] fun x => x ^ (η + ε)) := by
  refine ⟨∑' n, logMoment k n, ?_⟩
  let E (x : ℝ) := (∑ n ∈ Icc 1 ⌊x⌋₊, restrictedCount k n) -
    leadingCoefficient k * x * Real.log x - (∑' n, logMoment k n) * x
  have hE (s : ℝ) (hs : 1 / (k : ℝ) < s) (hs₁ : s < 1)
      (h : divisorError =O[atTop] fun x : ℝ => x ^ s) :
      E =O[atTop] fun x : ℝ => x ^ s := transfer_divisor_error hk hs hs₁ h
  have hrewrite (s : ℝ) (h : E =O[atTop] fun x : ℝ => x ^ s) :
      (fun x : ℝ =>
        (∑ n ∈ Icc 1 ⌊x⌋₊, (bFreeIndicator (fun _ => k) n : ℝ) * n.divisors.card) -
          leadingCoefficient k * x * Real.log x - (∑' n, logMoment k n) * x)
        =O[atTop] fun x : ℝ => x ^ s := by
    simpa only [E, restrictedCount, pmul_apply, intCoe_apply, natCoe_apply, sigma_zero_apply]
      using h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hhalf : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk'
  have huncond (ε : ℝ) (hε : 0 < ε) : E =O[atTop] fun x : ℝ => x ^ (1 / 2 + ε) := by
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 1 / 2 < s ∧ s < min 1 (1 / 2 + ε) :=
      exists_between (lt_min (by norm_num) (by linarith))
    exact (hE s (hhalf.trans_lt hs) (lt_of_lt_of_le hs' (min_le_left ..))
      (divisorError_half.trans (rpow_majorant hs.le))).trans
        (rpow_majorant (hs'.le.trans (min_le_right ..)))
  constructor
  · intro hk₃ ε hε
    have hthird : 1 / (3 : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hk₃)
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 1 / (k : ℝ) < s ∧ s < min 1 (1 / (k : ℝ) + ε) :=
      exists_between (lt_min (by linarith) (by linarith))
    exact hrewrite _ ((hE s hs (hs'.trans_le (min_le_left ..))
      (divisorError_third (hthird.trans_lt hs))).trans
      (rpow_majorant (hs'.le.trans (min_le_right ..))))
  intro hk₄ η hη₄ h ε hε
  apply hrewrite
  have hη : 1 / (k : ℝ) ≤ η :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hk₄)).trans hη₄
  by_cases hη₁ : η < 1
  · obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, η < s ∧ s < min 1 (η + ε) :=
      exists_between (lt_min hη₁ (by linarith))
    exact (hE s (hη.trans_lt hs) (lt_of_lt_of_le hs' (min_le_left ..))
      (h.trans (rpow_majorant hs.le))).trans
        (rpow_majorant (hs'.le.trans (min_le_right ..)))
  · exact (huncond ε hε).trans (rpow_majorant (by linarith [le_of_not_gt hη₁]))

end MetaMathlibExt
