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

import MathlibExt.NumberTheory.ArithmeticFunction.PrimePowerValues
import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Divisor sums over B-free integers

`MetaMathlibExt.bFree_divisor_sum_asymptotic` gives the leading Euler product, a linear
secondary term, and error bounds for the sum of the divisor function over B-free integers.
The proof transfers ordinary divisor estimates by Dirichlet convolution. For the cube-root
bound it groups the terms of the hyperbola sum into blocks with rationally approximated slopes.
-/

namespace MetaMathlibExt

open ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma
open Finset

@[expose] public section

-- Multiplying the local divisor series by this correction truncates it below exponent κ p.
private noncomputable def kernel (κ : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ofPrimePowerValues fun p e =>
    (if e = κ p then -((κ p : ℝ) + 1) else 0) + (if e = κ p + 1 then (κ p : ℝ) else 0)

private theorem kernel_pow {κ : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hk : 0 < κ p) (e : ℕ) :
    kernel κ (p ^ e) = (if e = 0 then 1 else 0) +
      (if e = κ p then -((κ p : ℝ) + 1) else 0) +
      (if e = κ p + 1 then (κ p : ℝ) else 0) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [kernel, (isMultiplicative_ofPrimePowerValues _).map_one, hk.ne]
  · simp [kernel, ofPrimePowerValues_prime_pow _ hp he, he]

private noncomputable abbrev tau : ArithmeticFunction ℝ := ↑(σ 0)

private noncomputable def weighted (κ : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ofPrimePowerValues fun p e => if e < κ p then (e : ℝ) + 1 else 0

private theorem weighted_apply {κ : ℕ → ℕ} (hk : ∀ p : ℕ, p.Prime → 0 < κ p) (n : ℕ) :
    weighted κ n = (bFreeIndicator κ n : ℝ) * n.divisors.card := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : (∀ p ∈ n.primeFactors, n.factorization p < κ p) ↔
      ∀ p : ℕ, p.Prime → ¬ p ^ κ p ∣ n := by
    constructor
    · intro h p hp
      rw [hp.pow_dvd_iff_le_factorization hn, not_le]
      by_cases hmem : p ∈ n.primeFactors
      · exact h p hmem
      · rw [Finsupp.notMem_support_iff.mp hmem]
        exact hk p hp
    · intro h p hp
      exact lt_of_not_ge fun he => h p (Nat.prime_of_mem_primeFactors hp)
        (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr he)
  rw [weighted, ofPrimePowerValues_apply_of_ne_zero _ hn, Finsupp.prod,
    n.support_factorization, Finset.prod_ite_zero, Nat.card_divisors hn]
  simp only [hc, bFreeIndicator, coe_mk, hn, ne_eq, not_false_eq_true, true_and,
    Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  split <;> simp

private theorem tau_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p ^ e) = (e : ℝ) + 1 := by
  simp only [tau, natCoe_apply, sigma_zero_apply_prime_pow hp, Nat.cast_add, Nat.cast_one]

private theorem kernel_convolution {κ : ℕ → ℕ} (hk : ∀ p : ℕ, p.Prime → 0 < κ p) :
    kernel κ * tau = weighted κ := by
  have h₁ : (kernel κ * tau).IsMultiplicative :=
    (isMultiplicative_ofPrimePowerValues _).mul isMultiplicative_sigma.natCast
  have h₂ : (weighted κ).IsMultiplicative := isMultiplicative_ofPrimePowerValues _
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ h₁ _ h₂).mpr
  intro p a hp
  rcases eq_or_ne a 0 with rfl | ha
  · rw [pow_zero, h₁.map_one, h₂.map_one]
  rw [weighted, ofPrimePowerValues_prime_pow _ hp ha, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => kernel κ i * tau j), Nat.sum_divisors_prime_pow hp]
  trans ∑ e ∈ range (a + 1), ((if e = 0 then 1 else 0) +
      (if e = κ p then -((κ p : ℝ) + 1) else 0) +
      (if e = κ p + 1 then (κ p : ℝ) else 0)) * (((a - e : ℕ) : ℝ) + 1)
  · refine sum_congr rfl fun e he => ?_
    rw [Nat.pow_div (by simpa using he : e ≤ a) hp.pos, tau_pow hp, kernel_pow hp (hk p hp)]
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_range, Nat.zero_lt_succ, ite_true, Nat.sub_zero]
  split_ifs <;> try omega
  all_goals try rw [Nat.cast_sub (by omega)]
  all_goals try rw [Nat.cast_sub (by omega)]
  all_goals try rw [show a = κ p by omega]
  all_goals (push_cast; ring)

private noncomputable def divisorSum (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

private theorem weighted_sum {κ : ℕ → ℕ} (hk : ∀ p : ℕ, p.Prime → 0 < κ p) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (bFreeIndicator κ n : ℝ) * n.divisors.card) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, kernel κ n * divisorSum (x / n) := by
  have hi (N : ℕ) : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N
  simp only [← weighted_apply hk, ← kernel_convolution hk, divisorSum,
    hi, sum_Ioc_mul_eq_sum_sum, Nat.floor_div_natCast,
    tau, natCoe_apply, sigma_zero_apply]

private theorem summable_kernel {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) {s : ℝ} (hs : 1 / (K : ℝ) < s) :
    Summable fun n : ℕ => |kernel κ n| * (n : ℝ) ^ (-s) := by
  let t : ℝ := (s + 1 / K) / 2
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ht : 1 / (K : ℝ) < t := by dsimp [t]; linarith
  have ht' : t < s := by dsimp [t]; linarith
  have ht₀ : 0 < t := lt_trans (by positivity) ht
  let r : ℝ := (2 : ℝ) ^ (t - s)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let F : ArithmeticFunction ℂ :=
    ⟨fun n => ((kernel κ n * (n : ℝ) ^ (-s) : ℝ) : ℂ), by simp⟩
  have hmult : (kernel κ).IsMultiplicative := isMultiplicative_ofPrimePowerValues _
  have hF : F.IsMultiplicative := by
    refine ⟨?_, fun {m n} hmn => ?_⟩
    · simp [F, hmult.map_one]
    · simp only [F, coe_mk, hmult.map_mul_of_coprime hmn, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Complex.ofReal_mul]
      ring
  have hnorm (n : ℕ) : ‖F n‖ = |kernel κ n| * (n : ℝ) ^ (-s) := by
    simp [F, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))]
  have hd : Summable fun k : ℕ => ((k : ℝ) + 2) * r ^ k := by
    simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      ((summable_geometric_of_norm_lt_one hr).mul_left 2))
  have h := summable_of_prime_power_bound hF
    (Real.summable_nat_rpow.mpr (show -(t * K) < -1 by linarith [(div_lt_iff₀ hK').mp ht]))
    hd (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun k => mul_nonneg (by positivity) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)) (by
      intro p k hp
      have hkp := hmin p hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp₀ : (0 : ℝ) < p := by linarith
      have hrp : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
      rw [hnorm, Nat.cast_pow, ← Real.rpow_natCast_mul hp₀.le]
      by_cases he : kernel κ (p ^ (k + 1)) = 0
      · rw [he, abs_zero, zero_mul]
        positivity
      have hkval := kernel_pow hp (by omega : 0 < κ p) (k + 1)
      have hcases : k + 1 = κ p ∨ k + 1 = κ p + 1 := by
        by_contra! h
        exact he (by simp only [hkval, ite_eq_right h.1, ite_eq_right h.2,
          Nat.succ_ne_zero, ite_false, add_zero])
      have hbound : |kernel κ (p ^ (k + 1))| ≤ (k : ℝ) + 2 := by
        rcases hcases with h | h
        · rw [hkval, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega)]
          simp only [zero_add, add_zero, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (κ p : ℝ) + 1)]
          rw [← h, Nat.cast_add_one]
          linarith
        · have h' : κ p = k := by omega
          simp [hkval, h']
      have hle : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show K ≤ k + 1 by omega)
      have hsplit : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * -s) ≤
          (p : ℝ) ^ (-(t * K)) * r ^ k := by
        rw [Nat.cast_add_one, show r ^ k = (2 : ℝ) ^ ((t - s) * k) from
          (Real.rpow_mul_natCast (by norm_num) _ _).symm]
        calc
          _ ≤ (p : ℝ) ^ (-(t * K) + (t - s) * k) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
          _ ≤ _ := by
            rw [Real.rpow_add hp₀]
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp₀.le _)
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
      calc
        _ ≤ ((k : ℝ) + 2) * ((p : ℝ) ^ (-(t * K)) * r ^ k) :=
          mul_le_mul hbound hsplit (Real.rpow_nonneg hp₀.le _) (by positivity)
        _ = _ := by ring)
  simpa only [hnorm] using h

private noncomputable abbrev gammaTerm := 2 * Real.eulerMascheroniConstant - 1

private noncomputable def delta (x : ℝ) := divisorSum x - x * Real.log x - gammaTerm * x

private theorem divisorSum_vanish {y : ℝ} (hy : y < 1) : divisorSum y = 0 := by
  simp [divisorSum, Nat.floor_eq_zero.mpr hy]

private theorem delta_global {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : delta =O[atTop] fun x => x ^ s) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y → |delta y| ≤ C * y ^ s := by
  obtain ⟨A, hA⟩ := h.bound
  obtain ⟨M, hM⟩ := eventually_atTop.mp hA
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  let L := divisorSum B + B * Real.log B + |gammaTerm| * B
  refine ⟨max (max A L) ((1 - s)⁻¹ + |gammaTerm|), fun y hy => ?_⟩
  have hys := Real.rpow_nonneg hy.le s
  rcases le_or_gt B y with hlarge | hsmall
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_left A L).trans (le_max_left _ _)) hys)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hys] using hM y ((le_max_left ..).trans hlarge)
  rcases le_or_gt 1 y with hy₁ | hy₁
  · have hD : divisorSum y ≤ divisorSum B := by
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hsmall.le))
      intros
      positivity
    have hD₀ : 0 ≤ divisorSum y := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hL : |delta y| ≤ L := calc
      _ ≤ |divisorSum y - y * Real.log y| + |gammaTerm * y| := abs_sub _ _
      _ ≤ (|divisorSum y| + |y * Real.log y|) + |gammaTerm * y| := by
        gcongr; exact abs_sub _ _
      _ = divisorSum y + y * Real.log y + |gammaTerm| * y := by
        simp [abs_mul, Real.log_nonneg hy₁, abs_of_nonneg hD₀, abs_of_pos hy]
      _ ≤ L := by
        dsimp [L]
        gcongr
        exact Real.log_nonneg hy₁
    calc
      _ ≤ L * y ^ s := le_mul_of_one_le_right (hL.trans' (abs_nonneg _))
        (Real.one_le_rpow hy₁ hs.le) |> le_trans hL
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right A L).trans (le_max_left _ _)) hys
  · have hpow : y * y ^ (-(1 - s)) = y ^ s := by
      conv_lhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy]
      congr 1
      ring
    have hlog : y * |Real.log y| ≤ (1 - s)⁻¹ * y ^ s := by
      rw [abs_of_nonpos (Real.log_nonpos hy.le hy₁.le)]
      have hlow := Real.neg_rpow_div_le_log hy.le (sub_pos.mpr hs')
      rw [neg_div] at hlow
      calc
        _ ≤ y * (y ^ (-(1 - s)) / (1 - s)) := by gcongr; linarith
        _ = _ := by rw [mul_div_assoc', hpow]; ring
    have hyys : y ≤ y ^ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy₁.le hs'.le
    calc
      _ = |-(y * Real.log y) - gammaTerm * y| := by simp [delta, divisorSum_vanish hy₁]
      _ ≤ y * |Real.log y| + |gammaTerm| * y := by
        simpa [abs_mul, abs_of_pos hy] using abs_sub (-(y * Real.log y)) (gammaTerm * y)
      _ ≤ (1 - s)⁻¹ * y ^ s + |gammaTerm| * y ^ s :=
        add_le_add hlog (mul_le_mul_of_nonneg_left hyys (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hys

private theorem euler_coefficient {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) :
    (∏' p : Nat.Primes, (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1))) =
      ∑' n : ℕ, kernel κ n / n := by
  have hK' : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hs := summable_kernel hK hmin (s := 1) (by rwa [div_lt_one (by linarith)])
  let f : ℕ → ℝ := fun n => kernel κ n / n
  have hf : (kernel κ).IsMultiplicative := isMultiplicative_ofPrimePowerValues _
  have hsum : Summable (fun n => ‖f n‖) := by
    simpa [f, Real.norm_eq_abs, abs_div, Real.rpow_neg_one, div_eq_mul_inv] using hs
  have heuler := EulerProduct.eulerProduct_tprod (f := f) (by simp [f, hf.map_one])
    (fun {m n} hmn => by simp [f, hf.map_mul_of_coprime hmn, div_mul_div_comm])
    hsum (by simp [f])
  refine Eq.trans (tprod_congr fun p => ?_) heuler
  have hk := hmin p p.prop
  have ha := ((hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq (κ p)
    (-((κ p : ℝ) + 1) / (p : ℝ) ^ κ p))).add
    (hasSum_ite_eq (κ p + 1) ((κ p : ℝ) / (p : ℝ) ^ (κ p + 1)))
  have hb : HasSum (fun e : ℕ => f ((p : ℕ) ^ e))
      ((1 + -((κ p : ℝ) + 1) / (p : ℝ) ^ κ p) + (κ p : ℝ) / (p : ℝ) ^ (κ p + 1)) := by
    refine ha.congr_fun fun e => ?_
    simp only [f, kernel_pow p.prop (by omega : 0 < κ p), Nat.cast_pow]
    split_ifs <;> simp_all
  simpa only [neg_div, sub_eq_add_neg] using hb.tsum_eq.symm

private noncomputable def leading (κ : ℕ → ℕ) := ∑' n : ℕ, kernel κ n / n

private noncomputable def secondary (κ : ℕ → ℕ) :=
  gammaTerm * leading κ - ∑' n : ℕ, kernel κ n / n * Real.log n

private noncomputable def remainder (κ : ℕ → ℕ) (x : ℝ) :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, (bFreeIndicator κ n : ℝ) * n.divisors.card) -
    leading κ * x * Real.log x - secondary κ * x

-- The global bound for Δ also controls x/n < 1, so the convolution can be summed to infinity.
private theorem transfer {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) {s : ℝ} (hs : 1 / (K : ℝ) < s) (hs' : s < 1)
    (hdelta : delta =O[atTop] fun x => x ^ s) : remainder κ =O[atTop] fun x => x ^ s := by
  let g := kernel κ
  have hK' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hs₀ : 0 < s := lt_trans (by positivity) hs
  have H := summable_kernel hK hmin hs
  have H₁ : Summable fun n : ℕ => g n / n := by
    apply Summable.of_norm
    simpa [g, Real.norm_eq_abs, abs_div, Real.rpow_neg_one, div_eq_mul_inv] using
      summable_kernel hK hmin (hs.trans hs')
  have Hlog : Summable fun n : ℕ => g n / n * Real.log n := by
    apply (H.mul_right (1 - s)⁻¹).of_norm_bounded
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ : (0 : ℝ) < n := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn₀, abs_of_nonneg (Real.log_nonneg hn₁)]
    calc
      _ ≤ |g n| / n * ((n : ℝ) ^ (1 - s) / (1 - s)) := by
        gcongr; exact Real.log_natCast_le_rpow_div n (by linarith)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hn₀, Real.rpow_one]
        dsimp [g]
        field_simp
  obtain ⟨C, hC⟩ := delta_global hs₀ hs' hdelta
  let M := ∑' n : ℕ, |g n| * (n : ℝ) ^ (-s)
  refine IsBigO.of_bound (M * C) ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
  have hx₀ : 0 < x := by linarith
  have hfin : HasSum (fun n : ℕ => g n * divisorSum (x / n))
      (∑ n ∈ Icc 1 ⌊x⌋₊, (bFreeIndicator κ n : ℝ) * n.divisors.card) := by
    rw [weighted_sum (fun p hp => lt_of_lt_of_le (by omega : 0 < K) (hmin p hp))]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp [g]
    have hn' : ¬ n ≤ ⌊x⌋₊ := fun h => hn (mem_Icc.mpr ⟨by omega, h⟩)
    have hxn : x < n := (Nat.floor_lt hx₀.le).mp (lt_of_not_ge hn')
    rw [divisorSum_vanish ((div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀))).mpr hxn),
      mul_zero]
  have he : HasSum (fun n : ℕ => g n * delta (x / n)) (remainder κ x) := by
    have h := ((hfin.sub (H₁.hasSum.mul_right (x * Real.log x))).sub
      (H₁.hasSum.mul_right (gammaTerm * x))).add (Hlog.hasSum.mul_right x)
    convert h using 1
    · funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g]
      change g n * (divisorSum (x / n) - x / n * Real.log (x / n) - gammaTerm * (x / n)) = _
      rw [Real.log_div hx₀.ne' (Nat.cast_ne_zero.mpr hn)]
      ring
    · dsimp [remainder, secondary, leading, g]
      ring
  have hb : ∀ n : ℕ, ‖g n * delta (x / n)‖ ≤
      (|g n| * (n : ℝ) ^ (-s)) * (C * x ^ s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |g n| * (C * (x / n) ^ s) :=
        mul_le_mul_of_nonneg_left (hC _ (div_pos hx₀ hn₀)) (abs_nonneg _)
      _ = _ := by rw [Real.div_rpow hx₀.le hn₀.le, Real.rpow_neg hn₀.le]; ring
  have hall := he.norm_le_of_bounded (H.hasSum.mul_right (C * x ^ s)) hb
  simpa only [mul_assoc, M, g, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx₀.le s)] using hall

private theorem rpow_mono_bound {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] fun x => x ^ b := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 ≤ x := by linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx₀ _), one_mul] using
    Real.rpow_le_rpow_of_exponent_le hx h

private theorem delta_sqrt : delta =O[atTop] fun x => x ^ (1 / 2 : ℝ) := by
  obtain ⟨C, h⟩ := divisor_summatory_asymptotic
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  simpa only [delta, divisorSum, gammaTerm, sub_sub] using h x hx

private theorem transfer_eps {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) {η : ℝ} (hη : 1 / (K : ℝ) ≤ η)
    (hdelta : delta =O[atTop] fun x => x ^ η) {ε : ℝ} (hε : 0 < ε) :
    remainder κ =O[atTop] fun x => x ^ (η + ε) := by
  by_cases h : η + ε < 1
  · exact transfer hK hmin (by linarith) h (hdelta.trans (rpow_mono_bound (by linarith)))
  · have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hcut : 1 / (K : ℝ) < 3 / 4 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < K)]
      linarith
    exact (transfer hK hmin hcut (by norm_num)
      (delta_sqrt.trans (rpow_mono_bound (by norm_num)))).trans (rpow_mono_bound (by linarith))
private noncomputable def saw (x : ℝ) := Int.fract x - 1 / 2

private lemma saw_bound (x : ℝ) : |saw x| ≤ 1 := by
  rw [saw, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

-- Coprimality permutes the q residues. Hermite's identity sums their shifted fractional parts.
private lemma grid_bound (c : ℝ) {a q : ℕ} (hq : 0 < q) (ha : q.Coprime a) :
    |∑ i ∈ range q, saw (c + (a : ℝ) * i / q)| ≤ 1 := by
  let j := fun i : ℕ => a * i % q
  have hinj : Set.InjOn j (range q : Finset ℕ) := by
    intro i hi k hk h
    have hm : i ≡ k [MOD q] := Nat.ModEq.cancel_left_of_coprime ha h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hk)] using hm
  have him : (range q).image j = range q := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hq))
    rw [card_image_of_injOn hinj]
  have hj (i : ℕ) : saw (c + (a : ℝ) * i / q) = saw (c + (j i : ℝ) / q) := by
    have he : (a : ℝ) * i / q = (j i : ℝ) / q + ((a * i / q : ℕ) : ℝ) := by
      apply (div_eq_iff (by positivity : (q : ℝ) ≠ 0)).mpr
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      dsimp [j]
      simpa only [Nat.cast_add, Nat.cast_mul, mul_comm (q : ℝ)] using
        congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div (a * i) q).symm
    rw [he, ← add_assoc, saw, Int.fract_add_natCast]
    rfl
  simp_rw [hj]
  rw [← sum_image (f := fun k : ℕ => saw (c + (k : ℝ) / q)) hinj, him]
  have htri : (∑ i ∈ range q, (i : ℝ)) * 2 = (q : ℝ) * (q - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two q)
    simpa [Nat.cast_sub hq] using h
  have hfloor := congrArg (fun z : ℤ => (z : ℝ)) (Int.sum_floor_add_div c q)
  push_cast at hfloor
  have he : (∑ i ∈ range q, saw (c + (i : ℝ) / q)) = saw (q * c) := by
    simp only [saw, Int.fract, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const,
      card_range, nsmul_eq_mul, hfloor]
    field_simp
    nlinarith
  rw [he]
  exact saw_bound _

private lemma saw_le_shift {x y : ℝ} (h : y ≤ x) : saw x ≤ saw y + (x - y) := by
  have hf : (⌊y⌋ : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_mono h
  simp only [saw, Int.fract]
  linarith

-- Comparing with grids shifted in both directions handles jumps of the floor function.
private lemma block_bound (f : ℕ → ℝ) (c : ℝ) {a q : ℕ} (hq : 0 < q)
    (ha : q.Coprime a) (hf : ∀ i ∈ range q, |f i - (c + (a : ℝ) * i / q)| ≤ 2 / q) :
    |∑ i ∈ range q, saw (f i)| ≤ 5 := by
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hconst : (∑ _i ∈ range q, (4 : ℝ) / q) = 4 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hside (s : ℝ) (hs : s = -1 ∨ s = 1) :
      s * ∑ i ∈ range q, saw (f i) ≤ s * ∑ i ∈ range q,
        saw ((c - s * (2 / q)) + (a : ℝ) * i / q) + 4 := by
    rw [mul_sum, mul_sum, ← hconst, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hf i hi)
    have h4 : 4 / (q : ℝ) = 2 / q + 2 / q := by ring
    rcases hs with rfl | rfl <;> norm_num
    · linarith [saw_le_shift (x := c + 2 / q + (a : ℝ) * i / q) (y := f i) (by linarith)]
    · linarith [saw_le_shift (x := f i) (y := c - 2 / q + (a : ℝ) * i / q) (by linarith)]
  have h₁ := hside (-1) (Or.inl rfl)
  have h₂ := hside 1 (Or.inr rfl)
  have g₁ := abs_le.mp (grid_bound (c - -1 * (2 / q)) hq ha)
  have g₂ := abs_le.mp (grid_bound (c - 1 * (2 / q)) hq ha)
  rw [abs_le]
  constructor <;> linarith

private lemma approxSlope {v : ℝ} (hv : 1 ≤ v) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q ∈ Icc 1 Q, ∃ a : ℕ, q.Coprime a ∧ |v * q - a| ≤ 1 / Q := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le v hQ
  have hp : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hP : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hd : (r.num : ℝ) / r.den = (r : ℝ) := by exact_mod_cast r.num_div_den
  have hm : |v * r.den - r.num| ≤ 1 / Q := by
    have hh : v * r.den - r.num = (v - r) * r.den := by rw [← hd]; field_simp
    rw [hh, abs_mul, abs_of_pos hp]
    calc
      _ ≤ (1 / (((Q : ℝ) + 1) * r.den)) * r.den := by gcongr
      _ ≤ 1 / Q := by field_simp; linarith
  have hrn : 0 ≤ r.num := by
    have h₁ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have h₂ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have := (abs_le.mp hm).2
    have := one_div_le_one_div_of_le zero_lt_one h₂
    have : 0 ≤ (r.num : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨r.den, mem_Icc.mpr ⟨r.pos, hden⟩, r.num.natAbs, r.reduced.symm, ?_⟩
  have he : (r.num.natAbs : ℝ) = r.num := by rw [Nat.cast_natAbs, abs_of_nonneg hrn]
  rwa [he]

-- Reciprocal and slope variation on a block ending at m, with n = m - i.
private lemma reciprocal_block {x D Q m n i q a : ℝ}
    (hD : 0 < D) (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hn : D ≤ n)
    (hi : 0 ≤ i) (hiq : i ≤ q) (hm : m = n + i) (hx : 0 ≤ x)
    (hcurv : x * Q ^ 3 ≤ D ^ 3) (hap : |x / m ^ 2 * q - a| ≤ 1 / Q) :
    |x / n - (x / m + a * i / q)| ≤ 2 / q ∧ |x / n ^ 2 * q - a| ≤ 3 / Q := by
  have hm' : 0 < m := by linarith
  have hn' : 0 < n := by linarith
  have hq' : 0 < q := by linarith
  have hQ' : 0 < Q := by linarith
  have hmn : n ≤ m := by linarith
  have h₁ : x * i ^ 2 * Q ≤ n * m ^ 2 := calc
    _ ≤ x * Q ^ 2 * Q := by gcongr; linarith
    _ = x * Q ^ 3 := by ring
    _ ≤ D ^ 3 := hcurv
    _ ≤ n * m ^ 2 := by rw [pow_succ, mul_comm (D ^ 2)]; gcongr; linarith
  have h₂ : x * i * q * Q ≤ n ^ 2 * m := calc
    _ ≤ x * Q * Q * Q := by gcongr; linarith
    _ = x * Q ^ 3 := by ring
    _ ≤ D ^ 3 := hcurv
    _ ≤ n ^ 2 * m := by rw [pow_succ]; gcongr; linarith
  have hrem : x / n - (x / m + a * i / q) =
      (x / m ^ 2 * q - a) * (i / q) + x * i ^ 2 / (n * m ^ 2) := by
    field_simp
    rw [hm]
    ring
  have hslope : x / n ^ 2 * q - a =
      (x / m ^ 2 * q - a) + x * i * q / (n ^ 2 * m) * (1 + n / m) := by
    field_simp
    rw [hm]
    ring
  have he : x * i ^ 2 / (n * m ^ 2) ≤ 1 / Q := by
    rwa [div_le_div_iff₀ (by positivity) hQ', one_mul]
  have he' : x * i * q / (n ^ 2 * m) ≤ 1 / Q := by
    rwa [div_le_div_iff₀ (by positivity) hQ', one_mul]
  constructor
  · rw [hrem]
    calc
      _ ≤ |x / m ^ 2 * q - a| * (i / q) + x * i ^ 2 / (n * m ^ 2) := by
        apply (abs_add_le ..).trans_eq
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ i / q),
          abs_of_nonneg (by positivity : 0 ≤ x * i ^ 2 / (n * m ^ 2))]
      _ ≤ 1 / q * 1 + 1 / q := by
        have hl := one_div_le_one_div_of_le hq' hqQ
        exact add_le_add (mul_le_mul (hap.trans hl) ((div_le_one hq').mpr hiq)
          (by positivity) (by positivity)) (he.trans hl)
      _ = _ := by ring
  · rw [hslope]
    calc
      _ ≤ |x / m ^ 2 * q - a| + x * i * q / (n ^ 2 * m) * (1 + n / m) := by
        apply (abs_add_le ..).trans_eq
        rw [abs_of_nonneg (by positivity : 0 ≤ x * i * q / (n ^ 2 * m) * (1 + n / m))]
      _ ≤ 1 / Q + (1 / Q) * 2 := by
        gcongr
        linarith [(div_le_one hm').mpr hmn]
      _ = _ := by ring

private noncomputable def eligible (x : ℝ) (Q q a n : ℕ) : Prop :=
  |x / (n : ℝ) ^ 2 * q - a| ≤ 3 / Q

private noncomputable def numerators (U : ℝ) (q : ℕ) := range (⌊q * U + 3⌋₊ + 1)

-- A block of length q contributes at most 5. Charge 5/q to each of its denominators.
open scoped Classical in
private noncomputable def cost (x U : ℝ) (Q n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ numerators U q, if eligible x Q q a n then 5 / (q : ℝ) else 0

private lemma cost_nonneg (x U : ℝ) (Q n : ℕ) : 0 ≤ cost x U Q n := by
  classical
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

private lemma cost_ge {x U : ℝ} {Q q a n : ℕ} (hq : q ∈ Icc 1 Q)
    (ha : a ∈ numerators U q) (he : eligible x Q q a n) : 5 / (q : ℝ) ≤ cost x U Q n := by
  classical
  unfold cost
  refine le_trans ?_ (single_le_sum (fun q _ => sum_nonneg (fun a _ => ?_)) hq)
  · simpa only [ite_eq_left he] using single_le_sum
      (f := fun a => if eligible x Q q a n then (5 : ℝ) / q else 0)
      (fun _ _ => by split <;> positivity) ha
  · split <;> positivity

private lemma reciprocal_separation {x D u v : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hu : D ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * D) :
    x * (v - u) / (8 * D ^ 3) ≤ x / u ^ 2 - x / v ^ 2 := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hden : u ^ 2 * v ^ 2 ≤ (u + v) * (8 * D ^ 3) := calc
    _ ≤ (2 * D) ^ 2 * (2 * D) ^ 2 := by gcongr; linarith
    _ = (D + D) * (8 * D ^ 3) := by ring
    _ ≤ _ := by gcongr; linarith
  calc
    _ = x * (v - u) * (1 / (8 * D ^ 3)) := by ring
    _ ≤ x * (v - u) * ((u + v) / (u ^ 2 * v ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx.le (sub_nonneg.mpr huv))
      rwa [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    _ = _ := by field_simp; ring

-- For fixed numerator and denominator, slope separation bounds the length of the eligible set.
private lemma eligible_card {x : ℝ} {D Q q a : ℕ} (hx : 0 < x) (hD : 0 < D)
    (hQ : 0 < Q) (hq : 0 < q) (hr : (D : ℝ) ^ 3 ≤ 8 * x * (Q : ℝ) ^ 3)
    (S : Finset ℕ) (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ eligible x Q q a n) :
    (S.card : ℝ) ≤ 384 * (Q : ℝ) ^ 2 / q + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty, Nat.cast_zero]
    positivity
  let u := S.min' h
  let v := S.max' h
  have huv : u ≤ v := S.min'_le _ (S.max'_mem h)
  have hu := hS u (S.min'_mem h)
  have hv := hS v (S.max'_mem h)
  have hd := reciprocal_separation hx (Nat.cast_pos.mpr hD)
    (Nat.cast_le.mpr hu.1) (Nat.cast_le.mpr huv)
    (by exact_mod_cast hv.2.1 : (v : ℝ) ≤ 2 * D)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hw : x * (v - (u : ℝ)) / (8 * (D : ℝ) ^ 3) * q ≤ 6 / Q := by
    apply (mul_le_mul_of_nonneg_right hd hq'.le).trans
    have h₁ := (abs_le.mp hu.2.2).2
    have h₂ := (abs_le.mp hv.2.2).1
    rw [sub_mul]
    linarith only [h₁, h₂, show 6 / (Q : ℝ) = 3 / Q + 3 / Q by ring]
  have hh : ((v : ℝ) - u) * q ≤ 384 * (Q : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hQ'] at hw
    apply le_of_mul_le_mul_left (a := x * (Q : ℝ)) _ (by positivity)
    nlinarith only [hw, hr]
  have hcard := card_le_card (show S ⊆ Icc u v from fun n hn =>
    mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩)
  rw [Nat.card_Icc] at hcard
  have hcard' : (S.card : ℝ) ≤ (v : ℝ) + 1 - u := by
    simpa only [Nat.cast_sub (by omega : u ≤ v + 1), Nat.cast_add_one] using
      (Nat.cast_le (α := ℝ)).mpr hcard
  linarith [(le_div_iff₀ hq').mpr hh]

private lemma total_cost {x U T : ℝ} {D Q B : ℕ} (hx : 0 < x) (hD : 0 < D) (hQ : 0 < Q)
    (hU : 1 ≤ U) (hT : U * (Q : ℝ) ^ 2 ≤ T) (hr : (D : ℝ) ^ 3 ≤ 8 * x * (Q : ℝ) ^ 3)
    (hB : B ≤ 2 * D + 1) :
    ∑ n ∈ Ico D B, cost x U Q n ≤ 10000 * T * (harmonic Q : ℝ) := by
  classical
  unfold cost
  rw [sum_comm]
  have hqsum (q : ℕ) (hqmem : q ∈ Icc 1 Q) :
      (∑ n ∈ Ico D B, ∑ a ∈ numerators U q,
        if eligible x Q q a n then 5 / (q : ℝ) else 0) ≤ 10000 * T / q := by
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hqmem
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast hpos
    have hq' : (0 : ℝ) < q := by linarith
    have hle' : (q : ℝ) ≤ Q := by exact_mod_cast hle
    have hh : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (Q : ℝ) - 1) (Nat.cast_nonneg Q)]
    have hnum : ((numerators U q).card : ℝ) ≤ 5 * q * U := by
      simp only [numerators, card_range, Nat.cast_add_one]
      have := Nat.floor_le (by positivity : 0 ≤ (q : ℝ) * U + 3)
      nlinarith [one_le_mul_of_one_le_of_one_le hq hU]
    rw [sum_comm]
    calc
      _ ≤ ∑ _a ∈ numerators U q, (385 * (Q : ℝ) ^ 2 / q) * (5 / q) := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (eligible_card (a := a) hx hD hQ hpos hr _ (fun n hn => ?_)).trans
        · rw [div_add_one hq'.ne', div_le_div_iff_of_pos_right hq']
          linarith
        · obtain ⟨hn, ha⟩ := mem_filter.mp hn
          obtain ⟨hl, hu⟩ := mem_Ico.mp hn
          exact ⟨hl, by omega, ha⟩
      _ ≤ (5 * q * U) * ((385 * (Q : ℝ) ^ 2 / q) * (5 / q)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ = 9625 * (U * (Q : ℝ) ^ 2) / q := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  apply (sum_le_sum hqsum).trans_eq
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  exact sum_congr rfl fun q _ => by simp [div_eq_mul_inv]

-- Peel a complete block from the right, leaving at most Q terms in the last incomplete block.
private lemma interval_discrepancy {x U : ℝ} {D Q B : ℕ} (hD : 0 < D) (hQ : 0 < Q)
    (hx : 0 < x) (hU : U = x / (D : ℝ) ^ 2)
    (hc : x * (Q : ℝ) ^ 3 ≤ (D : ℝ) ^ 3)
    (hB : ∀ m < B, (m : ℝ) ^ 2 ≤ x) :
    |∑ n ∈ Ico D B, saw (x / n)| ≤ Q + ∑ n ∈ Ico D B, cost x U Q n := by
  classical
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hlen : B - D ≤ Q
    · calc
        _ ≤ ∑ n ∈ Ico D B, |saw (x / n)| := abs_sum_le_sum_abs ..
        _ ≤ ∑ _n ∈ Ico D B, (1 : ℝ) := sum_le_sum fun n _ => saw_bound _
        _ ≤ (Q : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hlen
        _ ≤ _ := le_add_of_nonneg_right (sum_nonneg fun n _ => cost_nonneg ..)
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
    have hm : D ≤ m := by omega
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm₁ : 1 ≤ x / (m : ℝ) ^ 2 := (one_le_div (by positivity)).mpr (hB m (by omega))
    obtain ⟨q, hq, a, ha, hap⟩ := approxSlope hm₁ hQ
    obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₁
    have hQ' : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
    have haU : a ∈ numerators U q := by
      have hab := (abs_le.mp hap).1
      have hU' : x / (m : ℝ) ^ 2 ≤ U := by rw [hU]; gcongr
      have hab' : (a : ℝ) ≤ (q : ℝ) * U + 3 := by
        have hh := mul_le_mul_of_nonneg_right hU' hq'.le
        have hsmall := one_div_le_one_div_of_le zero_lt_one hQ'
        linarith
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hab'))
    have hloc (i : ℕ) (hi : i ∈ range q) :
        |x / ((m - i : ℕ) : ℝ) - (x / m + (a : ℝ) * i / q)| ≤ 2 / q ∧
          eligible x Q q a (m - i) := by
      have hiq := mem_range.mp hi
      apply reciprocal_block hD' hQ' (by exact_mod_cast hq₁) (by exact_mod_cast hqQ)
        (by exact_mod_cast (show D ≤ m - i by omega)) (i := (i : ℝ)) (by positivity)
        (by exact_mod_cast hiq.le) _ hx.le hc hap
      rw [Nat.cast_sub (by omega : i ≤ m)]
      ring
    let L := m + 1 - q
    have hpart : |∑ n ∈ Ico L (m + 1), saw (x / n)| ≤ 5 := by
      have he := sum_Ico_reflect (fun n : ℕ => saw (x / n)) 0 (n := m) (m := q) (by omega)
      simp only [Nat.Ico_zero_eq_range, Nat.sub_zero] at he
      rw [← he]
      exact
        block_bound (fun i => x / ((m - i : ℕ) : ℝ)) (x / m) hq₁ ha (fun i hi => (hloc i hi).1)
    have hcharge : 5 ≤ ∑ n ∈ Ico L (m + 1), cost x U Q n := by
      calc
        (5 : ℝ) = ∑ _n ∈ Ico L (m + 1), 5 / (q : ℝ) := by
          simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [show m + 1 - L = q by dsimp [L]; omega]
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro n hn
          obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
          have hi : m - n ∈ range q := mem_range.mpr (by dsimp [L] at hn₁; omega)
          have hh := (hloc (m - n) hi).2
          rw [show m - (m - n) = n by omega] at hh
          exact cost_ge hq haU hh
    have hDL : D ≤ L := by dsimp [L]; omega
    have hLm : L < m + 1 := by dsimp [L]; omega
    have hrec := ih L hLm (fun n hn => hB n (hn.trans hLm))
    rw [← sum_Ico_consecutive _ hDL hLm.le, ← sum_Ico_consecutive (cost x U Q) hDL hLm.le]
    exact (abs_add_le ..).trans (by linarith)

-- At denominator scale D, take Q = ⌊D/T⌋ with T³ = x to balance curvature and block length.
private lemma shell_bound {T x : ℝ} {D B : ℕ} (hT : 1 ≤ T) (hx : x = T ^ 3)
    (hD : 0 < D) (hDs : (D : ℝ) ^ 2 ≤ x) (hB : B ≤ 2 * D + 1)
    (hs : ∀ m < B, (m : ℝ) ^ 2 ≤ x) :
    |∑ n ∈ Ico D B, saw (x / n)| ≤ 10002 * T * (1 + Real.log x) := by
  have hT' : 0 < T := by linarith
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hx₁ : 1 ≤ x := hx ▸ one_le_pow₀ hT
  have hlog := Real.log_nonneg hx₁
  by_cases hsmall : (D : ℝ) < T
  · calc
      _ ≤ ∑ n ∈ Ico D B, |saw (x / n)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _n ∈ Ico D B, (1 : ℝ) := sum_le_sum fun n _ => saw_bound _
      _ ≤ (D : ℝ) + 1 := by
        have hlen : B - D ≤ D + 1 := by omega
        simpa using (Nat.cast_le (α := ℝ)).mpr hlen
      _ ≤ _ := by nlinarith [mul_nonneg hT'.le hlog]
  let Q := ⌊(D : ℝ) / T⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr ((one_le_div hT').mpr (le_of_not_gt hsmall))
  have hq : (Q : ℝ) * T ≤ D := (le_div_iff₀ hT').mp (Nat.floor_le (by positivity))
  have hq' : (D : ℝ) ≤ 2 * (Q : ℝ) * T := by
    have hh := (div_lt_iff₀ hT').mp (Nat.lt_floor_add_one ((D : ℝ) / T))
    change (D : ℝ) < ((Q : ℝ) + 1) * T at hh
    have hq₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith [mul_le_mul_of_nonneg_right hq₁ hT'.le]
  have hc : x * (Q : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := by
    rw [hx, ← mul_pow, mul_comm T]
    exact pow_le_pow_left₀ (by positivity) hq _
  have hr : (D : ℝ) ^ 3 ≤ 8 * x * (Q : ℝ) ^ 3 := by
    calc
      _ ≤ (2 * Q * T) ^ 3 := pow_le_pow_left₀ hD'.le hq' 3
      _ = _ := by rw [hx]; ring
  let U := x / (D : ℝ) ^ 2
  have hU : 1 ≤ U := (one_le_div (by positivity)).mpr hDs
  have hUQ : U * (Q : ℝ) ^ 2 ≤ T := by
    dsimp [U]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hx]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) hT'.le
    nlinarith only [hh]
  have hQT : (Q : ℝ) ≤ T := by
    have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith [mul_le_mul_of_nonneg_right hU (sq_nonneg (Q : ℝ)),
      mul_nonneg (sub_nonneg.mpr hQ₁) (Nat.cast_nonneg Q)]
  have hQx : (Q : ℝ) ≤ x := by
    rw [hx]
    exact hQT.trans (by simpa using pow_le_pow_right₀ hT (by decide : 1 ≤ 3))
  have hH : (harmonic Q : ℝ) ≤ 1 + Real.log x :=
    (harmonic_le_one_add_log Q).trans (by gcongr)
  apply (interval_discrepancy hD hQ (by linarith) rfl hc hs).trans
  have hcost := total_cost (x := x) (U := U) (B := B) (by linarith) hD hQ hU hUQ hr hB
  nlinarith only [hcost, hQT, mul_le_mul_of_nonneg_left hH hT'.le,
    mul_nonneg hT'.le hlog, hT']

private lemma dyadic_discrepancy {T x : ℝ} (hT : 1 ≤ T) (hx : x = T ^ 3)
    {s : ℕ} (hsx : (s : ℝ) ^ 2 ≤ x) :
    |∑ n ∈ Icc 1 s, saw (x / n)| ≤
      ((Nat.log 2 s : ℝ) + 1) * (10002 * T * (1 + Real.log x)) := by
  let C := 10002 * T * (1 + Real.log x)
  have hC : 0 ≤ C := by
    have hx₁ : 1 ≤ x := hx ▸ one_le_pow₀ hT
    have := Real.log_nonneg hx₁
    dsimp [C]
    positivity
  have bound (j : ℕ) : ∀ b : ℕ, b ≤ 2 ^ j → b ≤ s + 1 →
      |∑ n ∈ Ico 1 b, saw (x / n)| ≤ j * C := by
    induction j with
    | zero =>
      intro b hb _
      simp only [pow_zero] at hb
      simp [Ico_eq_empty_of_le hb]
    | succ j ih =>
      intro b hb hbs
      let d := 2 ^ j
      have hd : 0 < d := pow_pos (by decide) j
      rw [Nat.cast_add_one, add_mul, one_mul]
      by_cases hbd : b ≤ d
      · exact (ih b hbd hbs).trans (le_add_of_nonneg_right hC)
      have hlow : 1 ≤ d := hd
      have hle : d ≤ b := by omega
      have hds : (d : ℝ) ^ 2 ≤ x :=
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : d ≤ s)) 2).trans hsx
      have hbox : b ≤ 2 * d + 1 := by
        rw [pow_succ, mul_comm] at hb
        omega
      have hend (m : ℕ) (hm : m < b) : (m : ℝ) ^ 2 ≤ x :=
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m ≤ s)) 2).trans hsx
      rw [← sum_Ico_consecutive _ hlow hle]
      exact (abs_add_le ..).trans (add_le_add (ih d le_rfl (by omega))
        (shell_bound hT hx hd hds hbox hend))
  rw [← Ico_add_one_right_eq_Icc]
  simpa using bound (Nat.log 2 s + 1) (s + 1) (Nat.lt_pow_succ_log_self (by decide) s) le_rfl

-- Count the part of the hyperbola above the square cutoff by interchanging the two coordinates.
private lemma hyperbola_floor (N s : ℕ) (hlo : s * s ≤ N) (hhi : N < (s + 1) * (s + 1))
    (hsN : s ≤ N) :
    (∑ m ∈ Icc 1 N, m.divisors.card) + s * s = 2 * ∑ n ∈ Icc 1 s, N / n := by
  have count (l t k : ℕ) (hk : 0 < k) (ht : N / k ≤ t) :
      (∑ i ∈ Ioc l t, if i * k ≤ N then 1 else 0) = N / k - l := by
    rw [← card_filter]
    have he : (Ioc l t).filter (fun i => i * k ≤ N) = Ioc l (N / k) := by
      ext i
      simp only [mem_filter, mem_Ioc, ← Nat.le_div_iff_mul_le hk]
      omega
    rw [he, Nat.card_Ioc]
  have htail : ∑ k ∈ Ioc s N, N / k = ∑ i ∈ Ioc 0 s, (N / i - s) := by
    calc
      _ = ∑ k ∈ Ioc s N, ∑ i ∈ Ioc 0 s, if i * k ≤ N then 1 else 0 := by
        refine sum_congr rfl fun k hk => ?_
        have hk' := (mem_Ioc.mp hk).1
        have hcap : N / k ≤ s := by
          apply Nat.le_of_lt_succ
          apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
          exact hhi.trans_le (Nat.mul_le_mul_left _ hk')
        simpa using (count 0 s k (by omega) hcap).symm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        simpa only [mul_comm i] using count s N i (mem_Ioc.mp hi).1 (Nat.div_le_self ..)
  have eqI (k : ℕ) : Icc 1 k = Ioc 0 k := Icc_add_one_left_eq_Ioc 0 k
  rw [eqI, eqI]
  simp_rw [← sigma_zero_apply]
  rw [sum_Ioc_sigma0_eq_sum_div, ← sum_Ioc_consecutive _ (Nat.zero_le s) hsN, htail]
  have hcorr : (∑ i ∈ Ioc 0 s, (N / i - s)) + s * s = ∑ i ∈ Ioc 0 s, N / i := by
    have hsq : s * s = ∑ _i ∈ Ioc 0 s, s := by simp
    rw [hsq, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
    apply Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hi₁).mpr _)
    exact (Nat.mul_le_mul_left s hi₂).trans hlo
  omega

private lemma divisor_saw_identity {x : ℝ} (hx : 1 ≤ x) (s : ℕ)
    (hlo : (s : ℝ) ^ 2 ≤ x) (hhi : x < ((s : ℝ) + 1) ^ 2) (hs : 0 < s) :
    divisorSum x = 2 * x * (harmonic s : ℝ) - s - (s : ℝ) ^ 2 -
      2 * ∑ n ∈ Icc 1 s, saw (x / n) := by
  let N := ⌊x⌋₊
  have hn : s * s ≤ N := Nat.le_floor (by simpa only [Nat.cast_mul, sq] using hlo)
  have hn' : N < (s + 1) * (s + 1) := (Nat.floor_lt (by linarith)).mpr (by
    simpa only [Nat.cast_mul, Nat.cast_add_one, sq] using hhi)
  have hcount := congrArg (fun n : ℕ => (n : ℝ)) (hyperbola_floor N s hn hn' (by nlinarith))
  push_cast at hcount
  have H (n : ℕ) : ((N / n : ℕ) : ℝ) = x * (n : ℝ)⁻¹ - 1 / 2 - saw (x / n) := by
    dsimp [N]
    rw [← Nat.floor_div_natCast,
      natCast_floor_eq_intCast_floor (div_nonneg (by linarith) (Nat.cast_nonneg n))]
    simp only [saw, Int.fract, div_eq_mul_inv]
    ring
  change (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) = _
  simp_rw [H] at hcount
  simp only [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul] at hcount
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  linarith only [hcount]

private lemma smooth_error {x S : ℝ} (hS : 1 ≤ S) (h₀ : S ^ 2 ≤ x)
    (h₁ : x ≤ (S + 1) ^ 2) :
    |x - S ^ 2 - x * Real.log (x / S ^ 2)| ≤ 9 ∧ |x / S - S| ≤ 3 := by
  have hS' : 0 < S := by linarith
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h₀
  have hr : 0 < x / S ^ 2 := by positivity
  have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hx.le
  have hup := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hx.le
  have he : x * (1 - (x / S ^ 2)⁻¹) = x - S ^ 2 := by field_simp
  rw [he] at hlow
  have hd : x - S ^ 2 ≤ 3 * S := by nlinarith
  have hh : (x - S ^ 2) ^ 2 ≤ (3 * S) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h₀) hd _
  have hh' : x * (x / S ^ 2 - 1) ≤ x - S ^ 2 + 9 := by
    field_simp
    nlinarith only [hh]
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor
    · have : S ≤ x / S := (le_div_iff₀ hS').mpr (by nlinarith)
      linarith
    · have : x / S ≤ 3 + S := (div_le_iff₀ hS').mpr (by nlinarith)
      linarith

private lemma delta_saw_bound {x : ℝ} (hx : 1 ≤ x) {s : ℕ} (hs : 0 < s)
    (hl : (s : ℝ) ^ 2 ≤ x) (hu : x < ((s : ℝ) + 1) ^ 2) :
    |delta x| ≤ 20 + 2 * |∑ n ∈ Icc 1 s, saw (x / n)| := by
  have hS : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hS' : 0 < (s : ℝ) := by linarith
  have hx' : 0 < x := by linarith
  have hlog : Real.log (x / (s : ℝ) ^ 2) = Real.log x - 2 * Real.log s := by
    rw [Real.log_div hx'.ne' (by positivity), Real.log_pow]
    norm_num
  let H := (harmonic s : ℝ) - Real.log s - Real.eulerMascheroniConstant - 1 / (2 * s)
  have hH : 2 * x * |H| ≤ 8 := by
    apply (mul_le_mul_of_nonneg_left
      (Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hs) (by positivity)).trans
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((s : ℝ) - 1), mul_nonneg (sub_nonneg.mpr hS) (Nat.cast_nonneg s)]
  have hi : delta x = 2 * x * H + (x / s - s) +
      (x - (s : ℝ) ^ 2 - x * Real.log (x / (s : ℝ) ^ 2)) -
      2 * ∑ n ∈ Icc 1 s, saw (x / n) := by
    rw [delta, divisor_saw_identity hx s hl hu hs, hlog]
    dsimp [H, gammaTerm]
    field_simp
    ring
  obtain ⟨h₁, h₂⟩ := smooth_error hS hl hu.le
  rw [hi]
  calc
    _ ≤ (|2 * x * H| + |x / s - s| + |x - (s : ℝ) ^ 2 - x * Real.log (x / (s : ℝ) ^ 2)|) +
        |2 * ∑ n ∈ Icc 1 s, saw (x / n)| := by
      exact (abs_sub ..).trans (add_le_add_left ((abs_add_le ..).trans
        (add_le_add_left (abs_add_le ..) _)) _)
    _ ≤ _ := by
      rw [abs_mul (2 * x), abs_of_pos (by positivity : 0 < 2 * x), abs_mul 2,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

private lemma delta_cube {ε : ℝ} (hε : 0 < ε) :
    delta =O[atTop] fun x => x ^ (1 / 3 + ε) := by
  let A := 1 + 1 / (ε / 2)
  have he : 0 < ε / 2 := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply IsBigO.of_bound (20 + 40008 * A ^ 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  let s := ⌊Real.sqrt x⌋₊
  let T := x ^ (1 / 3 : ℝ)
  let Y := x ^ (ε / 2)
  have hx' : 0 < x := by linarith
  have hroot : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).mpr hx
  have hs : 0 < s := Nat.floor_pos.mpr hroot
  have hfs : (s : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
  have hlt := Nat.lt_floor_add_one (Real.sqrt x)
  change Real.sqrt x < (s : ℝ) + 1 at hlt
  have hl : (s : ℝ) ^ 2 ≤ x :=
    (pow_le_pow_left₀ (by positivity) hfs 2).trans_eq (Real.sq_sqrt hx'.le)
  have hu : x < ((s : ℝ) + 1) ^ 2 := by
    rw [← Real.sq_sqrt hx'.le]
    exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsx : (s : ℝ) ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (Nat.cast_nonneg s)]
  have hT : 1 ≤ T := Real.one_le_rpow hx (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hx he.le
  have hxT : x = T ^ 3 := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hx'.le]
    norm_num
  have hyl : 1 + Real.log x ≤ A * Y := by
    have hh := Real.log_le_rpow_div hx'.le he
    dsimp [A, Y] at *
    rw [add_mul, one_mul, one_div_mul_eq_div]
    linarith
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    linarith
  have hj : (Nat.log 2 s : ℝ) + 1 ≤ 2 * (A * Y) := by
    have hh := Real.natLog_le_logb s 2
    rw [Real.logb] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hh' := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hh
    have := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 s) : (0 : ℝ) ≤ _)
    linarith [Real.log_le_log (Nat.cast_pos.mpr hs) hsx]
  have hmain := dyadic_discrepancy hT hxT hl
  have hb : |∑ n ∈ Icc 1 s, saw (x / n)| ≤ (2 * (A * Y)) * (10002 * T * (A * Y)) := by
    apply hmain.trans
    apply mul_le_mul hj _ (by have := Real.log_nonneg hx; positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hyl (by positivity)
  have hp : x ^ (1 / 3 + ε) = T * Y ^ 2 := by
    dsimp [T, Y]
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx'.le _), hp]
  apply (delta_saw_bound hx hs hl hu).trans
  have hTY : 1 ≤ T * Y ^ 2 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hY)
  nlinarith only [hb, hTY]

/-- **Asymptotic for the divisor function summed over $B_\kappa$-free integers.** Let $\kappa$ be
a function from the natural numbers to the natural numbers and let $K \ge 2$ be the minimum of
$\kappa(p)$ over the primes $p$: $\kappa(p) \ge K$ for every prime $p$, with equality for some
prime. Let $q_{B_\kappa}$ be the indicator of $B_\kappa$-free integers, $\tau(n)$ the number of
positive divisors of $n$, $\gamma$ the Euler–Mascheroni constant and
$\Delta(x) = \sum_{1 \le n \le x} \tau(n) - x \log x - (2\gamma - 1) x$ the Dirichlet divisor
error term, and put

$$C_\kappa = \prod_p \Bigl(1 - \frac{\kappa(p) + 1}{p^{\kappa(p)}} +
\frac{\kappa(p)}{p^{\kappa(p)+1}}\Bigr),$$

the product running over all primes $p$. Then there is a real constant $\beta_\kappa$ such that
$E(x) = \sum_{1 \le n \le x} q_{B_\kappa}(n) \tau(n) - C_\kappa x \log x - \beta_\kappa x$
satisfies the following as $x \to \infty$. If $K \le 3$, then $E(x) = O(x^{1/K + \varepsilon})$
for every $\varepsilon > 0$. If $K \ge 4$, then for every real $\eta \ge 1/4$ with
$\Delta(x) = O(x^\eta)$, $E(x) = O(x^{\eta + \varepsilon})$ for every $\varepsilon > 0$.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Corollary 2 (`integers-2024-A75-cor-2`). -/
public theorem bFree_divisor_sum_asymptotic {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) (hatt : ∃ p : ℕ, p.Prime ∧ κ p = K) :
    ∃ β : ℝ,
      let err : ℝ → ℝ := fun x =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (bFreeIndicator κ n : ℝ) * n.divisors.card) -
          (∏' p : Nat.Primes, (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1))) *
            x * Real.log x - β * x
      (K ≤ 3 → ∀ ε : ℝ, 0 < ε → err =O[atTop] fun x => x ^ ((1 : ℝ) / K + ε)) ∧
        (4 ≤ K → ∀ η : ℝ, 1 / 4 ≤ η →
          ((fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) - x * Real.log x -
              (2 * Real.eulerMascheroniConstant - 1) * x) =O[atTop] fun x => x ^ η) →
            ∀ ε : ℝ, 0 < ε → err =O[atTop] fun x => x ^ (η + ε)) := by
  -- The uniform lower bound suffices even without using the prime attaining it.
  have _ := hatt
  rw [euler_coefficient hK hmin]
  refine ⟨secondary κ, ?_, ?_⟩
  · intro hsmall ε hε
    rcases (show K = 2 ∨ K = 3 by omega) with rfl | rfl
    · exact transfer_eps hK hmin (η := 1 / 2) (by norm_num) delta_sqrt hε
    · have he : 0 < ε / 2 := by linarith
      have hh := transfer_eps hK hmin (η := 1 / 3 + ε / 2) (by norm_num; linarith)
        (delta_cube he) he
      change remainder κ =O[atTop] fun x => x ^ (1 / (3 : ℝ) + ε)
      rwa [show (1 / 3 : ℝ) + ε / 2 + ε / 2 = 1 / 3 + ε by ring] at hh
  · intro hlarge η hη hδ ε hε
    have h₄ : (4 : ℝ) ≤ K := by exact_mod_cast hlarge
    exact transfer_eps hK hmin ((one_div_le_one_div_of_le (by norm_num) h₄).trans hη) hδ hε

end

end MetaMathlibExt
