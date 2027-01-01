/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.HurwitzQuaternionGreedy
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedyNeNormPreimage
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import MathlibExt.NumberTheory.HurwitzNormCountAsymptotic

/-!
# Density of Hurwitz norms with prescribed exponents

`MetaMathlibExt.density_hurwitz_norm_valuations_in` computes the density by separating
the linear term of the odd divisor sum at each prime and summing the remaining series.
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))

section Helpers

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable section

private def allowed (A : Set ℕ) (n : ℕ) := ∀ p : ℕ, p.Prime → n.factorization p ∈ A

private def linearWeight : ArithmeticFunction ℝ := ⟨fun n => n, by simp⟩

private def oddWeight : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then n else 0, by simp⟩

private def weight (A : Set ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if allowed A n then (oddWeight * ζ) n else 0, by simp⟩

private theorem linear_mult : linearWeight.IsMultiplicative :=
  ⟨by simp [linearWeight], fun {_ _} _ => by simp [linearWeight]⟩

private theorem odd_mult : oddWeight.IsMultiplicative := by
  refine ⟨by simp [oddWeight], fun {m n} _ => ?_⟩
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [oddWeight, Nat.odd_mul, hm, hn]

variable {A : Set ℕ} {p : ℕ}

private theorem weight_mult (h : 0 ∈ A) : (weight A).IsMultiplicative := by
  classical
  have hw := odd_mult.mul (isMultiplicative_zeta.natCast (R := ℝ))
  have ha : allowed A 1 := by simp [allowed, h]
  refine ⟨by simpa only [weight, ArithmeticFunction.coe_mk, ite_eq_left ha] using hw.map_one,
    fun {m n} hc => ?_⟩
  have he : allowed A (m * n) ↔ allowed A m ∧ allowed A n := by
    unfold allowed
    rw [← forall_and]
    apply forall_congr'
    intro q
    rw [← forall_and, Nat.factorization_mul_of_coprime hc, Finsupp.add_apply]
    apply forall_congr'
    intro hq
    by_cases hm : q ∣ m
    · have hn : ¬q ∣ n := fun hn => hq.not_dvd_one (hc ▸ Nat.dvd_gcd hm hn)
      simp [Nat.factorization_eq_zero_of_not_dvd hn, h]
    · simp [Nat.factorization_eq_zero_of_not_dvd hm, h]
  by_cases hm : allowed A m <;> by_cases hn : allowed A n <;>
    simp only [weight, ArithmeticFunction.coe_mk, he, hm, hn, hw.2 hc] <;> simp

private theorem weight_pow (h : 0 ∈ A) (hp : p.Prime) (k : ℕ) :
    weight A (p ^ k) = A.indicator (fun i => ∑ j ∈ range (i + 1), oddWeight (p ^ j)) k := by
  classical
  have he : allowed A (p ^ k) ↔ k ∈ A := by
    refine ⟨fun ha => by simpa only [Nat.factorization_pow_self hp] using ha p hp, fun hk q _ => ?_⟩
    by_cases eq : p = q
    · subst q
      rwa [Nat.factorization_pow_self hp]
    · simpa [hp.factorization_pow, Finsupp.single_apply, eq] using h
  simp only [weight, ArithmeticFunction.coe_mk, he, coe_mul_zeta_apply,
    Nat.sum_divisors_prime_pow hp, Set.indicator]

-- When exponent one is allowed, remove the linear weight by Möbius inversion.
-- Otherwise the prime coefficients already vanish.
private def remainder (A : Set ℕ) : ArithmeticFunction ℝ := by
  classical
  exact if 1 ∈ A then ((μ : ArithmeticFunction ℝ).pmul linearWeight) * weight A else weight A

private theorem rem_mult (h : 0 ∈ A) : (remainder A).IsMultiplicative := by
  unfold remainder
  split
  · exact (isMultiplicative_moebius.intCast.pmul linear_mult).mul (weight_mult h)
  · exact weight_mult h

private theorem reconstruct (h : 1 ∈ A) : remainder A * linearWeight = weight A := by
  have hi : ((μ : ArithmeticFunction ℝ).pmul linearWeight) * linearWeight = 1 := by
    ext n
    calc
      _ = (n : ℝ) * ((μ * ζ : ArithmeticFunction ℝ) n) := by
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
        apply sum_congr rfl
        intro d hd
        rw [pmul_apply, natCoe_apply,
          zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)]
        have he : (d.1 : ℝ) * d.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1
        change _ * (d.1 : ℝ) * (d.2 : ℝ) = _
        rw [← he, Nat.cast_one]
        ring
      _ = _ := by rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]; split <;> simp_all
  rw [remainder, ite_eq_left h, mul_right_comm, hi, one_mul]

private theorem rem_succ (h : 1 ∈ A) (hp : p.Prime) (k : ℕ) :
    remainder A (p ^ (k + 1)) = weight A (p ^ (k + 1)) - p * weight A (p ^ k) := by
  rw [remainder, ite_eq_left h, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d m => ((μ : ArithmeticFunction ℝ).pmul linearWeight) d * weight A m),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hd : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hz (i : ℕ) : ((μ : ArithmeticFunction ℝ).pmul linearWeight) (p ^ (i + 1 + 1)) = 0 := by
    rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega)]
    simp
  simp only [hz, zero_mul, sum_const_zero, zero_add, pow_one, pow_zero, hd, Nat.div_one]
  rw [pmul_apply, pmul_apply, intCoe_apply, intCoe_apply, moebius_apply_prime hp]
  simp [linearWeight]
  ring

private def coeff (A : Set ℕ) (n : ℕ) : ℝ := remainder A n / (n : ℝ) ^ 2

private theorem coeff_mul (h : 0 ∈ A) {m n : ℕ} (hc : m.Coprime n) :
    coeff A (m * n) = coeff A m * coeff A n := by
  rw [coeff, (rem_mult h).2 hc, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  rfl

private theorem coeff_one (h : 0 ∈ A) : coeff A 1 = 1 := by
  simp [coeff, (rem_mult h).map_one]

private theorem weight_bound (h : 0 ∈ A) (hp : p.Prime) (k : ℕ) :
    ‖weight A (p ^ k)‖ ≤ 2 * (p : ℝ) ^ k := by
  rw [weight_pow h hp]
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk]
    calc
      _ ≤ ∑ j ∈ range (k + 1), (p : ℝ) ^ j := by
        apply norm_sum_le_of_le
        intro j _
        simp only [oddWeight, ArithmeticFunction.coe_mk]
        split <;> simp
      _ ≤ _ := by
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) - 1 by linarith)
        rw [geom_sum_mul, pow_succ]
        nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) k)
          (sub_nonneg.mpr hp')]
  · rw [Set.indicator_of_notMem hk, norm_zero]
    positivity

private theorem coeff_bound (h : 0 ∈ A) (hp : p.Prime) (k : ℕ) :
    ‖coeff A (p ^ k)‖ ≤ 4 * (1 / (p : ℝ)) ^ k := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb : ‖remainder A (p ^ k)‖ ≤ 4 * (p : ℝ) ^ k := by
    by_cases h1 : 1 ∈ A
    · cases k with
      | zero => simp [(rem_mult h).map_one]
      | succ k =>
        rw [rem_succ h1 hp]
        refine (norm_sub_le ..).trans ?_
        rw [norm_mul, Real.norm_natCast]
        nlinarith [weight_bound h hp (k + 1),
          mul_le_mul_of_nonneg_left (weight_bound h hp k) hp'.le, pow_succ (p : ℝ) k]
    · rw [remainder, ite_eq_right h1]
      linarith [weight_bound h hp k, pow_pos hp' k]
  rw [coeff, norm_div, Nat.cast_pow, norm_pow, norm_pow, Real.norm_natCast, div_pow, one_pow,
    div_le_iff₀ (by positivity)]
  convert hb using 1
  field_simp

private theorem coeff_prime (h : 0 ∈ A) (hp : p.Prime) :
    ‖coeff A p‖ ≤ 1 / (p : ℝ) ^ 2 := by
  have hb : ‖remainder A p‖ ≤ 1 := by
    by_cases h1 : 1 ∈ A
    · have he := rem_succ h1 hp 0
      rw [pow_one, pow_zero, (weight_mult h).map_one, mul_one] at he
      rw [he, show weight A p = _ from (pow_one p) ▸ weight_pow h hp 1,
        Set.indicator_of_mem h1]
      rcases hp.eq_two_or_odd with rfl | ho
      · norm_num [oddWeight, Nat.odd_iff, sum_range_succ]
      · simp [oddWeight, Nat.odd_iff, sum_range_succ, ho]
    · have he := weight_pow h hp 1
      rw [pow_one, Set.indicator_of_notMem h1] at he
      simp [remainder, h1, he]
  rw [coeff, norm_div, norm_pow, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-- The real reciprocal of a natural prime lies between zero and one half, inclusive. -/
theorem recip_bounds (hp : p.Prime) :
    0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / 2 := by
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)⟩

private theorem coeff_series (h : 0 ∈ A) (hp : p.Prime) :
    Summable (fun k : ℕ => ‖coeff A (p ^ k)‖) := by
  obtain ⟨h0, h2⟩ := recip_bounds hp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coeff_bound h hp)
    ((summable_geometric_of_lt_one h0 (by linarith)).mul_left 4)

private theorem local_bound (h : 0 ∈ A) (hp : p.Prime) :
    ∑' k : ℕ, ‖coeff A (p ^ k)‖ ≤ 1 + 9 * (1 / (p : ℝ) ^ 2) := by
  obtain ⟨h0, h2⟩ := recip_bounds hp
  have hs := coeff_series h hp
  rw [← hs.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one, pow_zero, pow_one,
    coeff_one h, norm_one]
  have hg := (hasSum_geometric_of_lt_one h0 (by linarith)).mul_right
    (4 * (1 / (p : ℝ)) ^ 2)
  have ht := ((summable_nat_add_iff 2).mpr hs).tsum_le_tsum
    (fun k => show ‖coeff A (p ^ (k + 2))‖ ≤ (1 / (p : ℝ)) ^ k * (4 * (1 / (p : ℝ)) ^ 2) by
      convert coeff_bound h hp (k + 2) using 1
      ring) hg.summable
  rw [hg.tsum_eq] at ht
  have hi : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hb := mul_le_mul_of_nonneg_right hi (show 0 ≤ 4 * (1 / (p : ℝ)) ^ 2 by positivity)
  rw [div_pow, one_pow] at ht hb
  linarith [coeff_prime h hp]

-- Bound each partial sum by the Euler product over smooth numbers. The terms
-- beyond the constant coefficient contribute at most 9 / p² at each prime.
private theorem coeff_summable (h : 0 ∈ A) : Summable (fun n => ‖coeff A n‖) := by
  let f := fun n => ‖coeff A n‖
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 9
  refine summable_of_sum_range_le (c := Real.exp (∑' n : ℕ, 9 * (1 / (n : ℝ) ^ 2)))
    (fun _ => norm_nonneg _) fun N => ?_
  have hf : f 1 = 1 := by simp [f, coeff_one h]
  have hm : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n :=
    fun {_ _} hc => by rw [show f _ = _ from congrArg norm (coeff_mul h hc), norm_mul]
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf hm
    (fun {_} hp => by simpa only [f, norm_norm] using coeff_series h hp) N).2
  have hi := (hasSum_subtype_iff_indicator (s := N.smoothNumbers) (f := f)).mp he
  calc
    _ = ∑ n ∈ range N, (N.smoothNumbers).indicator f n := by
      apply sum_congr rfl
      intro n hn
      by_cases hz : n = 0
      · subst n
        simp [Set.indicator, f, coeff]
      exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hz)
        (mem_range.mp hn)) f).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) :=
      sum_le_hasSum _ (fun _ _ => by simp [Set.indicator, f]; split <;> simp) hi
    _ ≤ ∏ p ∈ N.primesBelow, (1 + 9 * (1 / (p : ℝ) ^ 2)) :=
      Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _))
        fun _ hp => local_bound h (Nat.mem_primesBelow.mp hp).2
    _ ≤ _ := (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
      (Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun _ _ => by positivity))

private def mainTerm (A : Set ℕ) : ArithmeticFunction ℝ := by
  classical
  exact if 1 ∈ A then linearWeight else 1

private def avg (A : Set ℕ) : ℝ := by
  classical
  exact if 1 ∈ A then 1 / 2 else 0

private def partialSum (A : Set ℕ) (n : ℕ) := ∑ i ∈ Ioc 0 n, mainTerm A i

open scoped Classical in
private theorem partial_eq (A : Set ℕ) (n : ℕ) :
    partialSum A n = if 1 ∈ A then (n : ℝ) * (n + 1) / 2 else if n = 0 then 0 else 1 := by
  classical
  unfold partialSum mainTerm
  split
  · change (∑ i ∈ Ioc 0 n, (i : ℝ)) = _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _), ih]
      push_cast
      ring
  · cases n <;> simp [ArithmeticFunction.one_apply]

private theorem partial_le (A : Set ℕ) (n : ℕ) : ‖partialSum A n‖ ≤ (n : ℝ) ^ 2 := by
  rw [partial_eq]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [ite_eq_right hn]
  split
  · rw [Real.norm_of_nonneg (by positivity)]
    nlinarith
  · rw [norm_one]
    nlinarith

private theorem partial_limit (A : Set ℕ) (m : ℕ) :
    Tendsto (fun n : ℕ => partialSum A (n / m) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / (m : ℝ) ^ 2 * avg A)) := by
  classical
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hd : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
    have ht := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1 / (m : ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using ht
  by_cases h : 1 ∈ A
  · have ht := (hd.mul (hd.add h0)).div_const 2
    simp only [avg, ite_eq_left h]
    convert ht using 1
    · ext n
      rw [partial_eq, ite_eq_left h]
      ring
    · congr 1; ring
  · simp only [avg, ite_eq_right h, mul_zero]
    have ht := h0.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    apply squeeze_zero (fun n => ?_) (fun n => ?_) ht
    · rw [partial_eq, ite_eq_right h]
      split <;> positivity
    · rw [partial_eq, ite_eq_right h, div_pow, one_pow]
      split <;> simp

-- The normalized inner sum is bounded by 1 / m², so the absolute convergence
-- above lets us pass the limit through the outer sum.
private theorem summatory_limit (h : 0 ∈ A) :
    Tendsto (fun n : ℕ => (∑ i ∈ Ioc 0 n, weight A i) / (n : ℝ) ^ 2) atTop
      (𝓝 ((∑' m, coeff A m) * avg A)) := by
  classical
  have he : remainder A * mainTerm A = weight A := by
    by_cases h1 : 1 ∈ A
    · rw [mainTerm, ite_eq_left h1, reconstruct h1]
    · simp [mainTerm, remainder, h1]
  let f (n m : ℕ) := remainder A m * (partialSum A (n / m) / (n : ℝ) ^ 2)
  have hs (n : ℕ) : (∑ i ∈ Ioc 0 n, weight A i) / (n : ℝ) ^ 2 = ∑' m, f n m := by
    rw [← he, sum_Ioc_mul_eq_sum_sum, sum_div, tsum_eq_sum (s := Ioc 0 n)]
    · simp only [f, partialSum, mul_div_assoc]
    intro m hm
    by_cases hz : m = 0
    · simp [f, hz]
    have hn : n < m := by simp at hm; omega
    simp [f, Nat.div_eq_of_lt hn, partialSum]
  simp_rw [hs]
  rw [← tsum_mul_right]
  apply tendsto_tsum_of_dominated_convergence (coeff_summable h)
  · intro m
    convert (partial_limit A m).const_mul (remainder A m) using 2
    rw [coeff]
    ring
  filter_upwards [eventually_gt_atTop 0] with n hn m
  by_cases hm : m = 0
  · simp [f, hm, coeff]
  have hm' : 0 < (m : ℝ) := by positivity
  have hle : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  unfold f
  rw [norm_mul, norm_div, norm_pow, Real.norm_natCast,
    coeff, norm_div, norm_pow, Real.norm_natCast, div_eq_mul_one_div ‖remainder A m‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (div_le_div_of_nonneg_right (partial_le A _) (sq_nonneg _)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hle _

private abbrev fiber (n : ℕ) := {q : Quaternion ℚ | q ∈ 𝐇 ∧ Quaternion.normSq q = n}

private abbrev selected (A : Set ℕ) := 𝐒ᴳ {n : ℕ | 0 < n ∧ allowed A n}

private theorem fiber_finite (n : ℕ) (hn : 0 < n) : (fiber n).Finite := by
  have h₁ : 1 ∈ n.divisors.filter (fun d => Odd d) := by simp [hn.ne']
  have hpos : 1 ≤ ∑ d ∈ n.divisors with Odd d, d :=
    single_le_sum (f := id) (fun d _ => Nat.zero_le d) h₁
  by_contra hi
  have hz : (fiber n).ncard = 0 := Set.Infinite.ncard hi
  have he := card_hurwitz_norm_eq n hn
  change (fiber n).ncard = _ at he
  omega

private theorem count_eq (A : Set ℕ) (N : ℕ) :
    ((selected A ∩ 𝐒 N).ncard : ℝ) = 24 * ∑ n ∈ Ioc 0 N, weight A n := by
  classical
  let s := (Ioc 0 N).filter (allowed A)
  have he : selected A ∩ 𝐒 N = ⋃ n : s, fiber n := by
    ext q
    constructor
    · rintro ⟨⟨hq, n, ⟨hp, ha⟩, hn⟩, _, _, hle⟩
      rw [hn] at hle
      exact Set.mem_iUnion.mpr ⟨⟨n, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hp, by exact_mod_cast hle⟩, ha⟩⟩, hq, hn⟩
    · intro hx
      obtain ⟨⟨n, hn⟩, hq, heq⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hn, ha⟩ := mem_filter.mp hn
      obtain ⟨hp, hle⟩ := mem_Ioc.mp hn
      refine ⟨⟨hq, n, ⟨hp, ha⟩, heq⟩, hq, ?_, by rw [heq]; exact_mod_cast hle⟩
      intro hz
      exact hp.ne' (by exact_mod_cast heq.symm.trans (Quaternion.normSq_eq_zero.mpr hz))
  have hp (n : s) := (mem_Ioc.mp (mem_filter.mp n.property).1).1
  have hd : Pairwise fun i j : s => Disjoint (fiber i) (fiber j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q h₁ h₂
    apply hij
    exact Subtype.ext (by exact_mod_cast h₁.2.symm.trans h₂.2)
  rw [he, Set.ncard_iUnion_of_finite (fun n : s => fiber_finite n (hp n)) hd,
    finsum_eq_sum_of_fintype, Nat.cast_sum]
  simp only [weight, ArithmeticFunction.coe_mk, ← sum_filter, mul_sum]
  rw [← sum_attach s (fun n => 24 * (oddWeight * ζ) n)]
  apply sum_congr rfl
  intro n _
  have hf : (fiber n).ncard = _ := card_hurwitz_norm_eq n (hp n)
  rw [hf, coe_mul_zeta_apply, Nat.cast_mul, Nat.cast_sum, sum_filter]
  simp [oddWeight]

private theorem total_limit :
    Tendsto (fun n : ℕ => ((𝐒 n).ncard : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2)) := by
  obtain ⟨C, hc⟩ := card_hurwitz_norm_le_asymptotic.1
  have ht : Tendsto (fun n : ℕ => C * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_eq_abs, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos hn' 2),
    div_le_iff₀ (by positivity)]
  convert hc n hn using 1
  · rw [mul_comm ((n : ℝ) ^ 2)]; rfl
  · field_simp

private def series (A : Set ℕ) (x : ℝ) := ∑' k : A, x ^ (k : ℕ)

private def factor (A : Set ℕ) (p : ℕ) :=
  series A (1 / p) - 1 / (p : ℝ) * series A ((1 / p) ^ 2)

private theorem geometric_sub (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Summable (fun k : A => x ^ (k : ℕ)) :=
  (summable_geometric_of_lt_one hx hx').subtype (· ∈ A)

private def localWeight (p k : ℕ) : ℝ :=
  (∑ j ∈ range (k + 1), oddWeight (p ^ j)) / ((p : ℝ) ^ k) ^ 2

-- On prime powers the convolution inverse acts by a single shift. Summing this
-- difference supplies the factor 1 - 1 / p.
private theorem local_series (h : 0 ∈ A) (h1 : 1 ∈ A) (hp : p.Prime) :
    ∑' k : ℕ, coeff A (p ^ k) =
      ∑' k : A, (1 - 1 / (p : ℝ)) * localWeight p k := by
  let w (k : ℕ) := weight A (p ^ k) / ((p : ℝ) ^ k) ^ 2
  obtain ⟨h0, h2⟩ := recip_bounds hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : Summable w := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ ((summable_geometric_of_lt_one h0 (by linarith)).mul_left 2)
    intro k
    unfold w
    rw [norm_div, norm_pow, norm_pow, Real.norm_natCast, div_pow, one_pow,
      div_le_iff₀ (by positivity)]
    convert weight_bound h hp k using 1
    field_simp
  have he (k : ℕ) : coeff A (p ^ (k + 1)) = w (k + 1) - 1 / (p : ℝ) * w k := by
    unfold coeff w
    rw [rem_succ h1 hp, Nat.cast_pow, pow_succ (p : ℝ)]
    field_simp
  have hi : A.indicator (fun k => (1 - 1 / (p : ℝ)) * localWeight p k) =
      fun k => (1 - 1 / (p : ℝ)) * w k := by
    ext k
    simp only [w, weight_pow h hp, localWeight, Set.indicator]
    split <;> simp
  have hw : w 0 = 1 := by simp [w, (weight_mult h).map_one]
  rw [tsum_subtype A (fun k => (1 - 1 / (p : ℝ)) * localWeight p k), hi,
    tsum_mul_left, (coeff_series h hp).of_norm.tsum_eq_zero_add, pow_zero, coeff_one h]
  simp_rw [he]
  rw [((summable_nat_add_iff 1).mpr hs).tsum_sub (hs.mul_left (1 / (p : ℝ))),
    tsum_mul_left, hs.tsum_eq_zero_add, hw]
  ring

private theorem local_odd (h : 0 ∈ A) (h1 : 1 ∈ A) (hp : p.Prime) (hodd : 2 < p) :
    ∑' k : ℕ, coeff A (p ^ k) = factor A p := by
  obtain ⟨h0, h2⟩ := recip_bounds hp
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [local_series h h1 hp, factor, series, series, ← tsum_mul_left,
    ← (geometric_sub A h0 (by linarith)).tsum_sub
      ((geometric_sub A (sq_nonneg _) (by nlinarith)).mul_left _)]
  apply tsum_congr
  intro k
  have hw (j : ℕ) : oddWeight (p ^ j) = (p : ℝ) ^ j := by simp [oddWeight, ho.pow]
  unfold localWeight
  simp_rw [hw]
  rw [show 1 - 1 / (p : ℝ) = (p - 1 : ℝ) / p by field_simp,
    div_mul_div_comm, mul_geom_sum, pow_succ, pow_right_comm (1 / (p : ℝ)), div_pow, one_pow]
  field_simp

private theorem local_two (h : 0 ∈ A) (h1 : 1 ∈ A) :
    ∑' k : ℕ, coeff A (2 ^ k) = 1 / 2 * series A ((1 / 2) ^ 2) := by
  rw [local_series h h1 Nat.prime_two, series, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : (∑ j ∈ range (k.val + 1), oddWeight (2 ^ j)) = 1 := by
    rw [sum_range_succ']
    have hz (j : ℕ) : oddWeight (2 ^ (j + 1)) = 0 := by
      simp [oddWeight, pow_succ, Nat.odd_iff]
    simp only [hz, sum_const_zero, zero_add, pow_zero]
    simp [oddWeight]
  rw [localWeight, he, pow_right_comm (1 / (2 : ℝ)), div_pow, one_pow]
  norm_num

private abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

private theorem euler (h : 0 ∈ A) (h1 : 1 ∈ A) :
    ∑' n, coeff A n = 1 / 2 * series A ((1 / 2) ^ 2) * ∏' p : OddPrime, factor A p := by
  let F (p : Nat.Primes) := ∑' k : ℕ, coeff A (p.val ^ k)
  let t : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hf : HasProd F (∑' n, coeff A n) :=
    EulerProduct.eulerProduct_hasProd (coeff_one h) (coeff_mul h)
      (coeff_summable h) (by simp [coeff])
  have ht : F t = 1 / 2 * series A ((1 / 2) ^ 2) := local_two h h1
  have hn : F t ≠ 0 := by
    rw [ht]
    have hs : 0 < series A ((1 / 2) ^ 2) :=
      (geometric_sub A (by norm_num) (by norm_num)).tsum_pos
        (fun _ => by positivity) ⟨0, h⟩ (by simp)
    positivity
  let g (p : Nat.Primes) := if p = t then F t else 1
  have hg : HasProd g (F t) := by
    simpa [g] using (hasProd_single (f := g) t (fun p hp => by simp [g, hp]))
  let i : OddPrime → Nat.Primes := fun p => ⟨p.val, p.property.1⟩
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (congrArg (fun q : Nat.Primes => q.val) he)
  have hd := hf.div₀ hg hn
  have hout (p : Nat.Primes) (hp : p ∉ Set.range i) : F p / g p = 1 := by
    have hp2 := p.property.two_le
    have he : p = t := by
      apply Subtype.ext
      change p.val = 2
      by_contra hne
      exact hp ⟨⟨p.val, p.property, by omega⟩, rfl⟩
    subst p
    simp [g, hn]
  have he : (fun p => F p / g p) ∘ i = fun p => factor A p.val := by
    ext p
    have hne : i p ≠ t := fun he => p.property.2.ne (congrArg Subtype.val he.symm)
    change F (i p) / g (i p) = _
    rw [show g (i p) = 1 by simp [g, hne], div_one]
    exact local_odd h h1 p.property.1 p.property.2
  have hr := ((hi.hasProd_iff hout).mpr hd).tprod_eq
  rw [he] at hr
  rw [← ht, hr, mul_div_cancel₀ _ hn]

-- Omitting either of the first two exponents leaves a deficit of at least
-- 1 / (2p), even after bounding the remaining exponents by a geometric tail.
private theorem factor_bound (h : ¬(0 ∈ A ∧ 1 ∈ A)) (p : OddPrime) :
    0 ≤ factor A p ∧ factor A p ≤ 1 - 1 / (p : ℝ) / 2 := by
  classical
  let x := 1 / (p : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h3 : x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 3 ≤ p.val from p.property.2))
  let f (k : ℕ) := x ^ k - x * (x ^ 2) ^ k
  have hi : HasSum (A.indicator f) (factor A p) := by
    apply (hasSum_subtype_iff_indicator (s := A) (f := f)).mp
    unfold factor series
    exact (geometric_sub A hx (by linarith)).hasSum.sub
      ((geometric_sub A (sq_nonneg _) (by nlinarith)).hasSum.mul_left x)
  constructor
  · rw [← hi.tsum_eq]
    refine tsum_nonneg (fun k => ?_)
    unfold Set.indicator
    split
    · exact sub_nonneg.mpr (mul_le_of_le_one_left (by positivity) (by linarith : x ≤ 1)
        |>.trans (pow_le_pow_left₀ (sq_nonneg x) (by nlinarith : x ^ 2 ≤ x) k))
    · exact le_rfl
  have ht := (hasSum_geometric_of_lt_one hx (by linarith)).mul_right (x ^ 2)
  have hb := ((summable_nat_add_iff 2).mpr hi.summable).tsum_le_tsum
    (fun k => show A.indicator f (k + 2) ≤ x ^ k * x ^ 2 by
      rw [← pow_add]
      unfold Set.indicator f
      split
      · exact sub_le_self _ (by positivity)
      · positivity) ht.summable
  rw [ht.tsum_eq] at hb
  have hi' : (1 - x)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hi' (sq_nonneg x))
  have hlow : A.indicator f 0 + A.indicator f 1 ≤ 1 - x := by
    by_cases h0 : 0 ∈ A
    · simp [Set.indicator, h0, show 1 ∉ A from fun h1 => h ⟨h0, h1⟩, f]
    · rw [Set.indicator_of_notMem h0, zero_add]
      by_cases h1 : 1 ∈ A
      · rw [Set.indicator_of_mem h1]
        simp only [f, pow_one]
        nlinarith [show 0 ≤ x * x ^ 2 by positivity]
      · rw [Set.indicator_of_notMem h1]
        linarith
  rw [← hi.tsum_eq, ← hi.summable.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one]
  change _ ≤ 1 - x / 2
  nlinarith

private theorem product_zero (h : ¬(0 ∈ A ∧ 1 ∈ A)) :
    ∏' p : OddPrime, factor A p = 0 := by
  let g (p : OddPrime) := 1 / (p : ℝ) / 2
  have hns : ¬Summable g := by
    intro hs
    apply not_summable_one_div_on_primes
    have hi := (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime ∧ 2 < p})
      (f := fun p : ℕ => 1 / (p : ℝ) / 2)).mp hs
    refine (summable_congr_atTop ?_).mpr (hi.mul_right 2)
    filter_upwards [eventually_gt_atTop 2] with p hp
    simp [Set.indicator, hp]
  have hpos (p : OddPrime) : 0 ≤ g p := by unfold g; positivity
  have ht : Tendsto (fun s : Finset OddPrime => ∑ p ∈ s, g p) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨s, hs⟩ : ∃ s : Finset OddPrime, b < ∑ p ∈ s, g p := by
      by_contra! hb
      exact hns (summable_of_sum_le hpos hb)
    filter_upwards [eventually_ge_atTop s] with t hst
    exact hs.le.trans (sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hpos i))
  apply HasProd.tprod_eq
  change Tendsto (fun s : Finset OddPrime => ∏ p ∈ s, factor A p) atTop (𝓝 0)
  refine squeeze_zero (fun s => Finset.prod_nonneg fun p _ => (factor_bound h p).1)
    (fun s => ?_) (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  simp only [Function.comp_apply, ← sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p _ => (factor_bound h p).1)
  intro p _
  apply (factor_bound h p).2.trans
  convert Real.add_one_le_exp (-g p) using 1
  unfold g
  ring

private theorem density_limit (A : Set ℕ) :
    Tendsto (fun N : ℕ => ρ (selected A) N) atTop
      (𝓝 (6 / Real.pi ^ 2 * series A ((1 / 2) ^ 2) * ∏' p : OddPrime, factor A p)) := by
  classical
  by_cases h : 0 ∈ A
  · have ht := ((summatory_limit h).const_mul 24).div total_limit
      (pow_ne_zero 2 Real.pi_pos.ne')
    have he : 24 * ((∑' m, coeff A m) * avg A) / Real.pi ^ 2 =
        6 / Real.pi ^ 2 * series A ((1 / 2) ^ 2) * ∏' p : OddPrime, factor A p := by
      by_cases h1 : 1 ∈ A
      · rw [euler h h1, avg, ite_eq_left h1]
        ring
      · rw [product_zero (A := A) (by simp [h1]), avg, ite_eq_right h1]
        ring
    rw [← he]
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply, ← mul_div_assoc, ← count_eq, div_div_div_cancel_right₀ (by positivity)]
    rfl
  · rw [product_zero (A := A) (by simp [h]), mul_zero]
    have he (n : ℕ) : weight A n = 0 := by
      obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
      have hn : ¬allowed A n := fun ha => h (Nat.factorization_eq_zero_of_lt
        (show n < p from hp) ▸ ha p hprime)
      simp [weight, hn]
    simp only [count_eq, he, sum_const_zero, mul_zero, zero_div]
    exact tendsto_const_nhds

end

end Helpers

/-- **Density of Hurwitz quaternions whose norm has prescribed prime exponents.** A Hurwitz
quaternion is a quaternion whose four rational coordinates are either all integers or all halves
of odd integers; its norm is the sum of the squares of its coordinates. For a natural number $N$
let $S(N)$ be the set of nonzero Hurwitz quaternions of norm at most $N$. Let $A$ be a set of
natural numbers, let $G$ be the set of positive integers $n$ such that for every prime $p$ the
exponent $\nu_p(n)$ of $p$ in $n$ lies in $A$, and let $H_G$ be the set of Hurwitz quaternions
whose norm lies in $G$. Then the ratio $|H_G \cap S(N)| / |S(N)|$ tends, as $N \to \infty$, to
$$\frac{6}{\pi^2} \Bigl( \sum_{k \in A} 2^{-2k} \Bigr)
\prod_{p > 2} \Bigl( \sum_{k \in A} p^{-k} - \frac{1}{p} \sum_{k \in A} p^{-2k} \Bigr),$$
the product running over the odd primes $p$. Here $6/\pi^2 = 1/\zeta(2)$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Theorem 5. -/
public theorem density_hurwitz_norm_valuations_in (A : Set ℕ) :
    Filter.Tendsto
      (fun N : ℕ => ρ (𝐒ᴳ (Set.ofPred fun n : ℕ =>
        0 < n ∧ ∀ p : ℕ, p.Prime → n.factorization p ∈ A)) N)
      Filter.atTop
      (nhds (6 / Real.pi ^ 2 * (∑' k : A, 1 / (2 : ℝ) ^ (2 * (k : ℕ))) *
        ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
          (∑' k : A, 1 / ((p : ℕ) : ℝ) ^ (k : ℕ) -
            1 / ((p : ℕ) : ℝ) * ∑' k : A, 1 / ((p : ℕ) : ℝ) ^ (2 * (k : ℕ)))))
    := by
  simpa only [series, factor, div_pow, one_pow, pow_mul, selected, allowed, OddPrime]
    using! density_limit A

end

end MetaMathlibExt
