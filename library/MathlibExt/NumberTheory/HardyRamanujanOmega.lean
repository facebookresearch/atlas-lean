/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# Concentration of the count of distinct prime factors
-/

namespace Nat
open Finset Filter
open scoped Topology

private abbrev primesTo (N : ℕ) := (Icc 1 N).filter Nat.Prime
private noncomputable abbrev mass (N : ℕ) : ℝ := ∑ p ∈ primesTo N, 1 / (p : ℝ)
private noncomputable abbrev W (i : ℕ) : ℝ := (i+1).primeFactors.card

private lemma raw (N : ℕ) :
    (N : ℝ)*mass N - N ≤ ∑ i ∈ range N, W i ∧
    ∑ i ∈ range N, (W i)^2 ≤ N * (mass N + (mass N)^2) := by
  let S := primesTo N
  let I (p i : ℕ) : ℝ := if p ∣ i+1 then 1 else 0
  have hW {i : ℕ} (hi : i ∈ range N) : W i = ∑ p ∈ S, I p i := by
    have he : (i+1).primeFactors = S.filter (· ∣ i+1) := by
      ext p; rw [mem_filter]; constructor
      · intro hp; have hf := prime_of_mem_primeFactors hp
        exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hf.one_le,
          (le_of_mem_primeFactors hp).trans (mem_range.mp hi)⟩, hf⟩, dvd_of_mem_primeFactors hp⟩
      · intro h; exact mem_primeFactors.mpr ⟨(mem_filter.mp h.1).2,h.2,by omega⟩
    change ((i+1).primeFactors.card : ℝ) = _
    simp only [he,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,I]
  have cnt (p : ℕ) : (∑ i ∈ range N, I p i) = ((N/p : ℕ) : ℝ) := by
    simp only [I, ← Nat.card_multiples, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hc : (S.card : ℝ) ≤ N := by
    exact_mod_cast (card_filter_le ..).trans (show (Icc 1 N).card ≤ N by rw [Nat.card_Icc]; omega)
  constructor
  · rw [sum_congr rfl (fun i hi => hW hi), sum_comm]; simp_rw [cnt]
    have e (p : ℕ) (hp : p ∈ S) : (N : ℝ)*(1/p)-1 ≤ (N/p : ℕ) := by
      have hpos := (mem_filter.mp hp).2.pos
      have hb := Nat.lt_mul_div_succ N hpos
      have H : (N : ℝ) < (p : ℝ)*((N/p : ℕ)+1) := by exact_mod_cast hb
      have h' : (N : ℝ)/p ≤ (N/p : ℕ)+1 := (div_le_iff₀ (by exact_mod_cast hpos)).mpr
        (by linarith [mul_comm (p : ℝ) ((N/p : ℕ)+1)])
      linarith [show (N : ℝ)*(1/p) = N/p by ring]
    have HH := sum_le_sum e
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_one] at HH
    change (N : ℝ)*mass N - S.card ≤ _ at HH; linarith
  · rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (hW hi))]
    conv_lhs => simp only [sq, sum_mul_sum]
    rw [sum_comm]
    let K (p q : ℕ) := (N : ℝ)*(1/(p : ℝ))*(1/(q : ℝ)) + (if q = p then (N : ℝ)/p else 0)
    have e (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
        (∑ i ∈ range N, I p i * I q i) ≤ K p q := by
      by_cases h : q=p
      · subst q
        have H (i : ℕ) : I p i*I p i = I p i := by dsimp [I]; split_ifs <;> simp
        simp only [H,cnt,K,ite_true]
        exact Nat.cast_div_le.trans (le_add_of_nonneg_left (by positivity))
      · have hc' := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr (Ne.symm h)
        have H (i : ℕ) : I p i * I q i = I (p*q) i := by
          have he : p*q ∣ i+1 ↔ p ∣ i+1 ∧ q ∣ i+1 :=
            ⟨fun t => ⟨(dvd_mul_right ..).trans t,(dvd_mul_left ..).trans t⟩,
             fun t => hc'.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
          by_cases ha : p ∣ i+1 <;> by_cases hb : q ∣ i+1 <;> simp [I, he, ha, hb]
        simp only [H,cnt,K,h,ite_false,add_zero]
        calc _ ≤ (N : ℝ)/(p*q : ℕ) := Nat.cast_div_le
             _ = _ := by push_cast; ring
    calc
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, K p q := by
        apply sum_le_sum; intro p hp; rw [sum_comm]; exact sum_le_sum (e p hp)
      _ = _ := by
        have row (p : ℕ) (hp : p ∈ S) : (∑ q ∈ S, K p q) =
            (N : ℝ)*(1/p)*mass N + N*(1/(p : ℝ)) := by
          dsimp only [K]; rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left hp]
          change _ + (N : ℝ)/p = _; ring
        rw [sum_congr rfl row, sum_add_distrib, ← sum_mul, ← mul_sum]
        change (N : ℝ)*mass N*mass N + N*mass N = _
        ring

/-- **Mean-square bound for the number of distinct prime divisors.** Set $H=\sum_{p\le N}1/p$
over primes. Then $\sum_{1\le n\le N}(\omega(n)-H)^2\le 3NH$. In particular this estimate
controls the upper tail and lower tail about the same center.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §2.3, (2.5)–(2.11), pp. 27–30. The explicit untruncated second-moment bound is derived here using the one-sided floor errors. -/
public theorem omega_mean_square (N : ℕ) :
    let H := ∑ p ∈ (Icc 1 N).filter Nat.Prime, 1 / (p : ℝ)
    (∑ i ∈ range N, (((i+1).primeFactors.card : ℝ) - H)^2) ≤ 3 * N * H := by
  have h₁ := (raw N).1; have h₂ := (raw N).2
  have hH : 0 ≤ mass N := sum_nonneg fun _ _ => by positivity
  change (∑ i ∈ range N, (W i - mass N)^2) ≤ _
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  change _ ≤ 3 * N * mass N
  nlinarith [mul_le_mul_of_nonneg_right h₁ hH]

private lemma tail {N : ℕ} (L C t : ℝ) (ht : 0 < t) (hc : |mass N - L| ≤ C) :
    (((range N).filter fun i => t ≤ |W i-L|).card : ℝ) * t^2 ≤
      N * (6 * mass N + 2*C^2) := by
  classical
  let B := (range N).filter fun i => t ≤ |W i-L|
  have hM := omega_mean_square N
  change (∑ i ∈ range N, (W i-mass N)^2) ≤ 3*N*mass N at hM
  have hc₂ : (mass N-L)^2 ≤ C^2 := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hc)).mpr hc
    |>.trans_eq' (sq_abs _)
  calc
    _ = ∑ _i ∈ B, t^2 := by simp [B]
    _ ≤ ∑ i ∈ B, (W i-L)^2 := sum_le_sum fun i hi => by
      rw [← sq_abs (W i-L)]; exact pow_le_pow_left₀ ht.le (mem_filter.mp hi).2 2
    _ ≤ ∑ i ∈ range N, (W i-L)^2 := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ i ∈ range N, (2*(W i-mass N)^2 + 2*C^2) := sum_le_sum fun i _ => by
      nlinarith [sq_nonneg ((W i-mass N)-(mass N-L))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]; nlinarith

/-- **Relative concentration from the prime harmonic estimate.** Suppose the sum of $1/p$ over
primes up to $N$ differs from $\log\log N$ by a bounded amount for $N\ge2$. For each fixed
$\varepsilon>0$, the proportion of positive integers $n\le N$ satisfying
$|\omega(n)-\log\log N|\ge\varepsilon\log\log N$ tends to zero.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §2.3, Theorem 2.3.1 and discussion on pp. 27–31; Proposition C.3.1(2). The relative concentration statement is derived here using a second moment rather than the limiting Gaussian law. -/
public theorem omega_relative_concentration_of_mertens
    (hM : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |(∑ p ∈ (Icc 1 N).filter Nat.Prime, 1 / (p : ℝ)) - Real.log (Real.log N)| ≤ C)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (fun N : ℕ =>
      (((range N).filter fun i => ε * Real.log (Real.log N) ≤
        |((i+1).primeFactors.card : ℝ) - Real.log (Real.log N)|).card : ℝ) / N) atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC⟩ := hM
  let L (N : ℕ) := Real.log (Real.log N)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _
    (hL.const_div_atTop (14 / ε^2))
  filter_upwards [eventually_ge_atTop 2, hL.eventually_gt_atTop 0,
    hL.eventually_ge_atTop C, hL.eventually_ge_atTop (C^2)] with N hN hl hc hc₂
  let B := ((range N).filter fun i => ε*L N ≤ |W i-L N|).card
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := hC N hN; change |mass N-L N| ≤ C at hb
  have hm : mass N ≤ 2*L N := by linarith [(abs_le.mp hb).2]
  have H := tail (L N) C (ε*L N) (mul_pos hε hl) hb
  change (B : ℝ)*(ε*L N)^2 ≤ _ at H
  change (B : ℝ)/N ≤ 14/ε^2/L N
  rw [div_le_div_iff₀ hn hl, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
  have HH : (B : ℝ)*(ε*L N)^2 ≤ N*(14*L N) :=
    H.trans (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  exact le_of_mul_le_mul_right (show (B : ℝ)*L N*ε^2*L N ≤ 14*N*L N by nlinarith only [HH]) hl

end Nat
