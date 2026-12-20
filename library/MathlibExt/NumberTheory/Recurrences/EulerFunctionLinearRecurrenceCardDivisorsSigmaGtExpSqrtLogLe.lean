/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.RoughNumberSieve
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Integers whose sum of divisors has many divisors

`MetaMathlibExt.card_divisors_sigma_gt_exp_sqrt_log_le` bounds the number of integers
whose divisor sum has more than the specified number of divisors.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Finset Real ArithmeticFunction

private theorem divisor_card_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z : ℕ × ℕ => z.1 * z.2)
  intro d hd
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
  exact ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
    Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩

private theorem divisor_card_prod_le {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).divisors.card ≤ ∏ p ∈ s, (f p).divisors.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp]
    have hs (q) (hq : q ∈ s) := hf q (mem_insert_of_mem hq)
    exact (divisor_card_mul_le (hf p (mem_insert_self p s)) (prod_ne_zero_iff.mpr hs)).trans
      (Nat.mul_le_mul_left _ (ih hs))

private theorem card_interval_le {x : ℝ} (hx : 0 ≤ x) :
    ((Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
  simpa using Nat.floor_le hx

private noncomputable def multiples (x : ℝ) (q : ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (q ∣ ·)

private theorem card_multiples_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    ((multiples x q).card : ℝ) ≤ x / q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcard : (multiples x q).card ≤ (Icc 1 ⌊x / q⌋₊).card := by
    apply card_le_card_of_injOn (· / q)
    · intro n hn
      obtain ⟨hn, hd⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have hmul := Nat.div_mul_cancel hd
      apply mem_Icc.mpr
      have hn0 : 0 < n := hn₁
      refine ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hq, ?_⟩
      apply (Nat.le_floor_iff (div_nonneg hx hq'.le)).mpr
      apply (le_div_iff₀ hq').mpr
      rw [← Nat.cast_mul, hmul]
      exact (Nat.le_floor_iff hx).mp hn₂
    · intro a ha b hb he
      have ha' := Nat.div_mul_cancel (mem_filter.mp ha).2
      have hb' := Nat.div_mul_cancel (mem_filter.mp hb).2
      exact ha'.symm.trans ((congrArg (· * q) he).trans hb')
  exact (Nat.cast_le.mpr hcard).trans (card_interval_le (div_nonneg hx hq'.le))

private theorem card_union_multiples_le {x : ℝ} (hx : 0 ≤ x) (s : Finset ℕ)
    (q : ℕ → ℕ) (hq : ∀ j ∈ s, 0 < q j) :
    ((s.biUnion (fun j => multiples x (q j))).card : ℝ) ≤
      x * ∑ j ∈ s, (q j : ℝ)⁻¹ := by
  rw [mul_sum]
  refine (Nat.cast_le.mpr (card_biUnion_le (s := s))).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun j hj => by
    simpa only [div_eq_mul_inv] using card_multiples_le hx (hq j hj)

-- The reciprocal sum of the large squares is bounded by a telescoping sum.
private theorem square_reciprocal_sum_le (K N : ℕ) (hK : 0 < K) :
    (∑ j ∈ Ico K N, ((j + 1 : ℕ) ^ 2 : ℝ)⁻¹) ≤ (K : ℝ)⁻¹ := by
  by_cases hKN : K ≤ N
  · calc
      _ ≤ ∑ j ∈ Ico K N, ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) := by
        apply sum_le_sum
        intro j hj
        have hj' : 0 < (j : ℝ) := by exact_mod_cast hK.trans_le (mem_Ico.mp hj).1
        push_cast
        field_simp
        nlinarith
      _ = -(∑ j ∈ Ico K N, (((j + 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun _ _ => (neg_sub _ _).symm
      _ = (K : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
        rw [sum_Ico_sub (fun j : ℕ => (j : ℝ)⁻¹) hKN, neg_sub]
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ico_eq_empty_of_le (by omega : N ≤ K), sum_empty]
    positivity

private theorem card_square_multiples_le {x : ℝ} (hx : 0 ≤ x) {L : ℝ} (hL : 1 ≤ L) :
    (((Ico ⌊L ^ 2⌋₊ ⌊x⌋₊).biUnion (fun j => multiples x ((j + 1) ^ 2))).card : ℝ) ≤
      2 * x / L ^ 2 := by
  have hL₂ : 1 ≤ L ^ 2 := by nlinarith
  have hK : 0 < ⌊L ^ 2⌋₊ := by
    exact (Nat.le_floor_iff (sq_nonneg L)).mpr (by exact_mod_cast hL₂)
  have hK' : (0 : ℝ) < ⌊L ^ 2⌋₊ := by exact_mod_cast hK
  have hf := Nat.lt_floor_add_one (L ^ 2)
  have hK₁ : (1 : ℝ) ≤ ⌊L ^ 2⌋₊ := by exact_mod_cast hK
  have hK₂ : L ^ 2 ≤ 2 * (⌊L ^ 2⌋₊ : ℝ) := by linarith
  calc
    _ ≤ x * ∑ j ∈ Ico ⌊L ^ 2⌋₊ ⌊x⌋₊, (((j + 1) ^ 2 : ℕ) : ℝ)⁻¹ :=
      card_union_multiples_le hx _ _ (fun _ _ => by positivity)
    _ ≤ x * (⌊L ^ 2⌋₊ : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hx
      simpa only [Nat.cast_pow] using square_reciprocal_sum_le _ ⌊x⌋₊ hK
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hK' (by positivity)]
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hK₂)]

-- Expand the divisor count and send each term to a pair of complementary divisors.
private theorem divisor_reciprocal_sum_le (N : ℕ) :
    (∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) * (m : ℝ)⁻¹) ≤ (harmonic N : ℝ) ^ 2 := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, pow_two,
    sum_mul_sum, ← sum_product']
  conv_lhs =>
    enter [2, m]
    rw [← nsmul_eq_mul, ← sum_const]
  rw [sum_sigma']
  apply sum_le_sum_of_injOn (fun z : Σ _ : ℕ, ℕ => (z.2, z.1 / z.2))
  · rintro ⟨m, d⟩ hm ⟨n, e⟩ hn he
    change (d, m / d) = (e, n / e) at he
    obtain ⟨hde, hdiv⟩ := Prod.mk.inj he
    subst e
    have hd := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hm).2).1
    have he' := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hn).2).1
    exact congrArg (fun k : ℕ => (⟨k, d⟩ : Σ _ : ℕ, ℕ))
      (hd.symm.trans ((congrArg (· * d) hdiv).trans he'))
  · intro z hz
    obtain ⟨⟨m, d⟩, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hm, hd⟩ := mem_sigma.mp hm
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hm' := (mem_Icc.mp hm).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.divisor_le hd).trans hm'⟩, mem_Icc.mpr ⟨
        Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd),
        (Nat.div_le_self _ _).trans hm'⟩⟩
  · rintro ⟨m, d⟩ hm
    obtain ⟨_, hd⟩ := mem_sigma.mp hm
    have h := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    change (m : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹
    rw [← mul_inv, mul_comm (d : ℝ), ← Nat.cast_mul, h]
  · intros
    positivity

private theorem shifted_reciprocal_sum_le (N : ℕ) :
    (∑ p ∈ Icc 1 N, ((p + 1).divisors.card : ℝ) * (p : ℝ)⁻¹) ≤
      2 * (harmonic (N + 1) : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ p ∈ Icc 1 N, 2 * (((p + 1).divisors.card : ℝ) * ((p + 1 : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro p hp
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      rw [mul_left_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      push_cast
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ 2 * ∑ m ∈ Icc 1 (N + 1), (m.divisors.card : ℝ) * (m : ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_le_sum_of_injOn (· + 1)
      · intro a _ b _ h
        exact Nat.add_right_cancel h
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        obtain ⟨_, ha⟩ := mem_Icc.mp ha
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intros
        rfl
      · intros
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (divisor_reciprocal_sum_le _) (by norm_num)

private noncomputable def largeShift (N : ℕ) (L : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun p => L ^ 12 < ((p + 1).divisors.card : ℝ))

private theorem mem_largeShift {N p : ℕ} {L : ℝ} :
    p ∈ largeShift N L ↔ p ∈ Icc 1 N ∧ L ^ 12 < ((p + 1).divisors.card : ℝ) := by
  classical
  exact mem_filter

private theorem card_shift_multiples_le {x : ℝ} (hx : 10 ≤ x) (hL : 1 ≤ log x) :
    (((largeShift ⌊x⌋₊ (log x)).biUnion (multiples x)).card : ℝ) ≤
      18 * x / log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  let N := ⌊x⌋₊
  let S := largeShift N (log x)
  have hH : (harmonic (N + 1) : ℝ) ≤ 3 * log x := by
    have hlog : log (N + 1 : ℕ) ≤ log x + 1 := calc
      _ ≤ log (2 * x) := by
        apply log_le_log (by positivity)
        push_cast
        dsimp [N]
        linarith [Nat.floor_le hx0.le]
      _ ≤ _ := by
        rw [log_mul (by norm_num) hx0.ne']
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [harmonic_le_one_add_log (N + 1)]
  have hsum : (∑ p ∈ S, (p : ℝ)⁻¹) * log x ^ 12 ≤ 18 * log x ^ 2 := calc
    _ ≤ ∑ p ∈ S, ((p + 1).divisors.card : ℝ) * (p : ℝ)⁻¹ := by
      rw [sum_mul]
      exact sum_le_sum fun p hp => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (mem_largeShift.mp hp).2.le (by positivity)
    _ ≤ ∑ p ∈ Icc 1 N, ((p + 1).divisors.card : ℝ) * (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_largeShift.mp hp).1)
        (fun _ _ _ => by positivity)
    _ ≤ 2 * (harmonic (N + 1) : ℝ) ^ 2 := shifted_reciprocal_sum_le N
    _ ≤ 2 * (3 * log x) ^ 2 := by
      gcongr
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact sum_nonneg fun _ _ => by positivity
    _ = _ := by ring
  have hpow : log x ^ 4 ≤ log x ^ 12 :=
    pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ x * ∑ p ∈ S, (p : ℝ)⁻¹ :=
      card_union_multiples_le hx0.le S id (fun _ hp => (mem_Icc.mp (mem_largeShift.mp hp).1).1)
    _ ≤ x * (18 * log x ^ 2 / log x ^ 12) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hsum) hx0.le
    _ ≤ x * (18 * log x ^ 2 / log x ^ 4) := by gcongr
    _ = _ := by field_simp

private theorem eventually_log_bound :
    ∀ᶠ x : ℝ in atTop, 1 ≤ log x ∧ 120 * log (log x) ^ 2 ≤ sqrt (log x) := by
  have ht := tendsto_log_atTop
  have hsmall := ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).comp_tendsto ht).bound
    (show (0 : ℝ) < 1 / 12 by norm_num)
  filter_upwards [ht.eventually_ge_atTop 1, hsmall] with x hx h
  refine ⟨hx, ?_⟩
  have hx0 : 0 < log x := by linarith
  have hlog := log_nonneg hx
  have hpow : 0 ≤ log x ^ (1 / 4 : ℝ) := by positivity
  change ‖log (log x)‖ ≤ (1 / 12 : ℝ) * ‖log x ^ (1 / 4 : ℝ)‖ at h
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at h
  have hs := pow_le_pow_left₀ hlog h 2
  have heq : (log x ^ (1 / 4 : ℝ)) ^ 2 = sqrt (log x) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx0.le]
    norm_num
  nlinarith [sq_nonneg (log (log x))]

private theorem local_divisor_card_le {x : ℝ} {n p : ℕ}
    (hn : n ∈ Icc 1 ⌊x⌋₊) (hp : p ∈ n.primeFactors)
    (hsq : n ∉ (Ico ⌊log x ^ 2⌋₊ ⌊x⌋₊).biUnion (fun j => multiples x ((j + 1) ^ 2)))
    (hshift : n ∉ (largeShift ⌊x⌋₊ (log x)).biUnion (multiples x)) :
    ((sigma 1 (p ^ n.factorization p)).divisors.card : ℝ) ≤ log x ^ 12 := by
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  let a := n.factorization p
  have ha : 0 < a := hpp.factorization_pos_of_dvd hn0.ne' hpd
  by_cases h : a = 1
  · have heq : sigma 1 (p ^ a) = p + 1 := by
      rw [h, sigma_one_apply_prime_pow hpp]
      simp [Finset.sum_range_succ, add_comm]
    change ((sigma 1 (p ^ a)).divisors.card : ℝ) ≤ _
    rw [heq]
    by_contra! hh
    exact hshift (mem_biUnion.mpr ⟨p, mem_largeShift.mpr
      ⟨mem_Icc.mpr ⟨hpp.one_le, (Nat.le_of_dvd hn0 hpd).trans (mem_Icc.mp hn).2⟩, hh⟩,
      mem_filter.mpr ⟨hn, hpd⟩⟩)
  · let d := p ^ (a / 2)
    have hdpos : 0 < d := pow_pos hpp.pos _
    have hd₂ : d ^ 2 ∣ n := by
      dsimp [d]
      rw [← pow_mul]
      exact (hpp.pow_dvd_iff_le_factorization hn0.ne').mpr (by change a / 2 * 2 ≤ a; omega)
    have hdvd : d ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd₂
    have hdle : d ≤ ⌊log x ^ 2⌋₊ := by
      by_contra! hd
      have hindex : d - 1 ∈ Ico ⌊log x ^ 2⌋₊ ⌊x⌋₊ :=
        mem_Ico.mpr ⟨by omega, by have := (Nat.le_of_dvd hn0 hdvd).trans (mem_Icc.mp hn).2; omega⟩
      exact hsq (mem_biUnion.mpr ⟨d - 1, hindex, mem_filter.mpr ⟨hn, by
        simpa only [Nat.sub_add_cancel hdpos] using hd₂⟩⟩)
    have hdle' := (Nat.le_floor_iff (sq_nonneg (log x))).mp hdle
    have hpa : p ^ a ≤ d ^ 3 := by
      dsimp [d]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hpp.pos (by omega)
    change ((sigma 1 (p ^ a)).divisors.card : ℝ) ≤ _
    calc
      _ ≤ ((p ^ a : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (Nat.card_divisors_le_self _).trans (sigma_le_pow_succ 1 (p ^ a))
      _ ≤ ((d : ℝ) ^ 3) ^ 2 := by
        gcongr
        exact_mod_cast hpa
      _ ≤ ((log x ^ 2) ^ 3) ^ 2 := by gcongr
      _ = _ := by ring

private theorem divisor_card_le_of_mem_compl {x : ℝ} {n : ℕ}
    (hn : n ∈ Icc 1 ⌊x⌋₊) (hL : 1 ≤ log x)
    (hlog : 120 * log (log x) ^ 2 ≤ sqrt (log x))
    (hΩ : (cardFactors n : ℝ) < 10 * log (log x))
    (hsq : n ∉ (Ico ⌊log x ^ 2⌋₊ ⌊x⌋₊).biUnion (fun j => multiples x ((j + 1) ^ 2)))
    (hshift : n ∉ (largeShift ⌊x⌋₊ (log x)).biUnion (multiples x)) :
    ((sigma 1 n).divisors.card : ℝ) ≤ exp (sqrt (log x)) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  have hsigma : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hcard : n.primeFactors.card ≤ cardFactors n :=
    List.toFinset_card_le (l := n.primeFactorsList)
  have hcard' : (n.primeFactors.card : ℝ) ≤ cardFactors n := by exact_mod_cast hcard
  have hll : 0 ≤ log (log x) := log_nonneg hL
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((sigma 1 (p ^ n.factorization p)).divisors.card : ℝ) := by
      rw [hsigma, ← Nat.cast_prod]
      exact Nat.cast_le.mpr (divisor_card_prod_le (fun p hp =>
        (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'))
    _ ≤ (log x ^ 12) ^ n.primeFactors.card :=
      calc
        _ ≤ ∏ _p ∈ n.primeFactors, log x ^ 12 :=
          prod_le_prod₀ (fun _ _ => by positivity) (fun _ hp =>
            local_divisor_card_le hn hp hsq hshift)
        _ = _ := prod_const _
    _ = exp ((n.primeFactors.card : ℝ) * (12 * log (log x))) := by
      have he : log (log x ^ 12) = 12 * log (log x) := log_pow (log x) 12
      rw [← he, exp_nat_mul, exp_log (by positivity)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      calc
        _ ≤ (10 * log (log x)) * (12 * log (log x)) :=
          mul_le_mul_of_nonneg_right (hcard'.trans hΩ.le) (mul_nonneg (by norm_num) hll)
        _ = 120 * log (log x) ^ 2 := by ring
        _ ≤ _ := hlog

private theorem eventually_card_bound :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ((Icc 1 ⌊x⌋₊).filter (fun n =>
        exp (sqrt (log x)) < ((sigma 1 n).divisors.card : ℝ))).card ≤ C * x / log x ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := card_cardFactors_ge_ten_log_log_le
  refine ⟨C + 20, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ), eventually_log_bound] with x hx h
  obtain ⟨hL, hlog⟩ := h
  let A := (Icc 1 ⌊x⌋₊).filter (fun n => 10 * log (log x) ≤ (cardFactors n : ℝ))
  let B := (Ico ⌊log x ^ 2⌋₊ ⌊x⌋₊).biUnion (fun j => multiples x ((j + 1) ^ 2))
  let D := (largeShift ⌊x⌋₊ (log x)).biUnion (multiples x)
  have hsub : (Icc 1 ⌊x⌋₊).filter (fun n =>
      exp (sqrt (log x)) < ((sigma 1 n).divisors.card : ℝ)) ⊆ A ∪ B ∪ D := by
    intro n hn
    obtain ⟨hn, hgt⟩ := mem_filter.mp hn
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have hΩ : (cardFactors n : ℝ) < 10 * log (log x) := by
      by_contra! hΩ
      exact hnot.1.1 (mem_filter.mpr ⟨hn, hΩ⟩)
    exact hgt.not_ge (divisor_card_le_of_mem_compl hn hL hlog hΩ hnot.1.2 hnot.2)
  calc
    _ ≤ ((A ∪ B ∪ D).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (A.card : ℝ) + B.card + D.card := by
      exact_mod_cast (card_union_le (A ∪ B) D).trans
        (Nat.add_le_add_right (card_union_le A B) _)
    _ ≤ C * x / log x ^ 2 + 2 * x / log x ^ 2 + 18 * x / log x ^ 2 :=
      add_le_add (add_le_add (hC x hx) (card_square_multiples_le (by linarith) hL))
        (card_shift_multiples_le hx hL)
    _ = _ := by ring

end Helpers

/-- **Integers whose sum of divisors has many divisors.** Let $\sigma(n)$ be the sum of the
positive divisors of $n$ and $\tau(m)$ the number of positive divisors of $m$. There is a constant
$C$ such that for every real $x \ge 10$, the number of integers $1 \le n \le x$ with
$\tau(\sigma(n)) > \exp(\sqrt{\log x})$ is at most $C x / (\log x)^2$.

Source: Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrence
Sequences*, Fibonacci Quarterly 62 (2024), Article 62-4/luca09162024rev2,
Lemma 4 (`fq-2024-luca09162024rev2-lem-4`). -/
public theorem card_divisors_sigma_gt_exp_sqrt_log_le :
    ∃ C : ℝ, ∀ x : ℝ, 10 ≤ x →
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
          Real.exp (Real.sqrt (Real.log x)) <
            ((Nat.divisors (ArithmeticFunction.sigma 1 n)).card : ℝ))).card ≤
        C * x / Real.log x ^ 2
    := by
  classical
  obtain ⟨C, hC⟩ := eventually_card_bound
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hC
  let X := max 10 Y
  refine ⟨max C (Real.log X ^ 2), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hX : X ≤ x
  · exact (hY x ((le_max_right _ _).trans hX)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le)
        (sq_nonneg _))
  · have hlX := Real.log_le_log hx0 (le_of_not_ge hX)
    calc
      _ ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ x := card_interval_le hx0.le
      _ ≤ max C (Real.log X ^ 2) * x / Real.log x ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
        rw [mul_comm x]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ hl.le hlX 2).trans (le_max_right _ _)) hx0.le

end

end MetaMathlibExt
