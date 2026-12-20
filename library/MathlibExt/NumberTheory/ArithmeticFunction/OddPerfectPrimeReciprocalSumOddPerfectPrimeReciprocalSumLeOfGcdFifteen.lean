/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.EulerPrime
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndex

/-!
# Prime reciprocal sums of odd perfect numbers

This module proves the four upper bounds distinguished by the gcd with fifteen.
The proof writes perfection as a sum of logarithms of prime-power abundancy indices,
uses Euler's form to bound their reciprocal deficits, and accounts for prime divisors
forced by small prime-power divisor sums. Rational logarithm estimates certify the
numerical constants.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59
(arXiv:2402.14234v5), Proposition 1, Table 1.
-/

namespace MetaMathlibExt

private noncomputable def component (p k : ℕ) : ℝ := (p ^ k).abundancyIndex

private lemma component_pos (p k : ℕ) (hp : p.Prime) : 0 < component p k := by
  have h := Nat.one_le_abundancyIndex (pow_pos hp.pos k)
  have h' : (1 : ℝ) ≤ component p k := by
    unfold component
    exact_mod_cast h
  linarith

private lemma component_mono (p a b : ℕ) (hp : p.Prime) (h : a ≤ b) :
    component p a ≤ component p b := by
  unfold component
  exact_mod_cast Nat.abundancyIndex_le_of_dvd (pow_ne_zero b hp.ne_zero) (pow_dvd_pow p h)

private lemma component_one (p : ℕ) (hp : p.Prime) :
    component p 1 = 1 + 1 / (p : ℝ) := by
  rw [component, Nat.abundancyIndex_prime_pow_eq p 1 hp]
  push_cast
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp
  ring

private lemma component_two (p : ℕ) (hp : p.Prime) :
    component p 2 = 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
  have h := Nat.abundancyIndex_prime_pow_succ hp 1
  have h' : component p 2 = component p 1 + 1 / (p : ℝ) ^ 2 := by
    simpa only [component, Nat.reduceAdd, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_pow, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) h
  rw [h', component_one p hp]

private lemma sum_log_component (n : ℕ) (hperf : n.Perfect) :
    ∑ p ∈ n.primeFactors, Real.log (component p (n.factorization p)) = Real.log 2 := by
  have hc : (n.primeFactors : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime fun p => p ^ n.factorization p) := by
    intro p hp q hq hpq
    exact Nat.pairwise_coprime_pow_primeFactors_factorization
      (i := Subtype.mk p hp) (j := Subtype.mk q hq)
      (fun h => hpq (congrArg Subtype.val h))
  have hprod := Nat.abundancyIndex_prod n.primeFactors
    (fun p => p ^ n.factorization p) hc
  rw [← Nat.prod_primeFactors_pow_factorization hperf.2.ne'] at hprod
  have hidx : n.abundancyIndex = 2 := by
    rw [Nat.abundancyIndex, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
    push_cast
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hperf.2.ne')
  have hprod' : ∏ p ∈ n.primeFactors, component p (n.factorization p) = 2 := by
    rw [hidx] at hprod
    unfold component
    exact_mod_cast hprod.symm
  rw [← Real.log_prod (fun p hp =>
    (component_pos p _ (Nat.prime_of_mem_primeFactors hp)).ne'), hprod']

private lemma log_quadratic_margin (x : ℝ) (h0 : 0 ≤ x) (h3 : x ≤ 1 / 3) :
    x + x ^ 2 / 4 ≤ Real.log (1 + x + x ^ 2) := by
  have hlog := Real.le_log_one_add_of_nonneg (show 0 ≤ x + x ^ 2 by positivity)
  rw [← add_assoc] at hlog
  refine le_trans ?_ hlog
  apply (le_div_iff₀ (by positivity : 0 < x + x ^ 2 + 2)).mpr
  have hxs : x ^ 2 ≤ x / 3 := by nlinarith
  have hpoly : 0 ≤ 2 - 5 * x - x ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg x) hpoly]

private lemma log_linear_deficit (x : ℝ) (h0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg h0)
  apply (le_div_iff₀ (by positivity : 0 < x + 2)).mpr
  nlinarith [mul_nonneg h0 (sq_nonneg x)]

private lemma component_log_margin (p k : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (hk : 2 ≤ k) :
    1 / (p : ℝ) + 1 / (4 * (p : ℝ) ^ 2) ≤ Real.log (component p k) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hx : (1 : ℝ) / p ≤ 1 / 3 := (div_le_div_iff₀ hp0 (by norm_num)).mpr (by linarith)
  have h := log_quadratic_margin (1 / p) (by positivity) hx
  have h' : 1 / (p : ℝ) + 1 / (4 * (p : ℝ) ^ 2) ≤ Real.log (component p 2) := by
    rw [component_two p hp]
    convert h using 1 <;> field_simp
  exact h'.trans (Real.log_le_log (component_pos p 2 hp) (component_mono p 2 k hp hk))

private lemma component_log_deficit (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    1 / (p : ℝ) - 1 / (2 * (p : ℝ) ^ 2) ≤ Real.log (component p k) := by
  have h := log_linear_deficit (1 / (p : ℝ)) (by positivity)
  have h' : 1 / (p : ℝ) - 1 / (2 * (p : ℝ) ^ 2) ≤ Real.log (component p 1) := by
    rw [component_one p hp]
    convert h using 1
    field_simp
  exact h'.trans (Real.log_le_log (component_pos p 1 hp) (component_mono p 1 k hp hk))

private lemma euler_factorizations (n q k m : ℕ) (h : EulerianForm n q k m) :
    n.factorization q = k ∧ ∀ p, p ≠ q → n.factorization p = 2 * m.factorization p := by
  obtain ⟨hperf, hodd, hq, hn, hq4, hk4, hcop⟩ := h
  have hm0 : m.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop)
  constructor
  · rw [hn, Nat.factorization_mul_apply_of_coprime (hcop.pow k 2),
      Nat.factorization_pow_self hq, Nat.factorization_pow]
    simp [hm0]
  · intro p hpq
    rw [hn, Nat.factorization_mul_apply_of_coprime (hcop.pow k 2)]
    simp [Nat.factorization_pow, hq.factorization, hpq]

private lemma exponent_two_of_ne_euler (n q k m p : ℕ) (h : EulerianForm n q k m)
    (hp : p ∈ n.primeFactors) (hpq : p ≠ q) : 2 ≤ n.factorization p := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    h.1.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have heq := (euler_factorizations n q k m h).2 p hpq
  omega

private lemma prime_factor_three (n p : ℕ) (hodd : Odd n) (hp : p ∈ n.primeFactors) :
    3 ≤ p := by
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hne : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  omega

private lemma euler_companion (n q m : ℕ) (h : EulerianForm n q 1 m) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ 2 * r ≤ q + 1 := by
  have hq := EulerianForm_prime h
  have hq4 := EulerianForm_mod4_q h
  have hq2 := hq.two_le
  have hq5 : 5 ≤ q := by omega
  have hn := EulerianForm_eq h
  have hcop := EulerianForm_coprime h
  have hsigma : (q + 1) * (ArithmeticFunction.sigma 1) (m ^ 2) = 2 * n := by
    have heq : (ArithmeticFunction.sigma 1) (q ^ 1 * m ^ 2) =
        (ArithmeticFunction.sigma 1) (q ^ 1) * (ArithmeticFunction.sigma 1) (m ^ 2) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 1 2)
    rw [← hn, ArithmeticFunction.sigma_one_apply_prime_pow hq] at heq
    simpa [ArithmeticFunction.sigma_one_apply, Finset.sum_range_succ,
      (Nat.perfect_iff_sum_divisors_eq_two_mul h.1.2).mp h.1, add_comm] using heq.symm
  let t := (q + 1) / 2
  have ht2 : 2 * t = q + 1 := by dsimp [t]; omega
  have htdvd : t ∣ n := by
    have h : 2 * t ∣ 2 * n := by rw [ht2, ← hsigma]; exact dvd_mul_right _ _
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h
  have ht3 : 3 ≤ t := by omega
  have hrprime : t.minFac.Prime := Nat.minFac_prime (by omega)
  have hrmem : t.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hrprime, (Nat.minFac_dvd t).trans htdvd, h.1.2.ne'⟩
  have hrle : t.minFac ≤ t := Nat.minFac_le (by omega)
  exact ⟨t.minFac, hrmem, by omega, by omega⟩

private lemma reciprocal_sum_le_log_two (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ Real.log 2 := by
  obtain ⟨q, k, m, hq, hn, hq4, hk4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have hform : EulerianForm n q k m := ⟨hperf, hodd, hq, hn, hq4, hk4, hcop⟩
  have hk1 : 1 ≤ k := by have hk4' : k % 4 = 1 := hk4; omega
  have hqmem : q ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hq, ?_, hperf.2.ne'⟩
    rw [hn]
    exact (dvd_pow_self q (by omega : k ≠ 0)).trans (dvd_mul_right _ _)
  have hsum := sum_log_component n hperf
  by_cases hk : k = 1
  · subst k
    obtain ⟨r, hrmem, hrq, hrel⟩ := euler_companion n q m hform
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_factor_three n q hodd hqmem
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast prime_factor_three n r hodd hrmem
    have hrel' : 2 * (r : ℝ) ≤ q + 1 := by exact_mod_cast hrel
    have hcomp : 1 / (2 * (q : ℝ) ^ 2) ≤ 1 / (4 * (r : ℝ) ^ 2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg ((q : ℝ) + 1 - 2 * r)]
    have hle : ∑ p ∈ n.primeFactors,
        ((1 : ℝ) / p + (if p = r then 1 / (4 * (r : ℝ) ^ 2) else 0) -
          (if p = q then 1 / (2 * (q : ℝ) ^ 2) else 0)) ≤
        ∑ p ∈ n.primeFactors, Real.log (component p (n.factorization p)) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpq : p = q
      · subst p
        simpa [hrq.symm, (euler_factorizations n q 1 m hform).1] using
          component_log_deficit q 1 hq (by omega)
      · have hl := component_log_margin p (n.factorization p)
          (Nat.prime_of_mem_primeFactors hp) (prime_factor_three n p hodd hp)
          (exponent_two_of_ne_euler n q 1 m p hform hp hpq)
        by_cases hpr : p = r
        · subst p
          simpa [hrq] using hl
        · simp only [hpr, hpq, ite_false, add_zero, sub_zero]
          exact (le_add_of_nonneg_right (by positivity)).trans hl
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hle
    simp only [Finset.sum_ite_eq', hrmem, hqmem, ite_true] at hle
    linarith
  · have hk2 : 2 ≤ k := by omega
    rw [← hsum]
    apply Finset.sum_le_sum
    intro p hp
    have hk2' : 2 ≤ n.factorization p := by
      by_cases hpq : p = q
      · subst p; rwa [(euler_factorizations n q k m hform).1]
      · exact exponent_two_of_ne_euler n q k m p hform hp hpq
    exact (le_add_of_nonneg_right (by positivity)).trans
      (component_log_margin p _ (Nat.prime_of_mem_primeFactors hp)
        (prime_factor_three n p hodd hp) hk2')

private lemma euler_mem (n q k m : ℕ) (h : EulerianForm n q k m) :
    q ∈ n.primeFactors := by
  have hk := EulerianForm_mod4_k h
  apply Nat.mem_primeFactors.mpr
  refine ⟨EulerianForm_prime h, ?_, h.1.2.ne'⟩
  rw [EulerianForm_eq h]
  exact (dvd_pow_self q (by omega : k ≠ 0)).trans (dvd_mul_right _ _)

private lemma selected_bound (n q k m : ℕ) (h : EulerianForm n q k m)
    (s : Finset ℕ) (w : ℕ → ℝ) (hs : s ⊆ n.primeFactors)
    (hw : ∀ p ∈ s, w p ≤ Real.log (component p (n.factorization p)) - 1 / p)
    (d : ℝ) (hd0 : 0 ≤ d) (hd : -d ≤ Real.log (component q (n.factorization q)) - 1 / q) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ Real.log 2 - ∑ p ∈ s, w p + d := by
  have hle : ∑ p ∈ n.primeFactors,
      ((if p ∈ s then w p else 0) - (if p = q then d else 0)) ≤
      ∑ p ∈ n.primeFactors, (Real.log (component p (n.factorization p)) - 1 / p) := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases hpq : p = q
    · subst p
      by_cases hqs : q ∈ s
      · have hwq := hw q hqs
        simp only [hqs, ite_true]
        linarith
      · simpa [hqs] using hd
    · simp only [hpq, ite_false, sub_zero]
      by_cases hps : p ∈ s
      · simpa only [hps, ite_true] using hw p hps
      · simp only [hps, ite_false]
        have hmargin := component_log_margin p (n.factorization p)
          (Nat.prime_of_mem_primeFactors hp) (prime_factor_three n p (EulerianForm_odd h) hp)
          (exponent_two_of_ne_euler n q k m p h hp hpq)
        linarith [show (0 : ℝ) ≤ 1 / (4 * (p : ℝ) ^ 2) by positivity]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_log_component n h.1] at hle
  have hfilter : ∑ p ∈ n.primeFactors, (if p ∈ s then w p else 0) = ∑ p ∈ s, w p := by
    rw [← Finset.sum_filter]
    congr 1
    exact Finset.filter_mem_eq_inter (s := n.primeFactors) (t := s) |>.trans
      (Finset.inter_eq_right.mpr hs)
  rw [hfilter] at hle
  simp only [Finset.sum_ite_eq', euler_mem n q k m h, ite_true] at hle
  linarith

private lemma sigma_component_dvd (n p : ℕ) (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (ArithmeticFunction.sigma 1) (p ^ n.factorization p) ∣ (ArithmeticFunction.sigma 1) n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simpa only [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
    mul_one]
    using Finset.dvd_prod_of_mem (fun q =>
      ∑ i ∈ Finset.range (n.factorization q + 1), q ^ (i * 1)) hp

private lemma thirteen_mem_of_three_exponent_two (n : ℕ) (hperf : n.Perfect)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 = 2) : 13 ∈ n.primeFactors := by
  have h := sigma_component_dvd n 3 hperf.2.ne' h3
  rw [he, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf] at h
  norm_num [Finset.sum_range_succ] at h
  have h13 : Nat.Prime 13 := by decide
  exact Nat.mem_primeFactors.mpr ⟨h13,
    (h13.dvd_mul.mp h).resolve_left (by decide), hperf.2.ne'⟩

private lemma log_numerics :
    (0.367724779 : ℝ) ≤ Real.log (13 / 9) ∧
    (0.079587436 : ℝ) ≤ Real.log (183 / 169) ∧
    (0.182321555 : ℝ) ≤ Real.log (6 / 5) ∧
    (0.400 : ℝ) ≤ Real.log (121 / 81) ∧
    (0.2151113 : ℝ) ≤ Real.log (31 / 25) ∧
    (0.03274 : ℝ) ≤ Real.log (993 / 961) ∧
    (0.08004 : ℝ) ≤ Real.log (30941 / 28561) := by
  constructor
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(4 / 9)) (by norm_num) 27
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]
  constructor
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(14 / 169)) (by norm_num) 9
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]
  constructor
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(1 / 5)) (by norm_num) 14
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]
  constructor
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(40 / 81)) (by norm_num) 14
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]
  constructor
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(6 / 25)) (by norm_num) 14
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]
  constructor
  · have h := Real.le_log_one_add_of_nonneg (x := 32 / 961) (by norm_num)
    norm_num at h
    linarith
  · have h := Real.abs_log_sub_add_sum_range_le (x := -(2380 / 28561)) (by norm_num) 9
    norm_num [Finset.sum_range_succ] at h
    linarith [(abs_le.mp h).1]

private lemma component_formula (p a : ℕ) (hp : p.Prime) :
    component p a = (p : ℝ) / (p - 1) * (1 - 1 / (p : ℝ) ^ (a + 1)) := by
  simp only [component, Nat.abundancyIndex_prime_pow_eq p a hp]
  push_cast
  rfl

private lemma log_component_small :
    (0.367724779 : ℝ) ≤ Real.log (component 3 2) ∧
    (0.079587436 : ℝ) ≤ Real.log (component 13 2) ∧
    (0.182321555 : ℝ) ≤ Real.log (component 5 1) ∧
    (0.4 : ℝ) ≤ Real.log (component 3 4) ∧
    (0.2151113 : ℝ) ≤ Real.log (component 5 2) ∧
    (0.03274 : ℝ) ≤ Real.log (component 31 2) ∧
    (0.08004 : ℝ) ≤ Real.log (component 13 4) := by
  rcases log_numerics with ⟨h3, h13, h5, h34, h52, h31, h134⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h3 using 1; norm_num [component_formula 3 2 (by decide)]
  · convert h13 using 1; norm_num [component_formula 13 2 (by decide)]
  · convert h5 using 1; norm_num [component_formula 5 1 (by decide)]
  · convert h34 using 1 <;> norm_num [component_formula 3 4 (by decide)]
  · convert h52 using 1; norm_num [component_formula 5 2 (by decide)]
  · convert h31 using 1; norm_num [component_formula 31 2 (by decide)]
  · convert h134 using 1; norm_num [component_formula 13 4 (by decide)]

private lemma gap_of_lower (p a k : ℕ) (hp : p.Prime) (hak : a ≤ k)
    (v : ℝ) (hv : v ≤ Real.log (component p a)) :
    v - 1 / (p : ℝ) ≤ Real.log (component p k) - 1 / p := by
  exact sub_le_sub_right (hv.trans
    (Real.log_le_log (component_pos p a hp) (component_mono p a k hp hak))) _

private lemma gap_nonneg (p k : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hk : 2 ≤ k) :
    0 ≤ Real.log (component p k) - 1 / p := by
  have h := component_log_margin p k hp h3 hk
  linarith [show (0 : ℝ) ≤ 1 / (4 * (p : ℝ) ^ 2) by positivity]

private lemma deficit_of_lower_prime (p k l : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hl : 0 < l) (hlp : l ≤ p) :
    -(1 / (2 * (l : ℝ) ^ 2)) ≤ Real.log (component p k) - 1 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlp' : (l : ℝ) ≤ p := by exact_mod_cast hlp
  have hdiv : 1 / (2 * (p : ℝ) ^ 2) ≤ 1 / (2 * (l : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  linarith [component_log_deficit p k hp hk]

private lemma bound_one (n q k m a : ℕ) (h : EulerianForm n q k m)
    (ha : a ∈ n.primeFactors) (v d : ℝ)
    (hv : v ≤ Real.log (component a (n.factorization a)) - 1 / a)
    (hd0 : 0 ≤ d) (hd : -d ≤ Real.log (component q (n.factorization q)) - 1 / q) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ Real.log 2 - v + d := by
  have hbound := selected_bound n q k m h {a} (fun _ => v)
    (by simpa using ha) (by simpa using hv) d hd0 hd
  simpa using hbound

private lemma bound_pair (n q k m a b : ℕ) (h : EulerianForm n q k m)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hab : a ≠ b) (u v d : ℝ)
    (hu : u ≤ Real.log (component a (n.factorization a)) - 1 / a)
    (hv : v ≤ Real.log (component b (n.factorization b)) - 1 / b)
    (hd0 : 0 ≤ d) (hd : -d ≤ Real.log (component q (n.factorization q)) - 1 / q) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ Real.log 2 - (u + v) + d := by
  have hbound := selected_bound n q k m h {a, b} (fun p => if p = a then u else v)
    (by simp [Finset.insert_subset_iff, ha, hb]) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simpa using hu
      · simpa [hab.symm] using hv) d hd0 hd
  simpa [hab, hab.symm] using hbound

private lemma euler_deficit (n q k m : ℕ) (h : EulerianForm n q k m) :
    -(1 / 5 - 0.182321555 : ℝ) ≤
      Real.log (component q (n.factorization q)) - 1 / q := by
  have hq := EulerianForm_prime h
  have hq4 := EulerianForm_mod4_q h
  have hk4 := EulerianForm_mod4_k h
  have hq2 := hq.two_le
  rw [(euler_factorizations n q k m h).1]
  have hk1 : 1 ≤ k := by omega
  by_cases hq5 : q = 5
  · subst q
    simpa only [Nat.cast_ofNat, neg_sub] using
      gap_of_lower 5 1 k (by decide) hk1 _ log_component_small.2.2.1
  · have hq9 : 9 ≤ q := by omega
    have hd := deficit_of_lower_prime q k 9 hq hk1 (by omega) hq9
    norm_num at hd ⊢
    linarith

private lemma reciprocal_sum_le_gcd_fifteen (n : ℕ) (hodd : Odd n) (hperf : n.Perfect)
    (hgcd : Nat.gcd 15 n = 15) : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.673770 := by
  have h3dvd : 3 ∣ n := (by decide : 3 ∣ 15).trans (hgcd ▸ Nat.gcd_dvd_right 15 n)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hperf.2.ne'⟩
  obtain ⟨q, k, m, hq, hn, hq4, hk4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have h : EulerianForm n q k m := ⟨hperf, hodd, hq, hn, hq4, hk4, hcop⟩
  have hq3 : q ≠ 3 := by intro heq; subst q; norm_num [Nat.ModEq] at hq4
  have he2 := exponent_two_of_ne_euler n q k m 3 h h3 hq3.symm
  have hg3 := gap_of_lower 3 2 (n.factorization 3) (by decide) he2 _ log_component_small.1
  have hdef := euler_deficit n q k m h
  by_cases hq5 : q = 5
  · subst q
    by_cases he : n.factorization 3 = 2
    · have h13 := thirteen_mem_of_three_exponent_two n hperf h3 he
      have he13 := exponent_two_of_ne_euler n 5 k m 13 h h13 (by omega)
      have hg13 := gap_of_lower 13 2 (n.factorization 13) (by decide) he13 _
        log_component_small.2.1
      have hb := bound_pair n 5 k m 3 13 h h3 h13 (by omega) _ _
        (1 / 5 - 0.182321555) hg3 hg13 (by norm_num) hdef
      linarith [Real.log_two_lt_d9]
    · have he4 : 4 ≤ n.factorization 3 := by
        have heq := (euler_factorizations n 5 k m h).2 3 (by omega)
        omega
      have hg34 := gap_of_lower 3 4 (n.factorization 3) (by decide) he4 _
        log_component_small.2.2.2.1
      have hb := bound_one n 5 k m 3 h h3 _ (1 / 5 - 0.182321555)
        hg34 (by norm_num) hdef
      linarith [Real.log_two_lt_d9]
  · have hq2 := hq.two_le
    have hq4' : q % 4 = 1 := hq4
    have hq9 : 9 ≤ q := by omega
    have hk4' : k % 4 = 1 := hk4
    have hd := deficit_of_lower_prime q k 9 hq (by omega) (by omega) hq9
    rw [← (euler_factorizations n q k m h).1] at hd
    have hb := bound_one n q k m 3 h h3 _ (1 / (2 * (9 : ℝ) ^ 2))
      hg3 (by norm_num) hd
    linarith [Real.log_two_lt_d9]

private lemma sigma_pair_dvd (n a b : ℕ) (hn : n ≠ 0)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hab : a ≠ b) :
    (ArithmeticFunction.sigma 1) (a ^ n.factorization a) *
      (ArithmeticFunction.sigma 1) (b ^ n.factorization b) ∣ (ArithmeticFunction.sigma 1) n := by
  have hprod : (∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1) (p ^ n.factorization p)) =
      (ArithmeticFunction.sigma 1) n := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
      mul_one]
  have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff, ha, hb]
  have hdiv := Finset.prod_dvd_prod_of_subset {a, b} n.primeFactors (f := fun p =>
    (ArithmeticFunction.sigma 1) (p ^ n.factorization p)) hsub
  rw [hprod] at hdiv
  simpa [hab] using hdiv

private lemma euler_succ_dvd (n q m : ℕ) (h : EulerianForm n q 1 m) : q + 1 ∣ 2 * n := by
  have hd := sigma_component_dvd n q h.1.2.ne' (euler_mem n q 1 m h)
  rw [(euler_factorizations n q 1 m h).1,
    ArithmeticFunction.sigma_one_apply_prime_pow (EulerianForm_prime h),
    ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul h.1.2).mp h.1] at hd
  simpa [Finset.sum_range_succ, add_comm] using hd

private lemma prime_mem_of_euler_succ (n q m r : ℕ) (h : EulerianForm n q 1 m)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrdiv : r ∣ q + 1) : r ∈ n.primeFactors := by
  have hd := hrdiv.trans (euler_succ_dvd n q m h)
  have hrnot : ¬r ∣ 2 := by
    intro hd2
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2)
  exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp hd).resolve_left hrnot, h.1.2.ne'⟩

private lemma thirteen_exponent_four (n m : ℕ) (h : EulerianForm n 17 1 m)
    (h3 : n.factorization 3 = 2) (h13 : 13 ∈ n.primeFactors) : 4 ≤ n.factorization 13 := by
  have he2 := exponent_two_of_ne_euler n 17 1 m 13 h h13 (by omega)
  have heq := (euler_factorizations n 17 1 m h).2 13 (by omega)
  by_contra! he4
  have h132 : n.factorization 13 = 2 := by omega
  have hd := sigma_pair_dvd n 17 13 h.1.2.ne' (euler_mem n 17 1 m h) h13 (by omega)
  rw [(euler_factorizations n 17 1 m h).1, h132,
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul h.1.2).mp h.1] at hd
  norm_num [Finset.sum_range_succ] at hd
  have h27 : 27 ∣ n := (by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left
    ((by decide : 27 ∣ 3294).trans hd)
  have hnot := Nat.pow_succ_factorization_not_dvd h.1.2.ne' (by decide : Nat.Prime 3)
  rw [h3] at hnot
  exact hnot h27

private lemma log_component_seventeen : (0.057158413 : ℝ) ≤ Real.log (component 17 1) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -(1 / 17)) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at h
  have heq : component 17 1 = 18 / 17 := by
    norm_num [component_formula 17 1 (by decide)]
  rw [heq]
  linarith [(abs_le.mp h).1]

private lemma reciprocal_sum_le_gcd_three (n : ℕ) (hodd : Odd n) (hperf : n.Perfect)
    (hgcd : Nat.gcd 15 n = 3) : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.657304 := by
  have h3dvd : 3 ∣ n := hgcd ▸ Nat.gcd_dvd_right 15 n
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hperf.2.ne'⟩
  have h5not : ¬5 ∣ n := by
    intro hd
    have h := Nat.dvd_gcd (by decide : 5 ∣ 15) hd
    rw [hgcd] at h
    norm_num at h
  obtain ⟨q, k, m, hq, hn, hq4, hk4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have h : EulerianForm n q k m := ⟨hperf, hodd, hq, hn, hq4, hk4, hcop⟩
  have hq3 : q ≠ 3 := by intro heq; subst q; norm_num [Nat.ModEq] at hq4
  have hq5 : q ≠ 5 := fun heq => h5not (heq ▸ Nat.dvd_of_mem_primeFactors (euler_mem n q k m h))
  have he2 := exponent_two_of_ne_euler n q k m 3 h h3 hq3.symm
  have hg3 := gap_of_lower 3 2 (n.factorization 3) (by decide) he2 _ log_component_small.1
  by_cases he : n.factorization 3 = 2
  · have h13 := thirteen_mem_of_three_exponent_two n hperf h3 he
    by_cases hk : k = 1
    · subst k
      have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
      have hq21 : q ≠ 21 := by rintro rfl; norm_num at hq
      have hq25 : q ≠ 25 := by rintro rfl; norm_num at hq
      have hq2 := hq.two_le
      have hq4' : q % 4 = 1 := hq4
      have hcases : q = 13 ∨ q = 17 ∨ 29 ≤ q := by omega
      rcases hcases with rfl | rfl | hq29
      · have h7 := prime_mem_of_euler_succ n 13 m 7 h (by decide) (by omega) (by decide)
        have he7 := exponent_two_of_ne_euler n 13 1 m 7 h h7 (by omega)
        have hg7 := component_log_margin 7 (n.factorization 7) (by decide) (by omega) he7
        have hg7' : 1 / (4 * (7 : ℝ) ^ 2) ≤
            Real.log (component 7 (n.factorization 7)) - 1 / 7 := by linarith
        have hd := deficit_of_lower_prime 13 (n.factorization 13) 13 (by decide)
          (by rw [(euler_factorizations n 13 1 m h).1]) (by omega) (by omega)
        have hb := bound_pair n 13 1 m 3 7 h h3 h7 (by omega) _ _
          (1 / (2 * (13 : ℝ) ^ 2)) hg3 hg7' (by norm_num) hd
        linarith [Real.log_two_lt_d9]
      · have he13 := thirteen_exponent_four n m h he h13
        have hg13 := gap_of_lower 13 4 (n.factorization 13) (by decide) he13 _
          log_component_small.2.2.2.2.2.2
        have hd := gap_of_lower 17 1 (n.factorization 17) (by decide)
          (by rw [(euler_factorizations n 17 1 m h).1]) _ log_component_seventeen
        have hd' : -(1 / 17 - 0.057158413 : ℝ) ≤
            Real.log (component 17 (n.factorization 17)) - 1 / 17 := by linarith
        have hb := bound_pair n 17 1 m 3 13 h h3 h13 (by omega) _ _
          (1 / 17 - 0.057158413) hg3 hg13 (by norm_num) hd'
        linarith [Real.log_two_lt_d9]
      · have he13 := exponent_two_of_ne_euler n q 1 m 13 h h13 (by omega)
        have hg13 := gap_of_lower 13 2 (n.factorization 13) (by decide) he13 _
          log_component_small.2.1
        have hd := deficit_of_lower_prime q (n.factorization q) 29 hq
          (by rw [(euler_factorizations n q 1 m h).1]) (by omega) hq29
        have hb := bound_pair n q 1 m 3 13 h h3 h13 (by omega) _ _
          (1 / (2 * (29 : ℝ) ^ 2)) hg3 hg13 (by norm_num) hd
        linarith [Real.log_two_lt_d9]
    · have hk4' : k % 4 = 1 := hk4
      have hk2 : 2 ≤ k := by omega
      have he13 : 2 ≤ n.factorization 13 := by
        by_cases hq13 : q = 13
        · subst q; rwa [(euler_factorizations n 13 k m h).1]
        · exact exponent_two_of_ne_euler n q k m 13 h h13 (Ne.symm hq13)
      have hg13 := gap_of_lower 13 2 (n.factorization 13) (by decide) he13 _
        log_component_small.2.1
      have hd := gap_nonneg q k hq (prime_factor_three n q hodd (euler_mem n q k m h)) hk2
      rw [← (euler_factorizations n q k m h).1] at hd
      have hb := bound_pair n q k m 3 13 h h3 h13 (by omega) _ _ 0 hg3 hg13
        (by norm_num) (by simpa only [neg_zero] using hd)
      linarith [Real.log_two_lt_d9]
  · have he4 : 4 ≤ n.factorization 3 := by
      have heq := (euler_factorizations n q k m h).2 3 hq3.symm
      omega
    have hg34 := gap_of_lower 3 4 (n.factorization 3) (by decide) he4 _
      log_component_small.2.2.2.1
    have hb := bound_one n q k m 3 h h3 _ (1 / 5 - 0.182321555)
      hg34 (by norm_num) (euler_deficit n q k m h)
    linarith [Real.log_two_lt_d9]

private lemma thirty_one_mem_of_five_exponent_two (n : ℕ) (hperf : n.Perfect)
    (h5 : 5 ∈ n.primeFactors) (he : n.factorization 5 = 2) : 31 ∈ n.primeFactors := by
  have h := sigma_component_dvd n 5 hperf.2.ne' h5
  rw [he, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf] at h
  norm_num [Finset.sum_range_succ] at h
  have h31 : Nat.Prime 31 := by decide
  exact Nat.mem_primeFactors.mpr ⟨h31,
    (h31.dvd_mul.mp h).resolve_left (by decide), hperf.2.ne'⟩

private lemma log_component_five_four : (0.22 : ℝ) ≤ Real.log (component 5 4) := by
  have h := Real.le_log_one_add_of_nonneg (x := 156 / 625) (by norm_num)
  norm_num [component_formula 5 4 (by decide)] at h ⊢
  linarith

private lemma reciprocal_sum_le_gcd_five (n : ℕ) (hodd : Odd n) (hperf : n.Perfect)
    (hgcd : Nat.gcd 15 n = 5) : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.678036 := by
  have h5dvd : 5 ∣ n := hgcd ▸ Nat.gcd_dvd_right 15 n
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5dvd, hperf.2.ne'⟩
  have h3not : ¬3 ∣ n := by
    intro hd
    have h := Nat.dvd_gcd (by decide : 3 ∣ 15) hd
    rw [hgcd] at h
    norm_num at h
  obtain ⟨q, k, m, hq, hn, hq4, hk4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have h : EulerianForm n q k m := ⟨hperf, hodd, hq, hn, hq4, hk4, hcop⟩
  by_cases hk : k = 1
  · subst k
    have hq5 : q ≠ 5 := by
      rintro rfl
      exact h3not (Nat.dvd_of_mem_primeFactors
        (prime_mem_of_euler_succ n 5 m 3 h (by decide) (by omega) (by decide)))
    have hq17 : q ≠ 17 := by
      rintro rfl
      exact h3not (Nat.dvd_of_mem_primeFactors
        (prime_mem_of_euler_succ n 17 m 3 h (by decide) (by omega) (by decide)))
    have hq29 : q ≠ 29 := by
      rintro rfl
      exact h3not (Nat.dvd_of_mem_primeFactors
        (prime_mem_of_euler_succ n 29 m 3 h (by decide) (by omega) (by decide)))
    have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
    have hq21 : q ≠ 21 := by rintro rfl; norm_num at hq
    have hq25 : q ≠ 25 := by rintro rfl; norm_num at hq
    have hq33 : q ≠ 33 := by rintro rfl; norm_num at hq
    have hq2 := hq.two_le
    have hq4' : q % 4 = 1 := hq4
    have he5 := exponent_two_of_ne_euler n q 1 m 5 h h5 (Ne.symm hq5)
    have hg5 := gap_of_lower 5 2 (n.factorization 5) (by decide) he5 _
      log_component_small.2.2.2.2.1
    have hcases : q = 13 ∨ 37 ≤ q := by omega
    rcases hcases with rfl | hq37
    · have h7 := prime_mem_of_euler_succ n 13 m 7 h (by decide) (by omega) (by decide)
      have he7 := exponent_two_of_ne_euler n 13 1 m 7 h h7 (by omega)
      have hg7 := component_log_margin 7 (n.factorization 7) (by decide) (by omega) he7
      have hg7' : 1 / (4 * (7 : ℝ) ^ 2) ≤
          Real.log (component 7 (n.factorization 7)) - 1 / 7 := by linarith
      have hd := deficit_of_lower_prime 13 (n.factorization 13) 13 (by decide)
        (by rw [(euler_factorizations n 13 1 m h).1]) (by omega) (by omega)
      have hb := bound_pair n 13 1 m 5 7 h h5 h7 (by omega) _ _
        (1 / (2 * (13 : ℝ) ^ 2)) hg5 hg7' (by norm_num) hd
      linarith [Real.log_two_lt_d9]
    · have hd := deficit_of_lower_prime q (n.factorization q) 37 hq
        (by rw [(euler_factorizations n q 1 m h).1]) (by omega) hq37
      by_cases he : n.factorization 5 = 2
      · have h31 := thirty_one_mem_of_five_exponent_two n hperf h5 he
        have he31 := exponent_two_of_ne_euler n q 1 m 31 h h31 (by omega)
        have hg31 := gap_of_lower 31 2 (n.factorization 31) (by decide) he31 _
          log_component_small.2.2.2.2.2.1
        have hb := bound_pair n q 1 m 5 31 h h5 h31 (by omega) _ _
          (1 / (2 * (37 : ℝ) ^ 2)) hg5 hg31 (by norm_num) hd
        linarith [Real.log_two_lt_d9]
      · have he4 : 4 ≤ n.factorization 5 := by
          have heq := (euler_factorizations n q 1 m h).2 5 (Ne.symm hq5)
          omega
        have hg54 := gap_of_lower 5 4 (n.factorization 5) (by decide) he4 _
          log_component_five_four
        have hb := bound_one n q 1 m 5 h h5 _ (1 / (2 * (37 : ℝ) ^ 2))
          hg54 (by norm_num) hd
        linarith [Real.log_two_lt_d9]
  · have hk4' : k % 4 = 1 := hk4
    have hk2 : 2 ≤ k := by omega
    have he5 : 2 ≤ n.factorization 5 := by
      by_cases hq5 : q = 5
      · subst q; rwa [(euler_factorizations n 5 k m h).1]
      · exact exponent_two_of_ne_euler n q k m 5 h h5 (Ne.symm hq5)
    have hg5 := gap_of_lower 5 2 (n.factorization 5) (by decide) he5 _
      log_component_small.2.2.2.2.1
    have hd := gap_nonneg q k hq (prime_factor_three n q hodd (euler_mem n q k m h)) hk2
    rw [← (euler_factorizations n q k m h).1] at hd
    have hb := bound_one n q k m 5 h h5 _ 0 hg5 (by norm_num) (by simpa only [neg_zero] using hd)
    linarith [Real.log_two_lt_d9]

@[expose] public section

/-- **Cohen–Hagis–Suryanarayana bounds on the prime reciprocal sum of an odd perfect number.**
Let $n$ be an odd perfect number and $T(n) = \sum_{p \mid n} 1/p$, the sum over the primes $p$
dividing $n$. If $\gcd(15, n) = 1$ then $T(n) \le 0.693148$; if $\gcd(15, n) = 3$ then
$T(n) \le 0.657304$; if $\gcd(15, n) = 5$ then $T(n) \le 0.678036$; and if $\gcd(15, n) = 15$
then $T(n) \le 0.673770$.

The source table also gives lower bounds, which are not stated here.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 1, Table 1 (`integers-2025-A59-prop-1`). -/
public theorem oddPerfect_primeReciprocalSum_le_of_gcd_fifteen
    (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    (Nat.gcd 15 n = 1 → ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.693148) ∧
      (Nat.gcd 15 n = 3 → ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.657304) ∧
      (Nat.gcd 15 n = 5 → ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.678036) ∧
      (Nat.gcd 15 n = 15 → ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.673770) := by
  refine ⟨?_, reciprocal_sum_le_gcd_three n hodd hperf,
    reciprocal_sum_le_gcd_five n hodd hperf, reciprocal_sum_le_gcd_fifteen n hodd hperf⟩
  intro _
  exact (reciprocal_sum_le_log_two n hodd hperf).trans Real.log_two_lt_d9.le |>.trans
    (by norm_num)

end

end MetaMathlibExt
