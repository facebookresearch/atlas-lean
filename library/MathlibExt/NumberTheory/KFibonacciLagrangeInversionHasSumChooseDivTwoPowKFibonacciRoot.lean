/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Ramanujan.Part1Ch3Entry14LagrangeSeries


/-!
# Binomial series summed at the `k`-Fibonacci root

For `k ≥ 2`, a positive real root `α` of `α ^ k = ∑ i < k, α ^ i`, and every integer `a`,
this module sums the series with coefficients `Ring.choose ((k + 1) * ℓ + a) ℓ` at
`2 ^ (-(k + 1))`. A linear identity relates these coefficients to Ramanujan's Lagrange
coefficients. Geometric bounds select the real root and determine the sum from the
coefficient recurrence; the same identity extends the result to negative integer parameters.

## References

Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
(arXiv `2307.14763`), Theorem 6 (`jis-2024-24.1.1-thm-6`).
-/

namespace MetaMathlibExt
open MathlibExt.NumberTheory.Ramanujan.Part1Ch3.Entry14LagrangeSeries
private noncomputable def binomialTerm (p : ℕ) (a : ℤ) (l : ℕ) : ℝ :=
  ((Ring.choose ((p * l : ℕ) + a) l : ℤ) : ℝ) / 2 ^ (p * l)
private noncomputable def lagrangeTerm (p : ℕ) (a : ℤ) (l : ℕ) : ℝ :=
  lagrangeSeriesCoefficient p 1 a l / l.factorial / 2 ^ (p * l)
private lemma geometric_bound (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) * (2 / 3 : ℝ) ^ n ≤ 8 / 9 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 ≤ (2 / 3 : ℝ) ^ n := by positivity
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith
private lemma radius_bound (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / 2 * (3 / 4 : ℝ) ^ (n - 1) ≤ 27 / 32 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 1 ≤ n := by omega
    have hp : 0 ≤ (3 / 4 : ℝ) ^ (n - 1) := by positivity
    rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith
private lemma weighted_choose_bound (p a l : ℕ) (hp : 0 < p) :
    binomialTerm p a l ≤ ((p + 1 : ℝ) / p) ^ a *
      ((p : ℝ) * (((p + 1 : ℝ) / p) / 2) ^ p) ^ l := by
  let n := p * l + a
  have hl : l ≤ n := by dsimp [n]; nlinarith
  have hsum := Finset.single_le_sum
    (f := fun m : ℕ => (1 : ℝ) ^ m * (p : ℝ) ^ (n - m) * (n.choose m : ℝ))
    (s := Finset.range (n + 1)) (fun m _ => by positivity)
    (show l ∈ Finset.range (n + 1) by exact Finset.mem_range.mpr (by omega))
  rw [← add_pow] at hsum
  simp only [one_pow, one_mul] at hsum
  have hpow : (p : ℝ) ^ n = (p : ℝ) ^ (n - l) * (p : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hbound : (n.choose l : ℝ) ≤ ((p + 1 : ℝ) / p) ^ n * (p : ℝ) ^ l := by
    rw [div_pow, div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hp0 n)).2
    rw [hpow]
    have hh := mul_le_mul_of_nonneg_right hsum (pow_nonneg hp0.le l)
    rw [add_comm (1 : ℝ) p] at hh
    nlinarith [hh]
  unfold binomialTerm
  have heq : ((p * l : ℕ) : ℤ) + (a : ℤ) = (n : ℤ) := by simp [n]
  rw [heq, Ring.choose_natCast, Int.cast_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (p * l))).2
  calc
    (n.choose l : ℝ) ≤ ((p + 1 : ℝ) / p) ^ n * (p : ℝ) ^ l := hbound
    _ = ((p + 1 : ℝ) / p) ^ a *
        ((p : ℝ) * (((p + 1 : ℝ) / p) / 2) ^ p) ^ l * 2 ^ (p * l) := by
      have hcancel : (((((p + 1 : ℝ) / p) / 2) ^ p) ^ l) *
          2 ^ (p * l) = ((p + 1 : ℝ) / p) ^ (p * l) := by
        rw [← pow_mul, ← mul_pow]
        congr 1
        ring
      rw [mul_pow]
      calc
        ((p + 1 : ℝ) / p) ^ n * (p : ℝ) ^ l =
            ((p + 1 : ℝ) / p) ^ a * (p : ℝ) ^ l *
              ((p + 1 : ℝ) / p) ^ (p * l) := by
          dsimp [n]
          rw [pow_add]
          ring
        _ = _ := by rw [← hcancel]; ring
private lemma ratio_lt_one (p : ℕ) (hp : 3 ≤ p) :
    (p : ℝ) * (((p + 1 : ℝ) / p) / 2) ^ p < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hle : ((p + 1 : ℝ) / p) / 2 ≤ 2 / 3 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hle p) hp0.le
  linarith [geometric_bound p hp]
private lemma binomial_nonneg (p a l : ℕ) : 0 ≤ binomialTerm p a l := by
  unfold binomialTerm
  rw [← Int.natCast_add, Ring.choose_natCast, Int.cast_natCast]
  positivity
private lemma binomial_summable_bound (p a : ℕ) (hp : 3 ≤ p) :
    Summable (binomialTerm p a) ∧
      (∑' l, binomialTerm p a l) ≤ ((p + 1 : ℝ) / p) ^ a /
        (1 - (p : ℝ) * (((p + 1 : ℝ) / p) / 2) ^ p) := by
  have hp0 : 0 < p := by omega
  have hq := ratio_lt_one p hp
  have hq0 : 0 ≤ (p : ℝ) * (((p + 1 : ℝ) / p) / 2) ^ p := by positivity
  have hg := (hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).mul_left
    (((p + 1 : ℝ) / p) ^ a)
  have hs := Summable.of_nonneg_of_le (binomial_nonneg p a)
    (weighted_choose_bound p a · hp0) hg.summable
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum (weighted_choose_bound p a · hp0) hg.summable
  rw [hg.tsum_eq] at hle
  simpa only [div_eq_mul_inv] using hle
private lemma lagrange_binomial_identity (p : ℕ) (a : ℤ) (l : ℕ) :
    lagrangeTerm p a l = (p : ℝ) * binomialTerm p (a - 1) l -
      (p - 1 : ℝ) * binomialTerm p a l := by
  cases l with
  | zero => simp [lagrangeTerm, binomialTerm]
  | succ l =>
    let x : ℝ := (p : ℝ) * (l + 1) + a
    have hmap (b : ℤ) (j : ℕ) :
        ((Ring.choose b j : ℤ) : ℝ) = Ring.choose (b : ℝ) j :=
      Ring.map_choose (Int.castRingHom ℝ) b j
    have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
    have hprod : (∏ j ∈ Finset.range l,
        ((a : ℝ) + ((l + 1 : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ))) =
        (l.factorial : ℝ) * Ring.choose (x - 1) l := by
      rw [Ring.choose_eq_smul, smul_eq_mul]
      rw [← Polynomial.eval₂_smulOneHom_eq_smeval ℤ,
        ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
      simp only [mul_inv_cancel_left₀ hfac]
      apply Finset.prod_congr rfl
      intro j _
      dsimp [x]
      push_cast
      ring
    have hpas := Ring.choose_succ_succ (x - 1) l
    rw [sub_add_cancel] at hpas
    have hmul := Ring.choose_smul_choose (R := ℝ) x
      (n := l + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel] at hmul
    unfold lagrangeTerm binomialTerm
    rw [lagrangeSeriesCoefficient_of_ne_zero _ _ _ (Nat.succ_ne_zero l)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_one]
    rw [hprod, Nat.factorial_succ, Nat.cast_mul]
    simp only [hmap]
    have hx : ((((p * (l + 1) : ℕ) : ℤ) + a : ℤ) : ℝ) = x := by
      dsimp [x]
      push_cast
      ring
    have hx' : ((((p * (l + 1) : ℕ) : ℤ) + (a - 1) : ℤ) : ℝ) = x - 1 := by
      dsimp [x]
      push_cast
      ring
    rw [hx, hx']
    norm_num only [Nat.cast_one] at hmul
    have hl : (l + 1 : ℝ) ≠ 0 := by positivity
    have ht : (2 : ℝ) ^ (p * (l + 1)) ≠ 0 := by positivity
    dsimp [x] at hmul hpas ⊢
    push_cast at hmul ⊢
    field_simp
    linear_combination -hmul + ((l : ℝ) + 1) * p * hpas
private lemma lagrange_radius (p : ℕ) (hp : 3 ≤ p) :
    ‖((1 / 2 ^ p : ℝ) : ℂ)‖ ≤ (p : ℝ) ^ (-(p : ℝ) / 1) *
      |(p : ℝ) - 1| ^ (((p : ℝ) - 1) / 1) := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : (0 : ℝ) < p - 1 := by linarith
  have hcast : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hr : (p : ℝ) / (2 * (p - 1)) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl : (p : ℝ) / 2 * ((p : ℝ) / (2 * (p - 1))) ^ (p - 1) < 1 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr (p - 1)) (by positivity : 0 ≤ (p : ℝ) / 2)
    linarith [radius_bound p hp]
  have he : (p : ℝ) / 2 * ((p : ℝ) / (2 * (p - 1))) ^ (p - 1) =
      (p : ℝ) ^ p / (2 ^ p * (p - 1 : ℝ) ^ (p - 1)) := by
    have hpp : (p : ℝ) ^ p = (p : ℝ) ^ (p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have htp : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [hpp, htp, div_pow, mul_pow]
    field_simp
  rw [he] at hl
  have hlt := (div_lt_one (by positivity : 0 < 2 ^ p * (p - 1 : ℝ) ^ (p - 1))).mp hl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_one,
    div_one, abs_of_pos hm, hcast, Real.rpow_neg hp0.le, Real.rpow_natCast,
    Real.rpow_natCast]
  rw [← div_eq_inv_mul]
  apply (div_le_div_iff₀ (by positivity) (pow_pos hp0 p)).2
  rw [← hcast]
  nlinarith
private lemma lagrange_specialization (p : ℕ) (hp : 3 ≤ p) :
    ∃ L : ℂ,
      ((1 / 2 ^ p : ℝ) : ℂ) * Complex.exp ((p : ℂ) * L) - Complex.exp L + 1 = 0 ∧
      ∀ a : ℤ, HasSum (fun l => ((lagrangeTerm p a l : ℝ) : ℂ))
        (Complex.exp ((a : ℂ) * L)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpne : (p : ℝ) ≠ 1 := by
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  obtain ⟨L, he, hs⟩ := ramanujan_part1_ch3_entry14_lagrange_series p 1 hp0
    (by norm_num) hpne ((1 / 2 ^ p : ℝ) : ℂ) (lagrange_radius p hp)
  refine ⟨L, ?_, fun a => ?_⟩
  · simpa only [Complex.ofReal_one, Complex.ofReal_natCast, mul_one, one_mul] using he
  · convert hs (a : ℝ) using 1
    · funext l
      by_cases hl : l = 0
      · simp [lagrangeTerm, hl]
      · simp only [lagrangeTerm, lagrangeSeriesCoefficient, hl, ite_false,
          Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_intCast, Complex.ofReal_natCast]
        push_cast
        rw [one_div_pow, pow_mul]
        ring
private lemma lagrange_one_nonneg (p l : ℕ) (hp : 3 ≤ p) :
    0 ≤ lagrangeTerm p 1 l := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold lagrangeTerm
  by_cases hl : l = 0
  · simp [hl]
  · rw [lagrangeSeriesCoefficient_of_ne_zero _ _ _ hl]
    apply div_nonneg _ (by positivity)
    apply div_nonneg _ (by positivity)
    simp only [Int.cast_one, one_mul, mul_one]
    apply Finset.prod_nonneg
    intro j hj
    have hjl := Finset.mem_range.mp hj
    have hjl' : j + 1 ≤ l := by omega
    have hcast : (j : ℝ) + 1 ≤ l := by exact_mod_cast hjl'
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
private lemma power_base_le (x r M : ℝ) (hr : 0 < r)
    (hbound : ∀ n : ℕ, x ^ n ≤ M * r ^ n) : x ≤ r := by
  by_contra h
  have hxr : r < x := lt_of_not_ge h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M ((one_lt_div₀ hr).2 hxr)
  have hle : (x / r) ^ n ≤ M := by
    rw [div_pow, div_le_iff₀ (pow_pos hr n)]
    exact hbound n
  linarith
private lemma geometric_error_zero (x r s M : ℝ) (hr : 0 < r) (hrs : r < s)
    (hbound : ∀ n : ℕ, |x| * s ^ n ≤ M * r ^ n) : x = 0 := by
  by_contra hx
  have habs : 0 < |x| := abs_pos.mpr hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / |x|) ((one_lt_div₀ hr).2 hrs)
  have hle : (s / r) ^ n ≤ M / |x| := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hr n) habs]
    nlinarith [hbound n]
  linarith
private lemma real_lagrange_branch (p : ℕ) (hp : 3 ≤ p) :
    ∃ y : ℝ, 1 ≤ y ∧ y ≤ (p + 1 : ℝ) / p ∧
      (1 / 2 ^ p : ℝ) * y ^ p - y + 1 = 0 ∧
      ∀ a : ℤ, HasSum (lagrangeTerm p a) (y ^ a) := by
  obtain ⟨L, hroot, hs⟩ := lagrange_specialization p hp
  let B : ℕ → ℝ := fun a => ∑' l, binomialTerm p a l
  have hB (a : ℕ) : HasSum (binomialTerm p a) (B a) :=
    (binomial_summable_bound p a hp).1.hasSum
  let y : ℝ := (p : ℝ) * B 0 - (p - 1 : ℝ) * B 1
  have hySum : HasSum (lagrangeTerm p 1) y := by
    have h := ((hB 0).mul_left (p : ℝ)).sub ((hB 1).mul_left (p - 1 : ℝ))
    convert h using 1
    funext l
    simpa only [Int.reduceSub, Nat.cast_zero, Nat.cast_one] using lagrange_binomial_identity p 1 l
  have hyExp : Complex.exp L = (y : ℂ) := by
    have h := (Complex.hasSum_ofReal).2 hySum
    have hs1 : HasSum (fun l => ((lagrangeTerm p 1 l : ℝ) : ℂ)) (Complex.exp L) := by
      simpa only [Int.cast_one, one_mul] using hs 1
    exact hs1.unique h
  have hy (a : ℤ) : HasSum (lagrangeTerm p a) (y ^ a) := by
    have h := hs a
    rw [Complex.exp_int_mul, hyExp, ← Complex.ofReal_zpow] at h
    exact Complex.hasSum_ofReal.mp h
  have hy1 : 1 ≤ y := by
    have h := hySum.summable.le_tsum 0 (fun l _ => lagrange_one_nonneg p l hp)
    rw [hySum.tsum_eq] at h
    simpa only [lagrangeTerm, lagrangeSeriesCoefficient_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_zero, pow_zero] using h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  let r : ℝ := (p + 1 : ℝ) / p
  let q : ℝ := (p : ℝ) * (r / 2) ^ p
  let K : ℝ := (1 - q)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr (ratio_lt_one p hp))
  have hy0 : 0 < y := by linarith
  have hrec (n : ℕ) : (p : ℝ) * B n - (p - 1 : ℝ) * B (n + 1) = y ^ (n + 1) := by
    have h := ((hB n).mul_left (p : ℝ)).sub ((hB (n + 1)).mul_left (p - 1 : ℝ))
    have hc : HasSum (lagrangeTerm p ((n + 1 : ℕ) : ℤ))
        ((p : ℝ) * B n - (p - 1 : ℝ) * B (n + 1)) := by
      convert h using 1
      funext l
      have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      simpa only [hcast] using lagrange_binomial_identity p ((n + 1 : ℕ) : ℤ) l
    simpa only [zpow_natCast] using hc.unique (hy ((n + 1 : ℕ) : ℤ))
  have hB0 (n : ℕ) : 0 ≤ B n := tsum_nonneg (binomial_nonneg p n)
  have hbound (n : ℕ) : B n ≤ K * r ^ n := by
    simpa only [B, K, r, q, div_eq_mul_inv, mul_comm] using
      (binomial_summable_bound p n hp).2
  have hyr : y ≤ r := by
    apply power_base_le y r ((p : ℝ) * K / y) hr
    intro n
    have h := hrec n
    have hle : y ^ (n + 1) ≤ (p : ℝ) * K * r ^ n := by
      nlinarith [hbound n, hB0 (n + 1)]
    rw [pow_succ] at hle
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hy0).2
    nlinarith
  refine ⟨y, hy1, hyr, ?_, hy⟩
  rw [Complex.exp_nat_mul, hyExp, ← Complex.ofReal_pow] at hroot
  exact_mod_cast hroot
private lemma binomial_hasSum_of_branch (p : ℕ) (hp : 3 ≤ p) (y : ℝ)
    (hy1 : 1 ≤ y) (hyr : y ≤ (p + 1 : ℝ) / p)
    (hL : ∀ a : ℤ, HasSum (lagrangeTerm p a) (y ^ a)) :
    ∀ a : ℤ, HasSum (binomialTerm p a)
      (y ^ (a + 1) / ((p : ℝ) - (p - 1 : ℝ) * y)) := by
  let B : ℕ → ℝ := fun a => ∑' l, binomialTerm p a l
  let r : ℝ := (p + 1 : ℝ) / p
  let s : ℝ := (p : ℝ) / (p - 1)
  let q : ℝ := (p : ℝ) * (r / 2) ^ p
  let K : ℝ := (1 - q)⁻¹
  let D : ℝ := p - (p - 1 : ℝ) * y
  let E : ℕ → ℝ := fun n => D * B n - y ^ (n + 1)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : (0 : ℝ) < p - 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr (ratio_lt_one p hp))
  have hDr : (p : ℝ) - (p - 1 : ℝ) * r = 1 / p := by
    dsimp [r]
    field_simp
    ring
  have hD : 0 < D := by
    have hh := mul_le_mul_of_nonneg_left hyr hm.le
    dsimp [D, r] at hDr ⊢
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hp0]
  have hrs : r < s := by
    dsimp [r, s]
    rw [div_lt_div_iff₀ hp0 hm]
    nlinarith
  have hs0 : 0 < s := lt_trans hr hrs
  have hB (n : ℕ) : HasSum (binomialTerm p n) (B n) :=
    (binomial_summable_bound p n hp).1.hasSum
  have hB0 (n : ℕ) : 0 ≤ B n := tsum_nonneg (binomial_nonneg p n)
  have hbound (n : ℕ) : B n ≤ K * r ^ n := by
    simpa only [B, K, r, q, div_eq_mul_inv, mul_comm] using
      (binomial_summable_bound p n hp).2
  have hrec (n : ℕ) : (p : ℝ) * B n - (p - 1 : ℝ) * B (n + 1) = y ^ (n + 1) := by
    have h := ((hB n).mul_left (p : ℝ)).sub ((hB (n + 1)).mul_left (p - 1 : ℝ))
    have hc : HasSum (lagrangeTerm p ((n + 1 : ℕ) : ℤ))
        ((p : ℝ) * B n - (p - 1 : ℝ) * B (n + 1)) := by
      convert h using 1
      funext l
      have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      simpa only [hcast] using lagrange_binomial_identity p ((n + 1 : ℕ) : ℤ) l
    simpa only [zpow_natCast] using hc.unique (hL ((n + 1 : ℕ) : ℤ))
  have hEstep (n : ℕ) : E (n + 1) = s * E n := by
    dsimp [E, s]
    rw [pow_succ, div_mul_eq_mul_div]
    apply (eq_div_iff hm.ne').2
    dsimp [D]
    linear_combination -(p - (p - 1 : ℝ) * y) * hrec n
  have hE (n : ℕ) : E n = s ^ n * E 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hEstep, ih, pow_succ]; ring
  have hEbound (n : ℕ) : |E n| ≤ (D * K + y) * r ^ n := by
    have ha := abs_sub (D * B n) (y ^ (n + 1))
    rw [abs_of_nonneg (mul_nonneg hD.le (hB0 n)), abs_of_nonneg (pow_nonneg hy0.le (n + 1))] at ha
    have hybound := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy0.le hyr n) hy0.le
    change y ^ n * y ≤ r ^ n * y at hybound
    have hDbound := mul_le_mul_of_nonneg_left (hbound n) hD.le
    dsimp [E]
    rw [pow_succ] at ha ⊢
    nlinarith
  have hE0 : E 0 = 0 := by
    apply geometric_error_zero (E 0) r s (D * K + y) hr hrs
    intro n
    have hh := hEbound n
    rw [hE, abs_mul, abs_of_nonneg (pow_nonneg hs0.le n)] at hh
    simpa only [mul_comm] using hh
  have hval (n : ℕ) : B n = y ^ (n + 1) / D := by
    have hh := hE n
    rw [hE0, mul_zero] at hh
    dsimp [E] at hh
    apply (eq_div_iff hD.ne').2
    nlinarith
  intro a
  induction a using Int.induction_on with
  | zero =>
    have hh := hB 0
    rw [hval 0] at hh
    simpa only [Nat.cast_zero, Int.zero_add, Nat.zero_add, zpow_one, pow_one] using hh
  | succ n _ =>
    have hh := hB (n + 1)
    rw [hval (n + 1)] at hh
    have he : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    have he' : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) := by omega
    rw [he, he', zpow_natCast]
    exact hh
  | pred n ih =>
    have hh := ((hL (-(n : ℤ))).add (ih.mul_left (p - 1 : ℝ))).mul_left (p : ℝ)⁻¹
    convert hh using 1
    · funext l
      rw [lagrange_binomial_identity]
      field_simp
      ring
    · have he : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
      rw [he, zpow_add₀ hy0.ne', zpow_one]
      have hd : (p : ℝ) - (p - 1 : ℝ) * y ≠ 0 := hD.ne'
      field_simp [hd, hp0.ne']
      ring
private lemma root_sum_inv (k : ℕ) (x : ℝ) (hx : 0 < x)
    (hroot : x ^ k = ∑ i ∈ Finset.range k, x ^ i) :
    (∑ i ∈ Finset.range k, x⁻¹ ^ (k - i)) = 1 := by
  calc
    (∑ i ∈ Finset.range k, x⁻¹ ^ (k - i)) =
        ∑ i ∈ Finset.range k, x ^ i / x ^ k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [inv_pow, pow_sub₀ x hx.ne' (Finset.mem_range.mp hi).le]
      simp [div_eq_mul_inv]
    _ = (∑ i ∈ Finset.range k, x ^ i) / x ^ k := by rw [Finset.sum_div]
    _ = 1 := by rw [← hroot, div_self (pow_ne_zero k hx.ne')]
private lemma positive_root_not_lt (k : ℕ) (hk : 0 < k) (x z : ℝ)
    (hx : 0 < x) (hz : 0 < z)
    (hrootx : x ^ k = ∑ i ∈ Finset.range k, x ^ i)
    (hrootz : z ^ k = ∑ i ∈ Finset.range k, z ^ i) (hxz : x < z) : False := by
  have hi : z⁻¹ < x⁻¹ := (inv_lt_inv₀ hz hx).2 hxz
  have hpow (i : ℕ) (hi' : i ∈ Finset.range k) :
      z⁻¹ ^ (k - i) < x⁻¹ ^ (k - i) := by
    apply pow_lt_pow_left₀ hi (inv_pos.mpr hz).le
    have h := Finset.mem_range.mp hi'
    omega
  have hlt := Finset.sum_lt_sum (fun i hi' => (hpow i hi').le)
    ⟨0, Finset.mem_range.mpr hk, hpow 0 (Finset.mem_range.mpr hk)⟩
  rw [root_sum_inv k z hz hrootz, root_sum_inv k x hx hrootx] at hlt
  linarith
private lemma positive_root_unique (k : ℕ) (hk : 0 < k) (x z : ℝ)
    (hx : 0 < x) (hz : 0 < z)
    (hrootx : x ^ k = ∑ i ∈ Finset.range k, x ^ i)
    (hrootz : z ^ k = ∑ i ∈ Finset.range k, z ^ i) : x = z := by
  apply le_antisymm
  · by_contra h
    exact positive_root_not_lt k hk z x hz hx hrootz hrootx (lt_of_not_ge h)
  · by_contra h
    exact positive_root_not_lt k hk x z hx hz hrootx hrootz (lt_of_not_ge h)
private lemma root_of_polynomial (k : ℕ) (x : ℝ) (hx : 1 < x)
    (hpoly : x ^ (k + 1) - 2 * x ^ k + 1 = 0) :
    x ^ k = ∑ i ∈ Finset.range k, x ^ i := by
  have hg := mul_geom_sum x k
  rw [pow_succ] at hpoly
  have hh : (x - 1) * (x ^ k - ∑ i ∈ Finset.range k, x ^ i) = 0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by linarith))
private lemma branch_eq_root (k : ℕ) (hk : 2 ≤ k) (α y : ℝ) (hα : 0 < α)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i)
    (hy1 : 1 ≤ y) (hyr : y ≤ (k + 1 + 1 : ℝ) / (k + 1))
    (hyroot : (1 / 2 ^ (k + 1) : ℝ) * y ^ (k + 1) - y + 1 = 0) :
    y = 2 / α := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < k + 1 := by positivity
  have hr2 : (k + 1 + 1 : ℝ) / (k + 1) < 2 := by
    rw [div_lt_iff₀ hp0]
    linarith
  have hy0 : 0 < y := by linarith
  have hy2 : y < 2 := lt_of_le_of_lt hyr hr2
  let β : ℝ := 2 / y
  have hβ1 : 1 < β := (one_lt_div₀ hy0).2 hy2
  have hβ0 : 0 < β := lt_trans (by norm_num) hβ1
  have hc : y ^ k * y - (2 : ℝ) ^ k * 2 * y + (2 : ℝ) ^ k * 2 = 0 := by
    have hh := hyroot
    field_simp at hh
    simpa only [pow_succ, mul_zero] using hh
  have hβpoly : β ^ (k + 1) - 2 * β ^ k + 1 = 0 := by
    dsimp [β]
    rw [div_pow, div_pow, pow_succ, pow_succ]
    field_simp
    nlinarith [hc]
  have heq := positive_root_unique k (by omega) α β hα hβ0 hroot
    (root_of_polynomial k β hβ1 hβpoly)
  apply (eq_div_iff hα.ne').2
  have hh := (eq_div_iff hy0.ne').mp heq
  nlinarith
@[expose] public section

/-- **Binomial series summed at the $k$-Fibonacci root.** Let $k \ge 2$ be a natural number and
$\rho > 0$ a real number with $\rho^k = 1 + \rho + \cdots + \rho^{k-1}$, and for an integer $x$
and a natural number $j$ let $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. Then for every integer
$a$ the series below converges absolutely and
$$
\sum_{\ell \ge 0} \binom{(k+1)\ell + a}{\ell} 2^{-(k+1)\ell} =
\frac{2^{a+1} \rho^{-a}}{(k+1)\rho - 2k}.
$$

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 6
(`jis-2024-24.1.1-thm-6`). -/
public theorem hasSum_choose_div_two_pow_kFibonacci_root (k : ℕ) (hk : 2 ≤ k) (a : ℤ)
    (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    HasSum (fun ℓ : ℕ => ((Ring.choose (((k + 1) * ℓ : ℕ) + a) ℓ : ℤ) : ℝ) /
        2 ^ ((k + 1) * ℓ))
      ((2 : ℝ) ^ (a + 1) * α ^ (-a) / ((k + 1) * α - 2 * k)) := by
  obtain ⟨y, hy1, hyr, hyroot, hL⟩ := real_lagrange_branch (k + 1) (by omega)
  have hyr' : y ≤ (k + 1 + 1 : ℝ) / (k + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hyr
  have he := branch_eq_root k hk α y hα hroot hy1 hyr' hyroot
  have hs := binomial_hasSum_of_branch (k + 1) (by omega) y hy1 hyr hL a
  rw [he] at hs
  convert hs using 1
  · rfl
  · rw [div_zpow, zpow_add₀ hα.ne', zpow_one, zpow_neg, div_div,
      ← div_eq_mul_inv, div_div]
    congr 1
    push_cast
    field_simp
    ring
end

end MetaMathlibExt
