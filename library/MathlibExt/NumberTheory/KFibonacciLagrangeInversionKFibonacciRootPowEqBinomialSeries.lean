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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Ramanujan.Part1Ch3Entry14LagrangeSeries


/-!
# Binomial series for powers of the dominant k-Fibonacci root

The theorem expresses powers of a positive root of the k-Fibonacci characteristic equation
as a convergent series with integer binomial coefficients.

## References

* Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
  k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
  (arXiv `2307.14763`), Theorem 3.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.Ramanujan.Part1Ch3.Entry14LagrangeSeries

private lemma radius_bound (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 : ℝ) ^ (k + 1) ≤
      ((k : ℝ) + 1) ^ (-((k : ℝ) + 1) / 1) *
        |(k : ℝ) + 1 - 1| ^ (((k : ℝ) + 1 - 1) / 1) := by
  simp only [div_one, add_sub_cancel_right]
  rw [abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  rw [Real.rpow_neg (by positivity)]
  have hc : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
  rw [hc, Real.rpow_natCast, Real.rpow_natCast]
  simp only [inv_eq_one_div]
  rw [one_div_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  by_cases hsmall : k ≤ 2
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · norm_num
    · norm_num
  · have hk3 : 3 ≤ k := by omega
    have hlinear : ∀ m : ℕ, 3 ≤ m → 3 * ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hmreal : (3 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
    have hpow := mul_le_mul_of_nonneg_right
      (Real.one_add_inv_pow_le_exp (n := k)) (pow_nonneg (Nat.cast_nonneg k) k)
    have hkn : (k : ℝ) ≠ 0 := by positivity
    have heq : (1 + (k : ℝ)⁻¹) ^ k * (k : ℝ) ^ k = ((k : ℝ) + 1) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [heq] at hpow
    have hpow3 : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k :=
      hpow.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
        (pow_nonneg (Nat.cast_nonneg k) k))
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right (hlinear k hk3)
      (pow_nonneg (Nat.cast_nonneg k) k)]

private noncomputable def rootSeriesTerm (k : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  lagrangeSeriesCoefficient ((k : ℝ) + 1) 1 x t *
    (1 / (2 : ℝ) ^ (k + 1)) ^ t / t.factorial


private lemma root_series (k : ℕ) (hk : 1 ≤ k) : ∃ L : ℂ,
    (1 / (2 : ℂ) ^ (k + 1)) * Complex.exp L ^ (k + 1) - Complex.exp L + 1 = 0 ∧
    ∀ x : ℝ, HasSum (fun t => (rootSeriesTerm k x t : ℂ))
      (Complex.exp ((x : ℂ) * L)) := by
  have ha : ‖((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ)‖ ≤
      ((k : ℝ) + 1) ^ (-((k : ℝ) + 1) / 1) *
        |(k : ℝ) + 1 - 1| ^ (((k : ℝ) + 1 - 1) / 1) := by
    simpa using radius_bound k hk
  obtain ⟨L, heq, hs⟩ := ramanujan_part1_ch3_entry14_lagrange_series
    ((k : ℝ) + 1) 1 (by positivity) (by norm_num) (by exact_mod_cast (by omega : k + 1 ≠ 1))
    ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) ha
  refine ⟨L, ?_, ?_⟩
  · simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_one, one_mul,
      ← Nat.cast_succ, Complex.exp_nat_mul] using heq
  · intro x
    convert hs x using 1
    funext t
    by_cases ht : t = 0
    · subst t
      simp [rootSeriesTerm]
    · simp only [rootSeriesTerm, lagrangeSeriesCoefficient, ite_eq_right ht,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      congr 2
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      push_cast
      ring


private lemma rootSeriesTerm_nonneg (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    0 ≤ rootSeriesTerm k 1 t := by
  cases t with
  | zero => simp [rootSeriesTerm]
  | succ t =>
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (by positivity)
    rw [lagrangeSeriesCoefficient_of_ne_zero _ _ _ (Nat.succ_ne_zero _), one_mul]
    apply Finset.prod_nonneg
    intro j hj
    have hjt : j < t := by simpa using hj
    have hjr : (j : ℝ) < t := by exact_mod_cast hjt
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    simp only [Nat.cast_succ, mul_one]
    nlinarith

private lemma rootSeriesTerm_majorant (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    rootSeriesTerm k 1 (t + 1) ≤ (1 / 2 : ℝ) * rootSeriesTerm 1 1 (t + 1) := by
  let c : ℝ := 2 ^ (k - 1)
  have hc : 0 < c := by positivity
  have hkc : (k : ℝ) ≤ c := by
    have h := (show k - 1 < 2 ^ (k - 1) from Nat.lt_two_pow_self)
    have hn : k ≤ 2 ^ (k - 1) := by omega
    dsimp [c]
    exact_mod_cast hn
  have hc2 : 2 ≤ c := (by exact_mod_cast hk : (2 : ℝ) ≤ k).trans hkc
  have hscale : (2 : ℝ) ^ (k + 1) = 4 * c := by
    have he : k + 1 = (k - 1) + 2 := by omega
    rw [he, pow_add]
    dsimp [c]
    norm_num
    ring
  have hcoef : lagrangeSeriesCoefficient ((k : ℝ) + 1) 1 1 (t + 1) ≤
      c ^ t * lagrangeSeriesCoefficient (1 + 1) 1 1 (t + 1) := by
    simp only [lagrangeSeriesCoefficient_of_ne_zero _ _ _ (Nat.succ_ne_zero _), one_mul]
    simp only [Nat.succ_sub_one]
    rw [show c ^ t = ∏ _ ∈ Finset.range t, c by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro j hj
      have hjt : j < t := by simpa using hj
      have hjr : (j : ℝ) < t := by exact_mod_cast hjt
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [Nat.cast_succ, mul_one]
      nlinarith
    · intro j hj
      have hjt : j < t := by simpa using hj
      have hjr : (j : ℝ) < t := by exact_mod_cast hjt
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hm := mul_le_mul_of_nonneg_right hkc (show (0 : ℝ) ≤ t + 1 by positivity)
      have hm' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ c by linarith)
        (show (0 : ℝ) ≤ t + 1 - j by linarith)
      simp only [Nat.cast_succ, mul_one]
      nlinarith
  have heq : c ^ t * (1 / (2 : ℝ) ^ (k + 1)) ^ (t + 1) =
      (1 / c) * (1 / (2 : ℝ) ^ (1 + 1)) ^ (t + 1) := by
    rw [hscale]
    norm_num only
    calc
      c ^ t * (1 / (4 * c)) ^ (t + 1) =
          (c * (1 / (4 * c))) ^ t * (1 / (4 * c)) := by rw [mul_pow, pow_succ]; ring
      _ = (1 / 4) ^ t * (1 / (4 * c)) := by
        rw [show c * (1 / (4 * c)) = 1 / 4 by field_simp]
      _ = (1 / c) * (1 / 4) ^ (t + 1) := by rw [pow_succ]; field_simp
  have hbound : rootSeriesTerm k 1 (t + 1) ≤
      (1 / c) * rootSeriesTerm 1 1 (t + 1) := by
    unfold rootSeriesTerm
    calc
      _ ≤ (c ^ t * lagrangeSeriesCoefficient (1 + 1) 1 1 (t + 1)) *
          (1 / (2 : ℝ) ^ (k + 1)) ^ (t + 1) / (t + 1).factorial :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
          (Nat.cast_nonneg _)
      _ = lagrangeSeriesCoefficient (1 + 1) 1 1 (t + 1) *
          (c ^ t * (1 / (2 : ℝ) ^ (k + 1)) ^ (t + 1)) / (t + 1).factorial := by ring
      _ = _ := by rw [heq]; norm_num only [Nat.cast_one]; ring
  exact hbound.trans (mul_le_mul_of_nonneg_right
    ((one_div_le_one_div hc (by norm_num)).2 hc2) (rootSeriesTerm_nonneg 1 (by omega) (t + 1)))


private lemma quadratic_series : HasSum (rootSeriesTerm 1 1) 2 := by
  obtain ⟨L, heq, hs⟩ := root_series 1 (by omega)
  norm_num at heq
  have hsq : (Complex.exp L - 2) * (Complex.exp L - 2) = 0 := by
    linear_combination 4 * heq
  have hz : Complex.exp L = 2 := sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
  exact Complex.hasSum_ofReal.mp (by simpa [hz] using hs 1)

private lemma root_unique (k : ℕ) (hk : 2 ≤ k) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (ha : α ^ k = ∑ i ∈ Finset.range k, α ^ i)
    (hb : β ^ k = ∑ i ∈ Finset.range k, β ^ i) : α = β := by
  have hnorm : ∀ r : ℝ, 0 < r → r ^ k = ∑ i ∈ Finset.range k, r ^ i →
      ∑ i ∈ Finset.range k, r⁻¹ ^ (k - i) = 1 := by
    intro r hr hroot
    have hh := congrArg (fun x => x / r ^ k) hroot
    rw [div_self (pow_ne_zero _ hr.ne'), Finset.sum_div] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inv_pow, pow_sub₀ r hr.ne' (Finset.mem_range.mp hi).le]
    simp [div_eq_mul_inv]
  have hstrict : ∀ a b : ℝ, 0 < a → 0 < b → a < b →
      ∑ i ∈ Finset.range k, b⁻¹ ^ (k - i) < ∑ i ∈ Finset.range k, a⁻¹ ^ (k - i) := by
    intro a b ha hb hab
    have hinv : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb ha).2 hab
    apply Finset.sum_lt_sum
    · intro i hi
      exact pow_le_pow_left₀ (by positivity) hinv.le _
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simpa using pow_lt_pow_left₀ hinv (by positivity) (show k ≠ 0 by omega)
  have hna := hnorm α hα ha
  have hnb := hnorm β hβ hb
  rcases lt_trichotomy α β with hlt | heq | hgt
  · have h := hstrict α β hα hβ hlt
    rw [hna, hnb] at h
    exact False.elim (lt_irrefl _ h)
  · exact heq
  · have h := hstrict β α hβ hα hgt
    rw [hna, hnb] at h
    exact False.elim (lt_irrefl _ h)


private lemma selected_root (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) : ∃ L : ℂ,
    Complex.exp L = ((2 / α : ℝ) : ℂ) ∧
    ∀ x : ℝ, HasSum (fun t => (rootSeriesTerm k x t : ℂ))
      (Complex.exp ((x : ℂ) * L)) := by
  obtain ⟨L, heq, hs⟩ := root_series k (by omega)
  have hsum : HasSum (fun t => (rootSeriesTerm k 1 t : ℂ)) (Complex.exp L) := by
    simpa using hs 1
  let y : ℝ := (Complex.exp L).re
  have hre : HasSum (rootSeriesTerm k 1) y := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      HasSum.mapL Complex.reCLM hsum
  have hreal : Complex.exp L = (y : ℂ) := hsum.unique (Complex.hasSum_ofReal.mpr hre)
  have htail : HasSum (fun t => rootSeriesTerm k 1 (t + 1)) (y - 1) := by
    apply (hasSum_nat_add_iff 1).2
    simpa [rootSeriesTerm] using hre
  have hqt : HasSum (fun t => rootSeriesTerm 1 1 (t + 1)) 1 := by
    apply (hasSum_nat_add_iff 1).2
    convert quadratic_series using 1; norm_num [rootSeriesTerm]
  have hup := hasSum_le (rootSeriesTerm_majorant k hk) htail
    (hqt.mul_left (1 / 2 : ℝ))
  have hlo := sum_le_hasSum (Finset.range 1)
    (fun t _ => rootSeriesTerm_nonneg k (by omega) t) hre
  simp only [Finset.sum_range_one, rootSeriesTerm, lagrangeSeriesCoefficient_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at hlo
  have hy : 0 < y := by linarith
  have hy2 : y < 2 := by norm_num at hup; linarith
  have hyeq : (1 / (2 : ℝ) ^ (k + 1)) * y ^ (k + 1) - y + 1 = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one,
      Complex.ofReal_zero,
      hreal] using heq
  let β : ℝ := 2 / y
  have hb1 : 1 < β := (one_lt_div hy).2 (by linarith)
  have hb : 0 < β := lt_trans (by norm_num) hb1
  have hbpoly : β ^ k * (β - 2) + 1 = 0 := by
    dsimp [β]
    rw [div_pow]
    field_simp
    field_simp at hyeq
    simp only [pow_succ] at hyeq ⊢
    nlinarith
  have hbroot : β ^ k = ∑ i ∈ Finset.range k, β ^ i := by
    apply mul_right_cancel₀ (show β - 1 ≠ 0 by linarith)
    have hg := geom_sum_mul β k
    nlinarith
  have he : α = β := root_unique k hk α β hα hb hroot hbroot
  refine ⟨L, ?_, hs⟩
  rw [hreal, he]
  congr 1
  dsimp [β]
  field_simp


private lemma rootSeriesTerm_neg (k n ℓ : ℕ) :
    rootSeriesTerm k (-(n : ℝ)) (ℓ + 1) =
      (-(n : ℝ) / (2 : ℝ) ^ (k + 1)) *
        (1 / ((ℓ : ℝ) + 1) *
          ((Ring.choose ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) /
            2 ^ ((k + 1) * ℓ)) := by
  let A : ℤ := (k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)
  have hc : ((Ring.choose A ℓ : ℤ) : ℝ) = (ℓ.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.range ℓ, ((A : ℝ) - j) := by
    change (Int.castRingHom ℝ) (Ring.choose A ℓ) = _
    rw [Ring.map_choose, Ring.choose_eq_smul, smul_eq_mul]
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval ℤ, ← Polynomial.eval_map,
      descPochhammer_map, descPochhammer_eval_eq_prod_range]
    simp
  have hp : (∏ j ∈ Finset.range ℓ,
      (-(n : ℝ) + ((ℓ + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) - ((j + 1 : ℕ) : ℝ) * 1)) =
      ∏ j ∈ Finset.range ℓ, ((A : ℝ) - j) := by
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [A]
    push_cast
    ring
  have hf : ((ℓ + 1).factorial : ℝ) = ((ℓ : ℝ) + 1) * ℓ.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hpow : (1 / (2 : ℝ) ^ (k + 1)) ^ (ℓ + 1) =
      1 / ((2 : ℝ) ^ (k + 1) * 2 ^ ((k + 1) * ℓ)) := by
    rw [one_div_pow, pow_succ, ← pow_mul, mul_comm]
  rw [rootSeriesTerm, lagrangeSeriesCoefficient_of_ne_zero _ _ _ (Nat.succ_ne_zero _)]
  simp only [Nat.succ_sub_one]
  rw [hp, hf, hpow]
  change _ = (-(n : ℝ) / (2 : ℝ) ^ (k + 1)) *
    (1 / ((ℓ : ℝ) + 1) * ((Ring.choose A ℓ : ℤ) : ℝ) / 2 ^ ((k + 1) * ℓ))
  rw [hc]
  simp only [div_eq_mul_inv, mul_inv]
  ring


@[expose] public section

/-- **Binomial series for the powers of the dominant $k$-Fibonacci root.** Let $k \ge 2$ and let
$\rho_k > 0$ be a real number with $\rho_k^k = 1 + \rho_k + \dots + \rho_k^{k-1}$. For integers $a$
and $j \ge 0$ write $\binom{a}{j} = a(a-1)\cdots(a-j+1)/j!$. Then for every $n \ge 1$ the series
$S = \sum_{\ell \ge 0} \frac{1}{\ell+1} \binom{k(\ell+1)+\ell-n}{\ell} 2^{-(k+1)\ell}$ converges
absolutely and $\rho_k^n = 2^n - n\, 2^{n-k-1} S$.

For $n = 1$ this is the paper's series for $\rho_k$ itself.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 3
(`jis-2024-24.1.1-thm-3`). -/
public theorem kFibonacci_root_pow_eq_binomial_series (k n : ℕ) (hk : 2 ≤ k)
    (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ∃ S : ℝ, HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
        ((Ring.choose ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ ((k + 1) * ℓ)) S ∧
      α ^ n = 2 ^ n - n * (2 : ℝ) ^ ((n : ℤ) - k - 1) * S
    := by
  obtain ⟨L, he, hs⟩ := selected_root k hk α hα hroot
  have hexp : Complex.exp (-((n : ℂ) * L)) = (((α / 2) ^ n : ℝ) : ℂ) := by
    rw [Complex.exp_neg, Complex.exp_nat_mul, he]
    norm_cast
    rw [← inv_pow, inv_div]
  have hneg : HasSum (rootSeriesTerm k (-(n : ℝ))) ((α / 2) ^ n) :=
    Complex.hasSum_ofReal.mp (by
      simpa only [Complex.ofReal_neg, Complex.ofReal_natCast, neg_mul, hexp]
        using hs (-(n : ℝ)))
  have htail : HasSum (fun ℓ => rootSeriesTerm k (-(n : ℝ)) (ℓ + 1))
      ((α / 2) ^ n - 1) := by
    apply (hasSum_nat_add_iff 1).2
    simpa [rootSeriesTerm] using hneg
  let f : ℕ → ℝ := fun ℓ => 1 / ((ℓ : ℝ) + 1) *
    ((Ring.choose ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) /
      2 ^ ((k + 1) * ℓ)
  simp only [rootSeriesTerm_neg] at htail
  change HasSum (fun ℓ => (-(n : ℝ) / (2 : ℝ) ^ (k + 1)) * f ℓ)
    ((α / 2) ^ n - 1) at htail
  have hc : -(n : ℝ) / (2 : ℝ) ^ (k + 1) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr (by exact_mod_cast (show n ≠ 0 by omega))
    · positivity
  have hsum : Summable f := (summable_mul_left_iff hc).mp htail.summable
  refine ⟨∑' ℓ, f ℓ, hsum.hasSum, ?_⟩
  have hv := (hsum.hasSum.mul_left (-(n : ℝ) / (2 : ℝ) ^ (k + 1))).unique htail
  have hp : (2 : ℝ) ^ ((n : ℤ) - k - 1) = (2 : ℝ) ^ n / 2 ^ (k + 1) := by
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    simp only [zpow_natCast, zpow_one, pow_succ, div_div]
  rw [hp]
  rw [div_pow] at hv
  field_simp at hv ⊢
  nlinarith

end

end MetaMathlibExt
