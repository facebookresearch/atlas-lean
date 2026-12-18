/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.TwistedFourthMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical-line twisted fourth moments in two elementary ranges

The mixed moment in §2 of Baker, Harman and Pintz is taken on the line with
real part $1/2$. The coefficients here are the original coefficients, before
inserting the factor $n^{-1/2}$. The lengths are upper endpoints; put zero
coefficients outside a desired dyadic block.
-/

noncomputable section

namespace MetaMathlibExt.DirichletPolynomial

open Finset Filter

/-- **Critical-line Dirichlet polynomial.** With natural upper endpoint $N$,
complex coefficients $a_n$, and real $t$, this is $\sum_{1\le n\le N}a_n n^{-1/2-it}$. -/
@[expose] public def critical (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * t)

private def weight (a : ℕ → ℂ) (n : ℕ) := a n * (n : ℂ) ^ (-(1 / 2 : ℂ))

private theorem critical_eq (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    critical N a t = value N (weight a) t := by
  refine sum_congr rfl fun n hn => ?_
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hn).1)
  unfold weight
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hn₀,
    Complex.cpow_def_of_ne_zero hn₀ (-(Complex.I * t)), Complex.natCast_log, mul_assoc]
  congr 3
  ring

private theorem controlled_weight {N r : ℕ} {a : ℕ → ℂ}
    (ha : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ r) :
    Controlled N (2 * r) 1 (weight a) := by
  intro n hn
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hnorm : ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt n)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hn₀, Complex.neg_re]
    norm_num [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
  unfold weight
  rw [norm_mul, hnorm, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_mul,
    mul_comm 2 r, pow_mul, mul_left_comm, mul_inv_cancel₀ hn', mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2

private theorem eventually_absorb (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, 5 * (1 + Real.log u) ^ q ≤ u ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (q : ℝ) hε).bound
    (show 0 < 1 / (5 * (2 : ℝ) ^ q) by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with u hu hu'
  have hpos := (Real.exp_pos 1).trans_le hu'
  have hlog : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hu'
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log u) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hu
  have hk : 0 < 5 * (2 : ℝ) ^ q := by positivity
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk] at hu
  calc
    _ ≤ 5 * (2 * Real.log u) ^ q := by gcongr; linarith
    _ = (Real.log u) ^ q * (5 * 2 ^ q) := by rw [mul_pow]; ring
    _ ≤ _ := hu

/-- **Short-product critical-line moment.** Fix a natural number $r$ and $\varepsilon>0$.
For all sufficiently large real $U$ and all positive integers $M,K$ with $MK^2\le U$,
let $A(t)=\sum_{m\le M}a_m m^{-1/2-it}$ have coefficients bounded by
$\tau(m)^r$, where $\tau$ counts positive divisors, and let
$B(t)=\sum_{k\le K}b_k k^{-1/2-it}$ have coefficients bounded by one. Then
$\int_{U/2}^U |A(t)|^2|B(t)|^4\,dt\le U^{1+\varepsilon}$. Both sums start at one. -/
public theorem eventually_critical_short (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (M K : ℕ) (a b : ℕ → ℂ), 1 ≤ M → 1 ≤ K →
      (M : ℝ) * K ^ 2 ≤ U → (∀ m ∈ Icc 1 M, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ r) →
      (∀ k ∈ Icc 1 K, ‖b k‖ ≤ 1) →
      (∫ t in U / 2..U, ‖critical M a t‖ ^ 2 * ‖critical K b t‖ ^ 4) ≤ U ^ (1 + ε) := by
  filter_upwards [eventually_absorb (2 ^ (2 * r + 2 * (2 * 0) + 4) + 1) hε,
    eventually_gt_atTop (0 : ℝ)] with U hu hu₀
  intro M K a b hm hk hprod ha hb
  have hb' : Controlled K (2 * 0) 1 (weight b) :=
    controlled_weight (r := 0) (by simpa using hb)
  have ht := twisted_fourth_short hm hk hprod zero_le_one zero_le_one
    (controlled_weight ha) hb'
  simp only [critical_eq]
  apply ht.trans
  rw [Real.rpow_add hu₀, Real.rpow_one]
  simpa only [one_pow, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hu hu₀.le

/-- **Long-twist critical-line moment.** Fix a natural number $r$ and $\varepsilon>0$.
For all sufficiently large real $U$ and positive integers $M,K$ with $K^2\le U\le M^2$
and $M\le U$, let $A(t)=\sum_{m=1}^M a_m m^{-1/2-it}$ have coefficients bounded by
$\tau(m)^r$, where $\tau$ counts divisors, and $B(t)=\sum_{k=1}^K b_k k^{-1/2-it}$ have
coefficients bounded by one. Then the mixed moment on $[U/2,U]$ is at most
$M^2\sqrt{U}\,U^{\varepsilon}$.

This is the long-twist argument of Baker, Harman and Pintz, *The difference between
consecutive primes, II* (2001), §2, proof of Lemma 2, p. 536. -/
public theorem eventually_critical_long_twist (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (M K : ℕ) (a b : ℕ → ℂ), 1 ≤ M → 1 ≤ K →
      (K : ℝ) ^ 2 ≤ U → U ≤ (M : ℝ) ^ 2 → (M : ℝ) ≤ U →
      (∀ m ∈ Icc 1 M, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ r) →
      (∀ k ∈ Icc 1 K, ‖b k‖ ≤ 1) →
      (∫ t in U / 2..U, ‖critical M a t‖ ^ 2 * ‖critical K b t‖ ^ 4) ≤
        (M : ℝ) ^ 2 * Real.sqrt U * U ^ ε := by
  filter_upwards [eventually_absorb (2 ^ (2 * r) + (2 ^ (2 * (2 * 0) + 2) + 1)) hε,
    eventually_ge_atTop (1 : ℝ)] with U hu hu₀
  intro M K a b hm hk hK hM hMU ha hb
  have hb' : Controlled K (2 * 0) 1 (weight b) :=
    controlled_weight (r := 0) (by simpa using hb)
  have ht := twisted_fourth_long_twist hm hk hK hM zero_le_one zero_le_one
    (controlled_weight ha) hb'
  have hm₀ : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hmlog := Real.log_nonneg hm₀
  have hulog := Real.log_nonneg hu₀
  have hlog := Real.log_le_log (zero_lt_one.trans_le hm₀) hMU
  simp only [critical_eq]
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (M : ℝ) ^ 2 * Real.sqrt U by positivity))
  rw [pow_add (1 + Real.log U) (2 ^ (2 * r) : ℕ) (2 ^ (2 * (2 * 0) + 2) + 1)]
  calc
    _ ≤ 5 * 1 * 1 ^ 2 * (M : ℝ) ^ 2 * Real.sqrt U * (1 + Real.log U) ^ (2 ^ (2 * r) : ℕ) *
        (1 + Real.log U) ^ (2 ^ (2 * (2 * 0) + 2) + 1 : ℕ) := by gcongr
    _ = _ := by ring

private theorem controlled_log_weight {K : ℕ} {U : ℝ} {b : ℕ → ℂ}
    (hb : ∀ k ∈ Icc 1 K, ‖b k‖ ≤ 1 + Real.log U) :
    Controlled K 0 ((1 + Real.log U) ^ 2) (weight b) := by
  intro k hk
  have hk₀ : 0 < k := (mem_Icc.mp hk).1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk₀.ne'
  have hnorm : ‖(k : ℂ) ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt k)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hk₀, Complex.neg_re]
    norm_num [Real.rpow_neg (Nat.cast_nonneg k), Real.sqrt_eq_rpow]
  unfold weight
  rw [norm_mul, hnorm, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k),
    pow_zero, mul_one, mul_left_comm, mul_inv_cancel₀ hk', mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb k hk) 2

private theorem eventually_log_scale (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, 5 * 3 ^ q * (1 + Real.log U) ^ (q + 4) ≤ U ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop ((q + 4 : ℕ) : ℝ) hε).bound
    (show 0 < 1 / (5 * (3 : ℝ) ^ q * 2 ^ (q + 4)) by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with u hu hu'
  have hpos := (Real.exp_pos 1).trans_le hu'
  have hlog : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hu'
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log u) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hu
  have hk : 0 < 5 * (3 : ℝ) ^ q * 2 ^ (q + 4) := by positivity
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk] at hu
  calc
    _ ≤ 5 * 3 ^ q * (2 * Real.log u) ^ (q + 4) := by gcongr; linarith
    _ = (Real.log u) ^ (q + 4) * (5 * 3 ^ q * 2 ^ (q + 4)) := by rw [mul_pow]; ring
    _ ≤ _ := hu

/-- **A product-length range for the twisted fourth moment.** Fix a natural number $r$
and $\varepsilon>0$. For all sufficiently large $U$, put $V=U+M^2\sqrt U$ and take
positive integers $M,K$ with $M\le U$ and $MK^2\le V$. Let
$A(t)=\sum_{m=1}^M a_m m^{-1/2-it}$ and $B(t)=\sum_{k=1}^K b_k k^{-1/2-it}$, where
$|a_m|\le \tau(m)^r$ and $|b_k|\le 1+\log U$, and $\tau$ counts divisors. Then
$\int_{U/2}^U |A(t)|^2 |B(t)|^4\,dt\le V U^\varepsilon$.
This includes the logarithmically weighted zeta factor when $K\le U$ but does not
cover all the lengths of the full twisted fourth-moment estimate. -/
public theorem eventually_critical_product_bound (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (M K : ℕ) (a b : ℕ → ℂ), 1 ≤ M → 1 ≤ K → (M : ℝ) ≤ U →
      (M : ℝ) * K ^ 2 ≤ U + (M : ℝ) ^ 2 * Real.sqrt U →
      (∀ m ∈ Icc 1 M, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ r) →
      (∀ k ∈ Icc 1 K, ‖b k‖ ≤ 1 + Real.log U) →
      (∫ t in U / 2..U, ‖critical M a t‖ ^ 2 * ‖critical K b t‖ ^ 4) ≤
        (U + (M : ℝ) ^ 2 * Real.sqrt U) * U ^ ε := by
  let q := (2 ^ (2 * r + 2 * 0 + 4) + 1 : ℕ)
  filter_upwards [eventually_log_scale q hε, eventually_ge_atTop (4 : ℝ)] with U hu h4
  intro M K a b hm hk hMU hprod ha hb
  let V := U + (M : ℝ) ^ 2 * Real.sqrt U
  have hU : 0 < U := by linarith
  have hUV : U ≤ V := le_add_of_nonneg_right (by positivity)
  have hV : 0 < V := hU.trans_le hUV
  have hV3 : V ≤ U ^ 3 := by
    have hs : Real.sqrt U ≤ U - 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hp : (M : ℝ) ^ 2 * Real.sqrt U ≤ U ^ 2 * (U - 1) := by gcongr
    unfold V
    nlinarith only [hp, show U ≤ U ^ 2 by nlinarith]
  have hl : 1 + Real.log V ≤ 3 * (1 + Real.log U) := by
    have h := Real.log_le_log hV hV3
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hlV := Real.log_nonneg (show 1 ≤ V by linarith)
  have hlU := Real.log_nonneg (show 1 ≤ U by linarith)
  have ht := twisted_fourth_of_length_le hm hk hprod hU.le hUV zero_le_one (sq_nonneg _)
    (controlled_weight ha) (controlled_log_weight hb)
  simp only [critical_eq]
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hV.le)
  change 5 * 1 * ((1 + Real.log U) ^ 2) ^ 2 * V * (1 + Real.log V) ^ q ≤ _
  calc
    _ ≤ 5 * 1 * ((1 + Real.log U) ^ 2) ^ 2 * V * (3 * (1 + Real.log U)) ^ q := by gcongr
    _ = _ := by rw [mul_pow, pow_add (1 + Real.log U) q 4]; ring

end MetaMathlibExt.DirichletPolynomial
