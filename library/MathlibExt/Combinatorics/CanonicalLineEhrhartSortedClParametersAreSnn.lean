/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineEhrhart
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
import Mathlib

/-!
# Small sorted canonical-line parameters

For a positive real scale, small sorted canonical-line parameters yield nonnegative h-star
coefficients.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 5.
-/

namespace MetaMathlibExt

open Polynomial
open scoped BigOperators

@[expose] public noncomputable section

private theorem eval_binomial_nat (n j i : ℕ) (hj : j ≤ n) :
    (complexBinomialPolynomial ((n : ℤ) - j) n).eval (i : ℂ) =
      if j ≤ i then ((n + (i - j)).choose n : ℂ) else 0 := by
  simp only [complexBinomialPolynomial, eval_smul, eval_prod, eval_add, eval_X, eval_C,
    smul_eq_mul]
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji]
    have hp : (∏ k ∈ Finset.range n,
        ((i : ℂ) + (((n : ℤ) - j - k : ℤ) : ℂ))) =
        ((n + (i - j)).descFactorial n : ℂ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      rw [Nat.cast_sub (by omega : k ≤ n + (i - j)), Nat.cast_add, Nat.cast_sub hji]
      push_cast
      ring
    rw [hp, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]
  · rw [ite_eq_right hji]
    have hzero : (∏ k ∈ Finset.range n,
        ((i : ℂ) + (((n : ℤ) - j - k : ℤ) : ℂ))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show n + i - j < n by omega))
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_sub (by omega : j ≤ n + i), Nat.cast_add]
      ring
    rw [hzero, mul_zero]

private theorem coeff_one_sub_pow (n k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℂ) ^ n) =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
  have h : (1 - PowerSeries.X : PowerSeries ℂ) =
      PowerSeries.rescale (-1) (1 + PowerSeries.X) := by simp [sub_eq_add_neg]
  rw [h, ← map_pow, PowerSeries.coeff_rescale]
  congr 1
  have hc := Polynomial.coeff_one_add_X_pow ℂ n k
  simpa only [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X] using hc

private def starSeries (n : ℕ) (f : Polynomial ℂ) : PowerSeries ℂ :=
  (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun i => f.eval (i : ℂ))

private theorem starSeries_binomial (n j : ℕ) (hj : j ≤ n) :
    starSeries n (complexBinomialPolynomial ((n : ℤ) - j) n) = PowerSeries.X ^ j := by
  have hsample : PowerSeries.mk (fun i =>
      (complexBinomialPolynomial ((n : ℤ) - j) n).eval (i : ℂ)) =
      PowerSeries.X ^ j * PowerSeries.mk (fun i => ((n + i).choose n : ℂ)) := by
    ext i
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', eval_binomial_nat n j i hj]
  rw [starSeries, hsample, mul_left_comm, mul_comm ((1 - PowerSeries.X) ^ (n + 1)),
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

private theorem hStarCoeff_eq_coeff (f : Polynomial ℂ) (i : ℕ) :
    hStarCoeff f i = PowerSeries.coeff i (starSeries f.natDegree f) := by
  rw [starSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold hStarCoeff
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_one_sub_pow, PowerSeries.coeff_mk, Nat.cast_sub (by
    have := Finset.mem_range.mp hj
    omega)]

/-- **The h-star coefficients of a binomial polynomial.** Let $j \le n$ be natural numbers and
let $\binom{X+n-j}{n} = \frac{1}{n!}\prod_{k=0}^{n-1}(X + n - j - k)$ be the complex binomial
polynomial. Its $h^*$-coefficients are $h^*_i = 1$ for $i = j$ and $h^*_i = 0$ for every other
natural number $i$: since $\sum_{k \ge 0} \binom{k+n-j}{n} t^k = t^j / (1-t)^{n+1}$, its
$h^*$-polynomial is $t^j$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Equation (1).
-/
public theorem hStarCoeff_complexBinomialPolynomial (n j i : ℕ) (hj : j ≤ n) :
    hStarCoeff (complexBinomialPolynomial ((n : ℤ) - j) n) i = if i = j then 1 else 0 := by
  have hdeg : (complexBinomialPolynomial ((n : ℤ) - j) n).natDegree = n := by
    rw [complexBinomialPolynomial, smul_eq_C_mul,
      natDegree_C_mul (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)),
      natDegree_prod_of_monic _ _ (fun k _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hStarCoeff_eq_coeff, hdeg, starSeries_binomial n j hj, PowerSeries.coeff_X_pow]

private inductive BinomialCone (n : ℕ) : Polynomial ℂ → Prop
  | term (j : ℕ) (hj : j ≤ n) (a : ℝ) (ha : 0 ≤ a) :
      BinomialCone n (C (a : ℂ) * complexBinomialPolynomial ((n : ℤ) - j) n)
  | add {f g : Polynomial ℂ} :
      BinomialCone n f → BinomialCone n g → BinomialCone n (f + g)

private theorem cone_coeff_nonnegative (n : ℕ) (f : Polynomial ℂ) (hf : BinomialCone n f)
    (i : ℕ) :
    0 ≤ (PowerSeries.coeff i (starSeries n f)).re ∧
      (PowerSeries.coeff i (starSeries n f)).im = 0 := by
  induction hf with
  | term j hj a ha =>
    have hscale : starSeries n (C (a : ℂ) * complexBinomialPolynomial ((n : ℤ) - j) n) =
        PowerSeries.C (a : ℂ) * starSeries n (complexBinomialPolynomial ((n : ℤ) - j) n) := by
      unfold starSeries
      rw [mul_left_comm]
      congr 1
      ext k
      simp
    rw [hscale, starSeries_binomial n j hj, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp_all
  | @add f g hf hg ihf ihg =>
    have hadd : starSeries n (f + g) = starSeries n f + starSeries n g := by
      unfold starSeries
      rw [← mul_add]
      congr 1
      ext k
      simp
    rw [hadd, map_add, Complex.add_re, Complex.add_im, ihf.2, ihg.2, add_zero]
    exact ⟨add_nonneg ihf.1 ihg.1, rfl⟩

private theorem map_binomial (u : ℤ) (n : ℕ) :
    (binomialPolynomial u n).map Complex.ofRealHom = complexBinomialPolynomial u n := by
  simp [binomialPolynomial, complexBinomialPolynomial, smul_eq_C_mul, Polynomial.map_prod]

private theorem quadratic_identity (n j : ℕ) (hj : j ≤ n) (c : ℝ) :
    (X ^ 2 + X + C (c : ℂ)) * complexBinomialPolynomial ((n : ℤ) - j) n =
      C (((j : ℝ) ^ 2 + j + c : ℝ) : ℂ) *
          complexBinomialPolynomial ((n + 2 : ℕ) - (j : ℤ)) (n + 2) +
        C ((2 * ((n : ℝ) * j - (j : ℝ) ^ 2 + n + 1 - c) : ℝ) : ℂ) *
          complexBinomialPolynomial ((n + 2 : ℕ) - (j + 1 : ℤ)) (n + 2) +
        C (((n : ℝ) ^ 2 - 2 * n * j - j + (j : ℝ) ^ 2 + n + c : ℝ) : ℂ) *
          complexBinomialPolynomial ((n + 2 : ℕ) - (j + 2 : ℤ)) (n + 2) := by
  rcases n with _ | n
  · have hj0 : j = 0 := by omega
    subst j
    norm_num [complexBinomialPolynomial, Finset.prod_range_succ, smul_eq_C_mul,
      C_add, C_sub, C_mul, C_ofNat]
    have hh : C (1 / 2 : ℂ) * (2 : Polynomial ℂ) = 1 := by
      rw [show (2 : Polynomial ℂ) = C (2 : ℂ) from (map_ofNat C 2).symm, ← C_mul]
      norm_num
    linear_combination -(X ^ 2 + X + C (c : ℂ)) * hh
  · have h := congrArg (Polynomial.map Complex.ofRealHom)
      (quadratic_mul_binomialPolynomial (n + 1) j (by omega) hj c)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_binomial] at h
    simp only [Complex.ofRealHom_eq_coe] at h
    convert h using 1
    push_cast
    ring

private theorem cone_mul_quadratic (n : ℕ) (f : Polynomial ℂ) (hf : BinomialCone n f)
    (c : ℝ) (hc : 0 ≤ c) (hupper : c ≤ (n : ℝ) + 1) :
    BinomialCone (n + 2) ((X ^ 2 + X + C (c : ℂ)) * f) := by
  induction hf with
  | term j hj a ha =>
    have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hα : 0 ≤ (j : ℝ) ^ 2 + j + c := by positivity
    have hβ : 0 ≤ 2 * ((n : ℝ) * j - (j : ℝ) ^ 2 + n + 1 - c) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hjr)]
    have hγ : 0 ≤ (n : ℝ) ^ 2 - 2 * n * j - j + (j : ℝ) ^ 2 + n + c := by
      nlinarith [sq_nonneg ((n : ℝ) - j)]
    have hsum := BinomialCone.add
      (BinomialCone.add
        (BinomialCone.term j (by omega : j ≤ n + 2)
          (a * ((j : ℝ) ^ 2 + j + c)) (mul_nonneg ha hα))
        (BinomialCone.term (j + 1) (by omega : j + 1 ≤ n + 2)
          (a * (2 * ((n : ℝ) * j - (j : ℝ) ^ 2 + n + 1 - c))) (mul_nonneg ha hβ)))
      (BinomialCone.term (j + 2) (by omega : j + 2 ≤ n + 2)
        (a * ((n : ℝ) ^ 2 - 2 * n * j - j + (j : ℝ) ^ 2 + n + c)) (mul_nonneg ha hγ))
    convert hsum using 1
    rw [mul_left_comm, quadratic_identity n j hj c]
    simp only [Complex.ofReal_mul, map_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  | @add f g hf hg ihf ihg =>
    rw [mul_add]
    exact BinomialCone.add ihf ihg

private theorem cone_product (cs : List ℝ) (e : ℕ) (he : e ≤ 1) (a : ℝ) (ha : 0 ≤ a)
    (hlower : ∀ c ∈ cs, 0 ≤ c)
    (hupper : ∀ (k : ℕ) (c : ℝ), cs[k]? = some c → c ≤ (e : ℝ) + 2 * k + 1) :
    BinomialCone (e + 2 * cs.length)
      ((if e = 0 then C (a : ℂ) else C (a : ℂ) * (2 * X + 1)) * clQuadraticProduct cs) := by
  induction cs using List.reverseRecOn with
  | nil =>
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simpa [clQuadraticProduct, complexBinomialPolynomial] using
        BinomialCone.term 0 (by omega : 0 ≤ 0) a ha
    · have h := BinomialCone.add (BinomialCone.term 0 (by omega : 0 ≤ 1) a ha)
        (BinomialCone.term 1 (by omega : 1 ≤ 1) a ha)
      convert h using 1
      simp [clQuadraticProduct, complexBinomialPolynomial]
      ring
  | append_singleton cs c ih =>
    have hp : ∀ x ∈ cs, 0 ≤ x := fun x hx => hlower x (by simp [hx])
    have hu : ∀ (k : ℕ) (x : ℝ), cs[k]? = some x → x ≤ (e : ℝ) + 2 * k + 1 := by
      intro k x hk
      apply hupper k x
      have hkl : k < cs.length := List.getElem?_eq_some_iff.mp hk |>.1
      simpa only [List.getElem?_append_left hkl] using hk
    have hc : 0 ≤ c := hlower c (by simp)
    have hcupper : c ≤ ((e + 2 * cs.length : ℕ) : ℝ) + 1 := by
      have h := hupper cs.length c (by simp)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
    have h := cone_mul_quadratic (e + 2 * cs.length) _ (ih hp hu) c hc hcupper
    convert h using 1
    · simp only [List.length_append, List.length_singleton]
      omega
    · simp [clQuadraticProduct]
      ring

/-- **Small sorted CL parameters give an SNN polynomial.** Let $f$ be a complex polynomial of
degree $d$, let $a > 0$ be real, and let $c_0 \le c_1 \le \dots \le c_{m-1}$ be real numbers, each
at least $1/4$, with $m = \lfloor d/2 \rfloor$, such that $f = a \prod_{k=0}^{m-1} (X^2 + X + c_k)$
if $d$ is even and $f = a (2X + 1) \prod_{k=0}^{m-1} (X^2 + X + c_k)$ if $d$ is odd. Suppose that
$c_k \le 2k + 2$ for every $k$ when $d$ is odd, and $c_k \le 2k + 1$ for every $k$ when $d$ is
even. Then $f$ is an SNN polynomial.

The hypothesis $a > 0$ is needed: for $d = 1$, $a = -1$ and no parameters, $f = -(2X + 1)$ is not
SNN, since its zeroth $h^*$-coefficient is $f(0) = -1 < 0$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 5.
-/
public theorem sorted_cl_parameters_are_snn (f : Polynomial ℂ) (a : ℝ) (cs : List ℝ)
    (d : ℕ) (hdeg : f.natDegree = d) (ha : 0 < a) (hcl : IsCLWithParameters f a cs)
    (hsorted : List.Pairwise (· ≤ ·) cs)
    (hupper : ∀ (k : ℕ) (c : ℝ), cs[k]? = some c →
      if Odd d then c ≤ 2 * (k : ℝ) + 2 else c ≤ 2 * (k : ℝ) + 1) :
    IsSNN f := by
  have hlower : ∀ c ∈ cs, 0 ≤ c := by
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc : 0 ≤ c := le_trans (by norm_num) (hcl.2.1 c (by simp))
      have hs := List.pairwise_cons.mp hsorted
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact le_trans hc (hs.1 x hx)
  have hprod : clQuadraticProduct cs ≠ 0 := by
    apply List.prod_ne_zero
    intro hp
    obtain ⟨c, _, hzero⟩ := List.mem_map.mp hp
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 2) hzero
    norm_num [Polynomial.coeff_one, Polynomial.coeff_X] at h
  have hscale : C (a : ℂ) ≠ (0 : Polynomial ℂ) := by
    simpa using (ne_of_gt ha)
  have hcone : BinomialCone f.natDegree f := by
    rcases hcl with ⟨_, _, hfactor⟩
    split at hfactor
    · rename_i heven
      obtain ⟨hf, hlen⟩ := hfactor
      have hd : f.natDegree = 2 * cs.length := by
        obtain ⟨k, hk⟩ := heven
        omega
      have hnotodd : ¬ Odd d := by
        rw [← hdeg, ← Nat.not_even_iff_odd]
        exact not_not.mpr heven
      have hu : ∀ (k : ℕ) (c : ℝ), cs[k]? = some c → c ≤ (0 : ℝ) + 2 * k + 1 := by
        intro k c hk
        simpa [hnotodd] using hupper k c hk
      rw [hd, hf]
      simpa using cone_product cs 0 (by omega) a ha.le hlower
        (by simpa only [Nat.cast_zero] using hu)
    · rename_i hodd
      obtain ⟨hf, hlen⟩ := hfactor
      have hd : f.natDegree = 1 + 2 * cs.length := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
        omega
      have hodd' : Odd d := by simpa [hdeg] using Nat.not_even_iff_odd.mp hodd
      have hu : ∀ (k : ℕ) (c : ℝ), cs[k]? = some c → c ≤ (1 : ℝ) + 2 * k + 1 := by
        intro k c hk
        have h := hupper k c hk
        simp only [hodd', ite_true] at h
        linarith
      rw [hd, hf]
      simpa using cone_product cs 1 (by omega) a ha.le hlower
        (by simpa only [Nat.cast_one] using hu)
  refine ⟨?_, ?_⟩
  · rcases hcl with ⟨_, _, hfactor⟩
    split at hfactor
    · rw [hfactor.1]
      exact mul_ne_zero hscale hprod
    · have hlinear : (2 * X + 1 : Polynomial ℂ) ≠ 0 := by
        intro hzero
        have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hzero
        norm_num [Polynomial.coeff_one, Polynomial.coeff_X] at h
      rw [hfactor.1]
      exact mul_ne_zero (mul_ne_zero hscale hlinear) hprod
  · intro i _
    rw [hStarCoeff_eq_coeff]
    exact cone_coeff_nonnegative f.natDegree f hcone i

end

end MetaMathlibExt
