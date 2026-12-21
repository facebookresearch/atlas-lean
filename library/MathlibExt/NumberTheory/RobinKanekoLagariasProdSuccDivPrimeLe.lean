/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Primorial
public import MathlibExt.NumberTheory.RobinKanekoLagarias
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpFiveDivLogBoundLt
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
public import MathlibExt.NumberTheory.HarmonicExtensionLogBound
public import MathlibExt.NumberTheory.RobinKanekoLagariasLeastCounterexampleSuperabundant
public import MathlibExt.NumberTheory.RobinExceptionalCount
public import MathlibExt.NumberTheory.RobinAvoidedPrimeBounds
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog
public import MathlibExt.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

/-!
# A Mertens-type bound for a product over the first primes with one prime omitted

This file proves `MetaMathlibExt.prod_succ_div_prime_le`: if $p_\ell$ is the $\ell$-th prime and
$1 \le j \le k + 1$, then
$$\prod_{1 \le \ell \le k+1,\ \ell \ne j} \frac{p_\ell + 1}{p_\ell} \le
\log(p_{k+1}) \exp\Bigl(B - \frac{1}{p_j} + \frac{5}{\log p_{k+1}}\Bigr),$$
where $B$ is the Meissel–Mertens constant.

The proof is elementary. Write $S(n) = \sum_{p \le n} 1/p$ and $M(n) = \sum_{p \le n} \log p / p$.

* Legendre's formula $\log n! = \sum_{p \le n} v_p(n!) \log p$, with
  $n/p - 1 \le v_p(n!) \le n/(p-1)$, $\theta(n) \le n \log 4$, $n! \le n^n$, $n^n/n! \le e^n$ and
  $\sum_p \log p/(p(p-1)) \le 2$, gives $\log n - 3 \le M(n) \le \log n + \log 4$ for $n \ge 1$.
* For a constant $c$ put $G_c(n) = S(n) - \log\log n - (M(n) - \log n + c)/\log n$. Then
  $G_c(n+1) - G_c(n) = (M(n) + c)(1/\log n - 1/\log(n+1)) - (\log\log(n+1) - \log\log n)$,
  so $G_{7/2}$ is nondecreasing and $G_{-\log 4}$ is nonincreasing on $n \ge 2$.
* Hence $G_{7/2}$ converges, which shows that the limit defining $B$ exists, and for every
  $x \ge 2$ we get $S(x) \le \log\log x + B + (\log 4 + 7/2)/\log x \le \log\log x + B + 5/\log x$.
* Finally $(p+1)/p \le e^{1/p}$, and the primes up to $p_{k+1}$ are exactly $p_1, \dots, p_{k+1}$.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 2.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Real

section Helpers

open Finset

/-- `∑_{p ≤ n} 1/p`, as in the definition of `meisselMertensConstant`. -/
private noncomputable def rS (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), 1 / (p : ℝ)

/-- `∑_{p ≤ n} log p / p`. -/
private noncomputable def mS (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), log (p : ℝ) / (p : ℝ)

/-- The monotone quantity `S(n) - log log n - (M(n) - log n + c) / log n`. -/
private noncomputable def gF (c : ℝ) (n : ℕ) : ℝ :=
  rS n - log (log (n : ℝ)) - (mS n - log (n : ℝ) + c) / log (n : ℝ)

private lemma rS_succ (n : ℕ) :
    rS (n + 1) = rS n + if (n + 1).Prime then 1 / ((n : ℝ) + 1) else 0 := by
  rw [rS, rS, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp)]
    push_cast
    ring
  · simp

private lemma mS_succ (n : ℕ) :
    mS (n + 1) = mS n + (rS (n + 1) - rS n) * log ((n : ℝ) + 1) := by
  rw [rS_succ, mS, mS, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp)]
    push_cast
    ring
  · simp

/-- Legendre: `log n! = ∑_{p ≤ n} v_p(n!) log p`. -/
private lemma log_factorial_eq (n : ℕ) :
    log ((Nat.factorial n : ℕ) : ℝ) = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
      ((Nat.factorial n).factorization p : ℝ) * log (p : ℝ) := by
  rw [log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ => by simp)
  intro p hp
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).mp hdvd), hpp⟩

private lemma mS_le (n : ℕ) (hn : 1 ≤ n) : mS n ≤ log (n : ℝ) + log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), log (p : ℝ) ≤
      log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) n)
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
  have hfac : log ((Nat.factorial n : ℕ) : ℝ) ≤ n * log (n : ℝ) := by
    rw [← Real.log_pow]
    apply log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hterm : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
      (n : ℝ) * (log (p : ℝ) / p) - log (p : ℝ) ≤
        ((Nat.factorial n).factorization p : ℝ) * log (p : ℝ) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hlp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 : n / p ≤ (Nat.factorial n).factorization p := by
      rw [Nat.factorization_factorial hpp
        ((Nat.lt_add_one (Nat.log p n)).trans (Nat.lt_add_one _))]
      have hmem : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log p n + 1 + 1) := by
        simp only [Finset.mem_Ico]
        omega
      calc n / p = n / p ^ 1 := by rw [pow_one]
        _ ≤ _ := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have h2 : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
      rw [← Nat.floor_div_eq_div (K := ℝ) n p]
      exact Nat.sub_one_lt_floor _
    have h3 : (n : ℝ) / p - 1 ≤ ((Nat.factorial n).factorization p : ℝ) := by
      have : ((n / p : ℕ) : ℝ) ≤ ((Nat.factorial n).factorization p : ℝ) := by exact_mod_cast h1
      linarith
    calc (n : ℝ) * (log (p : ℝ) / p) - log (p : ℝ) = ((n : ℝ) / p - 1) * log (p : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hlp
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← log_factorial_eq] at hsum
  have h4 : (n : ℝ) * mS n ≤ n * (log (n : ℝ) + log 4) := by
    unfold mS
    nlinarith
  exact le_of_mul_le_mul_left h4 hn0

private lemma log_div_term_le (y : ℝ) (hy : 1 ≤ y) :
    log (y + 1) / ((y + 1) * y) ≤ (2 + log y) / y - (2 + log (y + 1)) / (y + 1) := by
  have hy0 : 0 < y := by linarith
  have hl : log (y + 1) - log y ≤ 1 / y := by
    rw [← log_div (by linarith) hy0.ne']
    have := log_le_sub_one_of_pos (show 0 < (y + 1) / y by positivity)
    have e : (y + 1) / y - 1 = 1 / y := by
      rw [add_div, div_self hy0.ne']
      ring
    linarith
  have key : (2 + log y) / y - (2 + log (y + 1)) / (y + 1) - log (y + 1) / ((y + 1) * y) =
      (2 - (y + 1) * (log (y + 1) - log y)) / ((y + 1) * y) := by
    field_simp
    ring
  have hnum : 0 ≤ 2 - (y + 1) * (log (y + 1) - log y) := by
    have h1 : (y + 1) * (log (y + 1) - log y) ≤ (y + 1) * (1 / y) :=
      mul_le_mul_of_nonneg_left hl (by linarith)
    have e2 : (y + 1) * (1 / y) = 1 + 1 / y := by
      rw [mul_one_div, add_div, div_self hy0.ne']
    have h2 : 1 / y ≤ 1 := by
      rw [div_le_one hy0]
      exact hy
    linarith
  have := div_nonneg hnum (by positivity : (0 : ℝ) ≤ (y + 1) * y)
  linarith

private lemma sum_Icc_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      2 - (2 + log (n : ℝ)) / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hy : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := log_div_term_le (n : ℝ) hy
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith

private lemma sum_primes_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
      log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
  calc _ ≤ ∑ m ∈ Finset.Icc 2 n, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.2.two_le, by omega⟩
        · intro m hm _
          simp only [Finset.mem_Icc] at hm
          have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
          have h2 := log_nonneg (by linarith : (1 : ℝ) ≤ m)
          have h3 : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
          exact div_nonneg h2 h3.le
    _ ≤ 2 - (2 + log (n : ℝ)) / n := sum_Icc_log_div_le n hn
    _ ≤ 2 := by
        have : (0 : ℝ) ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
        have : (0 : ℝ) ≤ (2 + log (n : ℝ)) / n := by positivity
        linarith

private lemma mS_ge (n : ℕ) (hn : 1 ≤ n) : log (n : ℝ) - 3 ≤ mS n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : n * log (n : ℝ) - n ≤ log ((Nat.factorial n : ℕ) : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have hf : (0 : ℝ) < (Nat.factorial n : ℕ) := by exact_mod_cast Nat.factorial_pos n
    have h2 := log_le_log (by positivity) h
    rw [log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h2
    linarith
  have hE := sum_primes_log_div_le n hn
  have hterm : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
      ((Nat.factorial n).factorization p : ℝ) * log (p : ℝ) ≤
        n * (log (p : ℝ) / p) + n * (log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hlp : 0 ≤ log (p : ℝ) := log_nonneg hp1.le
    have h1 : ((Nat.factorial n).factorization p : ℝ) ≤ (n : ℝ) / (p - 1) := by
      have := Nat.factorization_factorial_le_div_pred hpp n
      calc ((Nat.factorial n).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
            exact_mod_cast this
        _ ≤ ((n : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (n : ℝ) / (p - 1) := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 1 ≠ 0 := by linarith
    calc ((Nat.factorial n).factorization p : ℝ) * log (p : ℝ) ≤
          (n : ℝ) / (p - 1) * log (p : ℝ) := mul_le_mul_of_nonneg_right h1 hlp
      _ = _ := by
          field_simp
          ring
  have hsum := Finset.sum_le_sum hterm
  rw [← log_factorial_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h5 := mul_le_mul_of_nonneg_left hE hn0.le
  have h3 : (n : ℝ) * (log (n : ℝ) - 3) ≤ n * mS n := by
    unfold mS
    linarith
  exact le_of_mul_le_mul_left h3 hn0

private lemma gF_succ_sub (c : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    gF c (n + 1) - gF c n = (mS n + c) * (1 / log (n : ℝ) - 1 / log ((n : ℝ) + 1)) -
      (log (log ((n : ℝ) + 1)) - log (log (n : ℝ))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : log (n : ℝ) ≠ 0 := (log_pos (by linarith)).ne'
  have hB : log ((n : ℝ) + 1) ≠ 0 := (log_pos (by linarith)).ne'
  simp only [gF]
  rw [mS_succ]
  push_cast
  field_simp
  ring

private lemma gF_step_ge (c : ℝ) (n : ℕ) (hn : 2 ≤ n) (h : log ((n : ℝ) + 1) ≤ mS n + c) :
    gF c n ≤ gF c (n + 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < log (n : ℝ) := log_pos (by linarith)
  have hAB : log (n : ℝ) < log ((n : ℝ) + 1) := log_lt_log (by linarith) (by linarith)
  have hB : 0 < log ((n : ℝ) + 1) := hA.trans hAB
  have hd : 0 ≤ 1 / log (n : ℝ) - 1 / log ((n : ℝ) + 1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hA hAB.le)
  have hll : log (log ((n : ℝ) + 1)) - log (log (n : ℝ)) ≤
      log ((n : ℝ) + 1) / log (n : ℝ) - 1 := by
    rw [← log_div hB.ne' hA.ne']
    exact log_le_sub_one_of_pos (div_pos hB hA)
  have hm := mul_le_mul_of_nonneg_right h hd
  have he : log ((n : ℝ) + 1) * (1 / log (n : ℝ) - 1 / log ((n : ℝ) + 1)) =
      log ((n : ℝ) + 1) / log (n : ℝ) - 1 := by
    rw [mul_sub, mul_one_div, mul_one_div, div_self hB.ne']
  have := gF_succ_sub c n hn
  linarith

private lemma gF_step_le (c : ℝ) (n : ℕ) (hn : 2 ≤ n) (h : mS n + c ≤ log (n : ℝ)) :
    gF c (n + 1) ≤ gF c n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < log (n : ℝ) := log_pos (by linarith)
  have hAB : log (n : ℝ) < log ((n : ℝ) + 1) := log_lt_log (by linarith) (by linarith)
  have hB : 0 < log ((n : ℝ) + 1) := hA.trans hAB
  have hd : 0 ≤ 1 / log (n : ℝ) - 1 / log ((n : ℝ) + 1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hA hAB.le)
  have hll : 1 - log (n : ℝ) / log ((n : ℝ) + 1) ≤
      log (log ((n : ℝ) + 1)) - log (log (n : ℝ)) := by
    rw [← log_div hB.ne' hA.ne']
    have := one_sub_inv_le_log_of_pos (div_pos hB hA)
    rwa [inv_div] at this
  have hm := mul_le_mul_of_nonneg_right h hd
  have he : log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n : ℝ) + 1)) =
      1 - log (n : ℝ) / log ((n : ℝ) + 1) := by
    rw [mul_sub, mul_one_div, mul_one_div, div_self hA.ne']
  have := gF_succ_sub c n hn
  linarith

private lemma log_succ_le (n : ℕ) (hn : 2 ≤ n) : log ((n : ℝ) + 1) ≤ log (n : ℝ) + 1 / 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
  rw [log_div (by linarith) hn0.ne'] at h
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by
    rw [add_div, div_self hn0.ne']
    ring
  have h2 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
  linarith

private lemma gF_mono_from (x : ℕ) (hx : 2 ≤ x) (n : ℕ) (hn : x ≤ n) :
    gF (7 / 2) x ≤ gF (7 / 2) n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans (gF_step_ge _ n (by omega) ?_)
    have h1 := mS_ge n (by omega)
    have h2 := log_succ_le n (by omega)
    linarith

private lemma log_four_pos : 0 < log (4 : ℝ) := log_pos (by norm_num)

private lemma gF_antitone_from_two (n : ℕ) (hn : 2 ≤ n) :
    gF (-log 4) n ≤ gF (-log 4) 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine (gF_step_le _ n hn ?_).trans ih
    have := mS_le n (by omega)
    linarith

private lemma gF_le_bound (n : ℕ) (hn : 2 ≤ n) : gF (7 / 2) n ≤ gF (-log 4) 2 := by
  refine le_trans ?_ (gF_antitone_from_two n hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < log (n : ℝ) := log_pos (by linarith)
  have := log_four_pos
  have h : (mS n - log (n : ℝ) + -log 4) / log (n : ℝ) ≤
      (mS n - log (n : ℝ) + 7 / 2) / log (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hA.le
  simp only [gF]
  linarith

private lemma tendsto_rS_sub :
    Tendsto (fun n : ℕ => rS n - log (log (n : ℝ))) atTop (𝓝 meisselMertensConstant) := by
  set u : ℕ → ℝ := fun n => gF (7 / 2) (n + 2) with hu
  have hmono : Monotone u :=
    monotone_nat_of_le_succ fun n => gF_step_ge _ (n + 2) (by omega) (by
      have h1 := mS_ge (n + 2) (by omega)
      have h2 := log_succ_le (n + 2) (by omega)
      linarith)
  have hbdd : BddAbove (Set.range u) :=
    ⟨gF (-log 4) 2, by
      rintro _ ⟨n, rfl⟩
      exact gF_le_bound (n + 2) (by omega)⟩
  have hL := tendsto_atTop_ciSup hmono hbdd
  have hlog : Tendsto (fun n : ℕ => log ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hr : Tendsto (fun n : ℕ => (mS (n + 2) - log ((n + 2 : ℕ) : ℝ) + 7 / 2) /
      log ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      ((tendsto_const_nhds (x := log 4 + 7 / 2)).div_atTop hlog)
    · have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hA : 0 < log ((n + 2 : ℕ) : ℝ) := log_pos (by linarith)
      have := mS_ge (n + 2) (by omega)
      exact div_nonneg (by linarith) hA.le
    · have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hA : 0 < log ((n + 2 : ℕ) : ℝ) := log_pos (by linarith)
      have := mS_le (n + 2) (by omega)
      exact div_le_div_of_nonneg_right (by linarith) hA.le
  have h : Tendsto (fun n : ℕ => rS (n + 2) - log (log ((n + 2 : ℕ) : ℝ))) atTop
      (𝓝 (⨆ n, u n)) := by
    have := hL.add hr
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [hu, gF]
    ring
  have h2 : Tendsto (fun n : ℕ => rS n - log (log (n : ℝ))) atTop (𝓝 (⨆ n, u n)) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => rS n - log (log (n : ℝ))) 2).mp h
  have hm : meisselMertensConstant = ⨆ n, u n := h2.limUnder_eq
  rw [hm]
  exact h2

private lemma log_four_lt : log (4 : ℝ) < 3 / 2 := by
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private lemma rS_le (x : ℕ) (hx : 2 ≤ x) :
    rS x ≤ log (log (x : ℝ)) + meisselMertensConstant + 5 / log (x : ℝ) := by
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlx : 0 < log (x : ℝ) := log_pos (by linarith)
  have hev : ∀ᶠ n : ℕ in atTop,
      rS x - log (log (x : ℝ)) - 5 / log (x : ℝ) ≤ rS n - log (log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop x] with n hn
    have h1 := gF_mono_from x hx n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hx hn)
    have hln : 0 < log (n : ℝ) := log_pos (by linarith)
    have hmn := mS_ge n (by omega)
    have hmx := mS_le x (by omega)
    have hl4 := log_four_lt
    have e1 : 0 ≤ (mS n - log (n : ℝ) + 7 / 2) / log (n : ℝ) := div_nonneg (by linarith) hln.le
    have e2 : (mS x - log (x : ℝ) + 7 / 2) / log (x : ℝ) ≤ 5 / log (x : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlx.le
    simp only [gF] at h1
    linarith
  have := ge_of_tendsto tendsto_rS_sub hev
  linarith

/-- The primes up to `p_{k+1}` are exactly `p_1, …, p_{k+1}`. -/
private lemma filter_prime_eq_image (k : ℕ) :
    Finset.filter Nat.Prime (Finset.range (Nat.nth Nat.Prime k + 1)) =
      (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hp, hpp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hpp⟩
    by_contra h
    have h' : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (Nat.count Nat.Prime p) := hsm (by omega)
    rw [Nat.nth_count hpp] at h'
    omega
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.lt_succ_of_le (hsm.monotone (by omega)), Nat.prime_nth_prime i⟩

private lemma sum_Icc_eq_sum_range (k : ℕ) (f : ℕ → ℝ) :
    ∑ ℓ ∈ Finset.Icc 1 (k + 1), f (ℓ - 1) = ∑ i ∈ Finset.range (k + 1), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (k + 1)]
    simp

private lemma sum_nth_eq_rS (k : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 (k + 1), 1 / (Nat.nth Nat.Prime (ℓ - 1) : ℝ) =
      rS (Nat.nth Nat.Prime k) := by
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [sum_Icc_eq_sum_range k (fun i => 1 / (Nat.nth Nat.Prime i : ℝ)), rS,
    filter_prime_eq_image, Finset.sum_image (fun _ _ _ _ h => hsm.injective h)]

end Helpers

/-- **Mertens-type bound for a product over the first primes with one prime omitted.** Let
$p_\ell$ be the $\ell$-th prime ($p_1 = 2$), $\log$ the natural logarithm and $B \approx 0.2615$
the Meissel–Mertens constant. For all natural numbers $k$ and $j$ with $1 \le j \le k + 1$,

$$\prod_{1 \le \ell \le k+1,\ \ell \ne j} \frac{p_\ell + 1}{p_\ell} \le
\log(p_{k+1}) \exp\Bigl(B - \frac{1}{p_j} + \frac{5}{\log p_{k+1}}\Bigr).$$

In the source this constant is called $c_1$, cited there from Tenenbaum's Theorem 1.10.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 2
(`integers-2026-A86-lem-2`). -/
public theorem prod_succ_div_prime_le (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k + 1) :
    ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
        ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) ≤
      log (Nat.nth Nat.Prime k) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
          5 / log (Nat.nth Nat.Prime k)) := by
  have hx2 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
  have hx2' : (2 : ℝ) ≤ Nat.nth Nat.Prime k := by exact_mod_cast hx2
  have hlogx : 0 < log (Nat.nth Nat.Prime k : ℝ) := log_pos (by linarith)
  have hmem : j ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨hj, hjk⟩
  calc ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
        ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1)
      ≤ ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j, exp (1 / (Nat.nth Nat.Prime (ℓ - 1) : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro ℓ _
          positivity
        · intro ℓ _
          have hp : (0 : ℝ) < Nat.nth Nat.Prime (ℓ - 1) := by
            exact_mod_cast (Nat.prime_nth_prime _).pos
          rw [add_div, div_self hp.ne']
          linarith [Real.add_one_le_exp (1 / (Nat.nth Nat.Prime (ℓ - 1) : ℝ))]
    _ = exp (∑ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j, 1 / (Nat.nth Nat.Prime (ℓ - 1) : ℝ)) :=
        (Real.exp_sum _ _).symm
    _ = exp (rS (Nat.nth Nat.Prime k) - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ)) := by
        rw [Finset.sum_erase_eq_sub hmem, sum_nth_eq_rS]
    _ ≤ exp (log (log (Nat.nth Nat.Prime k : ℝ)) + meisselMertensConstant +
          5 / log (Nat.nth Nat.Prime k : ℝ) - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ)) := by
        gcongr
        exact rS_le _ hx2
    _ = _ := by
        rw [show log (log (Nat.nth Nat.Prime k : ℝ)) + meisselMertensConstant +
            5 / log (Nat.nth Nat.Prime k : ℝ) - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) =
            log (log (Nat.nth Nat.Prime k : ℝ)) + (meisselMertensConstant -
              1 / (Nat.nth Nat.Prime (j - 1) : ℝ) + 5 / log (Nat.nth Nat.Prime k : ℝ)) by ring,
          Real.exp_add, Real.exp_log hlogx]

end

end MetaMathlibExt
