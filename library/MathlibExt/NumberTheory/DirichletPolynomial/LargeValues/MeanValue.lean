/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Statements
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean value theorem for Dirichlet polynomials at well-spaced points

We prove the discrete mean value theorem without a logarithmic loss: for $N \ge 1$,
$T \ge 1$ and a $1$-separated finite set $W \subseteq [T_0, T_0 + T]$,
$$\sum_{t \in W} \Bigl|\sum_{N \le n \le 2N} b_n n^{it}\Bigr|^2
  \le C (T + N) \sum_{N \le n \le 2N} |b_n|^2$$
with an absolute constant $C$.

Factoring out $N^{it}$ replaces the sum by $F(t) = \sum_n b_n e^{it\lambda_n}$ with
frequencies $\lambda_n = \log n - \log N \in [0, \log 2]$, so that the derivative
$F'$ has coefficients $i \lambda_n b_n$ of modulus at most $|b_n|$.

* Gallagher's local Sobolev inequality
  ([Gallagher, *A large sieve density estimate near $\sigma = 1$*][gallagher1970largesieve]
  (not read; unverified)): the fundamental theorem of calculus applied to
  $|F|^2$ on $[t - 1, t]$ gives $|F(t)|^2 \le \int_{t-1}^{t} (2|F|^2 + |F'|^2)$. The
  intervals $(t - 1, t]$, $t \in W$, are disjoint, so the sum over $W$ is at most the
  integral of $2|F|^2 + |F'|^2$ over $[T_0 - 1, T_0 + T]$.
* Continuous mean value without a logarithm: the indicator of an interval of length
  $L$ is at most $e^{\pi/4}$ times a Gaussian of width $L_0 = L + N$. The Fourier
  transform of that Gaussian makes the term $(m, n)$ of $|F|^2$ contribute at most
  $L_0 |b_m| |b_n| \exp(-L_0^2 (\log m - \log n)^2 / (4\pi))$, which decays
  geometrically in $|m - n|$ since $|\log m - \log n| \ge |m - n| / (2N)$. Schur's test
  bounds the double sum by $O(L_0 \sum_n |b_n|^2)$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (§1)][guth2024largevalues], who use the classical mean value theorem for Dirichlet polynomials
* [Gallagher, *A large sieve density estimate near $\sigma = 1$*][gallagher1970largesieve]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Finset
open scoped ComplexConjugate Real

-- The frequency $\log n - \log N$ of the term $n$ after factoring out $N^{it}$.
private def freq (N n : ℕ) : ℝ := Real.log n - Real.log N

-- The exponential sum $\sum_{N \le n \le 2N} d_n e^{i t (\log n - \log N)}$.
private def shiftedPoly (N : ℕ) (d : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc N (2 * N), d n * cexp (((freq N n * t : ℝ) : ℂ) * I)

private theorem norm_shiftedPoly_le (N : ℕ) (d : ℕ → ℂ) (t : ℝ) :
    ‖shiftedPoly N d t‖ ≤ ∑ n ∈ Icc N (2 * N), ‖d n‖ := by
  unfold shiftedPoly
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem continuous_shiftedPoly (N : ℕ) (d : ℕ → ℂ) : Continuous (shiftedPoly N d) := by
  unfold shiftedPoly
  fun_prop

private theorem hasDerivAt_shiftedPoly (N : ℕ) (d : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (shiftedPoly N d) (shiftedPoly N (fun n => d n * ((freq N n : ℂ) * I)) t) t := by
  have h : ∀ n ∈ Icc N (2 * N),
      HasDerivAt (fun t : ℝ => d n * cexp (((freq N n * t : ℝ) : ℂ) * I))
        (d n * ((freq N n : ℂ) * I) * cexp (((freq N n * t : ℝ) : ℂ) * I)) t := by
    intro n _
    have h := ((((hasDerivAt_id t).const_mul (freq N n)).ofReal_comp).mul_const I).cexp.const_mul
      (d n)
    exact h.congr_deriv (by simp only [id, mul_one]; ring)
  exact HasDerivAt.fun_sum h

-- The squared modulus of the shifted sum as a double sum.
private theorem norm_sq_shiftedPoly_eq (N : ℕ) (d : ℕ → ℂ) (t : ℝ) :
    ((‖shiftedPoly N d t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Icc N (2 * N), ∑ n ∈ Icc N (2 * N),
      d m * conj (d n) * cexp ((((freq N m - freq N n) * t : ℝ) : ℂ) * I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold shiftedPoly
  rw [map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

-- Logarithms of integers in $[N, 2N]$ are $1/(2N)$-spaced.
private theorem natDist_le_log (N m n : ℕ) (hN : 1 ≤ N) (hm : m ∈ Icc N (2 * N))
    (hn : n ∈ Icc N (2 * N)) :
    (Nat.dist m n : ℝ) ≤ 2 * N * |Real.log m - Real.log n| := by
  wlog h : n ≤ m generalizing m n
  · rw [Nat.dist_comm, abs_sub_comm]
    exact this n m hn hm (by omega)
  have hm0 : (0 : ℝ) < m := by
    have := (mem_Icc.mp hm).1
    exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by
    have := (mem_Icc.mp hn).1
    exact_mod_cast (by omega : 0 < n)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
  rw [Real.log_div hn0.ne' hm0.ne'] at hlog
  have hmle : (m : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Icc.mp hm).2
  have hpos : 0 ≤ Real.log m - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h))
  rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg hpos]
  have h1 : (m : ℝ) - n ≤ m * (Real.log m - Real.log n) := by
    have := mul_le_mul_of_nonneg_left hlog hm0.le
    have e : (m : ℝ) * (n / m - 1) = n - m := by field_simp
    rw [e] at this
    linarith
  nlinarith

-- Each frequency has absolute value at most $1$.
private theorem abs_freq_le (N n : ℕ) (hN : 1 ≤ N) (hn : n ∈ Icc N (2 * N)) :
    |freq N n| ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (N : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hn2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Icc.mp hn).2
  have hn0 : (0 : ℝ) < n := hN0.trans_le hn1
  have hpos : 0 ≤ freq N n := sub_nonneg.mpr (Real.log_le_log hN0 hn1)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hN0)
  rw [Real.log_div hn0.ne' hN0.ne'] at hlog
  have : (n : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
  rw [abs_of_nonneg hpos, freq]
  linarith

-- The Gaussian majorant of the indicator of an interval of length at most $L_0$.
private theorem one_le_exp_mul_gauss {L₀ s t : ℝ} (hL : 0 < L₀) (ht : |t - s| ≤ L₀ / 2) :
    1 ≤ Real.exp (π / 4) * Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.one_le_exp
  have h1 : (t - s) ^ 2 ≤ (L₀ / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h2 : (π / L₀ ^ 2) * (t - s) ^ 2 ≤ π / 4 := by
    calc (π / L₀ ^ 2) * (t - s) ^ 2 ≤ (π / L₀ ^ 2) * (L₀ / 2) ^ 2 := by gcongr
      _ = π / 4 := by field_simp; ring
  linarith

private theorem integrable_gauss (L₀ s : ℝ) (hL : 0 < L₀) :
    Integrable (fun t : ℝ => Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2)) :=
  (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right s

private theorem integrable_gauss_mul_cexp (L₀ s μ : ℝ) (hL : 0 < L₀) :
    Integrable (fun t : ℝ =>
      ((Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2) : ℝ) : ℂ) * cexp (((μ * t : ℝ) : ℂ) * I)) := by
  refine (integrable_gauss L₀ s hL).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

-- The Fourier transform of the Gaussian majorant.
private theorem norm_integral_gauss_mul_cexp_le (L₀ s μ : ℝ) (hL : 0 < L₀) :
    ‖∫ t : ℝ, ((Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2) : ℝ) : ℂ) *
        cexp (((μ * t : ℝ) : ℂ) * I)‖ ≤ L₀ * Real.exp (-(L₀ * μ) ^ 2 / (4 * π)) := by
  have hb : 0 < ((π / L₀ ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  set f : ℝ → ℂ := fun t =>
    ((Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2) : ℝ) : ℂ) * cexp (((μ * t : ℝ) : ℂ) * I) with hf
  have h1 : (∫ t : ℝ, f t) = cexp (((μ * s : ℝ) : ℂ) * I) *
      ∫ x : ℝ, cexp (I * μ * x) * cexp (-((π / L₀ ^ 2 : ℝ) : ℂ) * x ^ 2) := by
    rw [← integral_add_right_eq_self (μ := volume) f s, ← integral_const_mul]
    congr 1
    ext x
    rw [hf]
    simp only
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, fourierIntegral_gaussian hb, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : (π : ℂ) / ((π / L₀ ^ 2 : ℝ) : ℂ) = ((L₀ ^ 2 : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (L₀ : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  have h3 : -(μ : ℂ) ^ 2 / (4 * ((π / L₀ ^ 2 : ℝ) : ℂ)) =
      ((-(L₀ * μ) ^ 2 / (4 * π) : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (L₀ : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  rw [h2, h3, Complex.norm_exp, Complex.ofReal_re,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h4 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [h4, ← Real.sqrt_eq_rpow, Real.sqrt_sq hL.le]

-- The ratio of geometric decay of the off-diagonal terms.
private def offDiagRatio : ℝ := Real.exp (-1 / (16 * π))

private theorem offDiagRatio_nonneg : 0 ≤ offDiagRatio := (Real.exp_pos _).le

private theorem offDiagRatio_lt_one : offDiagRatio < 1 := by
  have := Real.pi_pos
  rw [offDiagRatio, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

-- The constant of the continuous mean value theorem.
private def meanConst : ℝ := Real.exp (π / 4) * (2 / (1 - offDiagRatio))

private theorem meanConst_nonneg : 0 ≤ meanConst :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (by linarith [offDiagRatio_lt_one]))

private theorem gauss_freq_le (N : ℕ) (hN : 1 ≤ N) {L₀ : ℝ} (hL : (N : ℝ) ≤ L₀) {m n : ℕ}
    (hm : m ∈ Icc N (2 * N)) (hn : n ∈ Icc N (2 * N)) :
    Real.exp (-(L₀ * (freq N m - freq N n)) ^ 2 / (4 * π)) ≤ offDiagRatio ^ Nat.dist m n := by
  have hA := natDist_le_log N m n hN hm hn
  have hfreq : freq N m - freq N n = Real.log m - Real.log n := by unfold freq; ring
  rw [hfreq, offDiagRatio, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  set μ := Real.log m - Real.log n
  set k : ℝ := (Nat.dist m n : ℝ) with hk_def
  have hk : k ≤ k ^ 2 := by
    have : Nat.dist m n ≤ Nat.dist m n ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [hk_def]
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have h1 : k ^ 2 ≤ 4 * (N : ℝ) ^ 2 * μ ^ 2 := by
    have := pow_le_pow_left₀ hk0 hA 2
    rw [mul_pow, sq_abs] at this
    nlinarith
  have h2 : (N : ℝ) ^ 2 * μ ^ 2 ≤ L₀ ^ 2 * μ ^ 2 := by gcongr
  have h3 : k ≤ 4 * (L₀ * μ) ^ 2 := by nlinarith
  have hπ := Real.pi_pos
  rw [show k * (-1 / (16 * π)) = -(k / 4) / (4 * π) by field_simp; ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

-- Geometric decay in the distance $|m - n|$ is summable along each row.
private theorem sum_pow_natDist_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (S : Finset ℕ) (m : ℕ) :
    ∑ n ∈ S, ρ ^ Nat.dist m n ≤ 2 / (1 - ρ) := by
  have hsum : Summable (fun k : ℕ => ρ ^ k) := summable_geometric_of_lt_one h0 h1
  have key : ∀ (T : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g T → ∑ n ∈ T, ρ ^ g n ≤ (1 - ρ)⁻¹ := by
    intro T g hg
    rw [← Finset.sum_image hg, ← tsum_geometric_of_lt_one h0 h1]
    exact hsum.sum_le_tsum _ (fun i _ => pow_nonneg h0 i)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => m ≤ n)]
  have e1 : ∑ n ∈ S with m ≤ n, ρ ^ Nat.dist m n = ∑ n ∈ S with m ≤ n, ρ ^ (n - m) :=
    sum_congr rfl fun n hn => by rw [Nat.dist_eq_sub_of_le (mem_filter.mp hn).2]
  have e2 : ∑ n ∈ S with ¬ m ≤ n, ρ ^ Nat.dist m n = ∑ n ∈ S with ¬ m ≤ n, ρ ^ (m - n) :=
    sum_congr rfl fun n hn => by
      have := (mem_filter.mp hn).2
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
  rw [e1, e2]
  have i1 := key (S.filter (fun n => m ≤ n)) (fun n => n - m) (fun a ha b hb hab => by
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    omega)
  have i2 := key (S.filter (fun n => ¬ m ≤ n)) (fun n => m - n) (fun a ha b hb hab => by
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    omega)
  have : 2 / (1 - ρ) = (1 - ρ)⁻¹ + (1 - ρ)⁻¹ := by ring
  linarith

-- Schur's test for the kernel $\rho^{|m - n|}$.
private theorem sum_sum_mul_pow_natDist_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (S : Finset ℕ)
    (x : ℕ → ℝ) :
    ∑ m ∈ S, ∑ n ∈ S, x m * x n * ρ ^ Nat.dist m n ≤ 2 / (1 - ρ) * ∑ n ∈ S, x n ^ 2 := by
  have hpair : ∀ m n, x m * x n * ρ ^ Nat.dist m n ≤
      x m ^ 2 * ρ ^ Nat.dist m n / 2 + x n ^ 2 * ρ ^ Nat.dist n m / 2 := by
    intro m n
    rw [Nat.dist_comm n m]
    have := mul_nonneg (sq_nonneg (x m - x n)) (pow_nonneg h0 (Nat.dist m n))
    nlinarith
  have e : ∑ m ∈ S, ∑ n ∈ S, x n ^ 2 * ρ ^ Nat.dist n m / 2 =
      ∑ m ∈ S, ∑ n ∈ S, x m ^ 2 * ρ ^ Nat.dist m n / 2 := Finset.sum_comm
  calc ∑ m ∈ S, ∑ n ∈ S, x m * x n * ρ ^ Nat.dist m n
      ≤ ∑ m ∈ S, ∑ n ∈ S, (x m ^ 2 * ρ ^ Nat.dist m n / 2 + x n ^ 2 * ρ ^ Nat.dist n m / 2) :=
        sum_le_sum fun m _ => sum_le_sum fun n _ => hpair m n
    _ = ∑ m ∈ S, x m ^ 2 * ∑ n ∈ S, ρ ^ Nat.dist m n := by
        simp only [sum_add_distrib, e, ← two_mul, mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
        ring
    _ ≤ ∑ m ∈ S, x m ^ 2 * (2 / (1 - ρ)) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sum_pow_natDist_le h0 h1 S m)
          (sq_nonneg _)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_comm _ _

-- The continuous mean value theorem without a logarithmic loss.
private theorem integral_norm_sq_shiftedPoly_le (N : ℕ) (hN : 1 ≤ N) (d : ℕ → ℂ) (a L : ℝ)
    (hL : 0 ≤ L) :
    ∫ t in a..a + L, ‖shiftedPoly N d t‖ ^ 2 ≤
      meanConst * (L + N) * ∑ n ∈ Icc N (2 * N), ‖d n‖ ^ 2 := by
  set S := Icc N (2 * N) with hS
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L₀ := L + N with hL₀
  have hL₀pos : 0 < L₀ := by linarith
  set s := a + L / 2 with hs
  set φ : ℝ → ℝ := fun t => Real.exp (-(π / L₀ ^ 2) * (t - s) ^ 2)
  have hφint : Integrable φ := integrable_gauss L₀ s hL₀pos
  have hPc := continuous_shiftedPoly N d
  have hint : Integrable (fun t => φ t * ‖shiftedPoly N d t‖ ^ 2) := by
    refine hφint.mul_bdd (c := (∑ n ∈ S, ‖d n‖) ^ 2) (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_shiftedPoly_le N d t) 2
  have step1 : ∫ t in a..a + L, ‖shiftedPoly N d t‖ ^ 2 ≤
      ∫ t in a..a + L, Real.exp (π / 4) * (φ t * ‖shiftedPoly N d t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun t => ‖shiftedPoly N d t‖ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.exp (π / 4) * (φ t * ‖shiftedPoly N d t‖ ^ 2)
        ).intervalIntegrable _ _)
    intro t ht
    have h1 := one_le_exp_mul_gauss (t := t) (s := s) hL₀pos (by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2])
    calc ‖shiftedPoly N d t‖ ^ 2 = 1 * ‖shiftedPoly N d t‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp (π / 4) * φ t) * ‖shiftedPoly N d t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  have step2 : ∫ t in a..a + L, Real.exp (π / 4) * (φ t * ‖shiftedPoly N d t‖ ^ 2) ≤
      ∫ t, Real.exp (π / 4) * (φ t * ‖shiftedPoly N d t‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun t => by positivity)
  have hterm : ∀ m n : ℕ, Integrable (fun t : ℝ =>
      (φ t : ℂ) * cexp ((((freq N m - freq N n) * t : ℝ) : ℂ) * I)) :=
    fun m n => integrable_gauss_mul_cexp L₀ s _ hL₀pos
  have hc : ((∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ S, ∑ n ∈ S, d m * conj (d n) *
      ∫ t : ℝ, (φ t : ℂ) * cexp ((((freq N m - freq N n) * t : ℝ) : ℂ) * I) := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ t, ((φ t * ‖shiftedPoly N d t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ S, ∑ n ∈ S,
        d m * conj (d n) * ((φ t : ℂ) * cexp ((((freq N m - freq N n) * t : ℝ) : ℂ) * I)) := by
      intro t
      rw [Complex.ofReal_mul, norm_sq_shiftedPoly_eq, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun n _ => (hterm m n).const_mul _))]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => (hterm m n).const_mul _)]
    refine sum_congr rfl fun n _ => ?_
    exact integral_const_mul _ _
  have hnn : 0 ≤ ∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 := integral_nonneg fun t => by positivity
  have step3 : ∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 ≤
      L₀ * ∑ m ∈ S, ∑ n ∈ S, ‖d m‖ * ‖d n‖ * offDiagRatio ^ Nat.dist m n := by
    calc ∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 = ‖((∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ m ∈ S, ∑ n ∈ S, d m * conj (d n) *
          ∫ t : ℝ, (φ t : ℂ) * cexp ((((freq N m - freq N n) * t : ℝ) : ℂ) * I)‖ := by rw [hc]
      _ ≤ ∑ m ∈ S, ∑ n ∈ S, ‖d m‖ * ‖d n‖ * (L₀ * offDiagRatio ^ Nat.dist m n) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
            (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_))
          rw [norm_mul, norm_mul, Complex.norm_conj]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (norm_integral_gauss_mul_cexp_le L₀ s _ hL₀pos).trans
            (mul_le_mul_of_nonneg_left (gauss_freq_le N hN (by linarith) hm hn) hL₀pos.le)
      _ = L₀ * ∑ m ∈ S, ∑ n ∈ S, ‖d m‖ * ‖d n‖ * offDiagRatio ^ Nat.dist m n := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          ring
  have step4 :=
    sum_sum_mul_pow_natDist_le offDiagRatio_nonneg offDiagRatio_lt_one S (fun n => ‖d n‖)
  rw [integral_const_mul] at step2
  have hE := (Real.exp_pos (π / 4)).le
  calc ∫ t in a..a + L, ‖shiftedPoly N d t‖ ^ 2
      ≤ Real.exp (π / 4) * ∫ t, φ t * ‖shiftedPoly N d t‖ ^ 2 := step1.trans step2
    _ ≤ Real.exp (π / 4) * (L₀ * (2 / (1 - offDiagRatio) * ∑ n ∈ S, ‖d n‖ ^ 2)) := by
        gcongr
        exact step3.trans (mul_le_mul_of_nonneg_left step4 hL₀pos.le)
    _ = meanConst * (L + N) * ∑ n ∈ S, ‖d n‖ ^ 2 := by
        rw [meanConst, hL₀]
        ring

-- Gallagher's local Sobolev inequality on an interval of length $1$.
private theorem norm_sq_le_integral {F F' : ℝ → ℂ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF' : Continuous F') (t₀ : ℝ) :
    ‖F t₀‖ ^ 2 ≤ ∫ t in (t₀ - 1)..t₀, (2 * ‖F t‖ ^ 2 + ‖F' t‖ ^ 2) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hg : ∀ t, HasDerivAt (fun x => ‖F x‖ ^ 2) (2 * inner ℝ (F t) (F' t)) t :=
    fun t => (hF t).norm_sq
  have hg'c : Continuous fun t => 2 * inner ℝ (F t) (F' t) :=
    continuous_const.mul (hFc.inner hF')
  have hAint : ∀ x y, IntervalIntegrable (fun t => ‖F t‖ ^ 2 + ‖F' t‖ ^ 2) volume x y :=
    fun x y => (by fun_prop : Continuous fun t => ‖F t‖ ^ 2 + ‖F' t‖ ^ 2).intervalIntegrable x y
  have hF2 : ∀ x y, IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x y :=
    fun x y => (by fun_prop : Continuous fun t => ‖F t‖ ^ 2).intervalIntegrable x y
  have hF'2 : ∀ x y, IntervalIntegrable (fun t => ‖F' t‖ ^ 2) volume x y :=
    fun x y => (by fun_prop : Continuous fun t => ‖F' t‖ ^ 2).intervalIntegrable x y
  set A := ∫ t in (t₀ - 1)..t₀, (‖F t‖ ^ 2 + ‖F' t‖ ^ 2) with hA
  have key : ∀ x ∈ Set.Icc (t₀ - 1) t₀, ‖F t₀‖ ^ 2 ≤ ‖F x‖ ^ 2 + A := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
      (hg'c.intervalIntegrable x t₀)
    have h1 : ∫ y in x..t₀, 2 * inner ℝ (F y) (F' y) ≤
        ∫ y in x..t₀, (‖F y‖ ^ 2 + ‖F' y‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hx.2 (hg'c.intervalIntegrable _ _) (hAint _ _)
      intro y _
      have := real_inner_le_norm (F y) (F' y)
      nlinarith [sq_nonneg (‖F y‖ - ‖F' y‖)]
    have h2 : ∫ y in x..t₀, (‖F y‖ ^ 2 + ‖F' y‖ ^ 2) ≤ A :=
      intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (ae_of_all _ fun y => by positivity) (hAint _ _)
    linarith
  have hint := intervalIntegral.integral_mono_on (show t₀ - 1 ≤ t₀ by linarith)
    intervalIntegrable_const ((hF2 _ _).add intervalIntegrable_const) key
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hF2 _ _)
    intervalIntegrable_const, intervalIntegral.integral_const] at hint
  rw [intervalIntegral.integral_add ((hF2 _ _).const_mul 2) (hF'2 _ _),
    intervalIntegral.integral_const_mul]
  rw [hA, intervalIntegral.integral_add (hF2 _ _) (hF'2 _ _)] at hint
  simp only [sub_sub_cancel, one_smul] at hint
  linarith

-- Integrals over the unit intervals to the left of $1$-separated points add up.
private theorem sum_integral_le_integral {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t)
    {W : Finset ℝ} {T₀ T : ℝ} (hT : 0 ≤ T) (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T))
    (hsep : Separated W 1) :
    ∑ t ∈ W, ∫ x in (t - 1)..t, h x ≤ ∫ x in (T₀ - 1)..(T₀ + T), h x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have e : ∀ t ∈ W, ∫ x in (t - 1)..t, h x = ∫ x in Set.Ioc (t - 1) t, h x :=
    fun t _ => intervalIntegral.integral_of_le (by linarith)
  rw [sum_congr rfl e, ← integral_biUnion_finset W (fun _ _ => measurableSet_Ioc) ?_
    (fun _ _ => hc.integrableOn_Ioc)]
  · apply setIntegral_mono_set hc.integrableOn_Ioc (ae_of_all _ h0)
    apply Filter.Eventually.of_forall
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioc] at hx
    obtain ⟨t, ht, hx1, hx2⟩ := hx
    have := hW t ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro t₁ h₁ t₂ h₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have := hsep t₁ h₁ t₂ h₂ hne
    simp only [Set.mem_Ioc] at hx1 hx2
    rcases le_abs.mp this with h | h <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]

-- The modulus of a Dirichlet polynomial is that of the shifted exponential sum.
private theorem norm_dirichlet_eq_norm_shiftedPoly (N : ℕ) (hN : 1 ≤ N) (b : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖ = ‖shiftedPoly N b t‖ := by
  have : ∑ n ∈ Icc N (2 * N), b n * (n : ℂ) ^ (I * t) =
      cexp (((Real.log N * t : ℝ) : ℂ) * I) * shiftedPoly N b t := by
    unfold shiftedPoly
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (mem_Icc.mp hn).1
      exact_mod_cast (by omega : n ≠ 0)
    rw [cpow_def_of_ne_zero hn0, ← Complex.natCast_log, freq, mul_left_comm (cexp _),
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Mean value theorem at well-spaced points.** There is an absolute constant $C$ such
that for every natural number $N \ge 1$, all complex coefficients $b_n$, all reals $T_0$ and
$T \ge 1$ and every finite set $W \subseteq [T_0, T_0 + T]$ of reals any two of which are at
distance at least $1$,
$$\sum_{t \in W} \Bigl|\sum_{N \le n \le 2N} b_n n^{it}\Bigr|^2
  \le C (T + N) \sum_{N \le n \le 2N} |b_n|^2.$$
The constant does not depend on $N$, $T_0$, $T$ or $W$; in particular there is no factor
$\log N$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1)][guth2024largevalues], which uses the classical mean value theorem for Dirichlet
polynomials. -/
public theorem meanValueBound : MeanValueBound := by
  refine ⟨6 * meanConst, fun N b T₀ T W hN hT hW hsep => ?_⟩
  set S := Icc N (2 * N) with hS
  set b' : ℕ → ℂ := fun n => b n * ((freq N n : ℂ) * I) with hb'
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hderiv : ∀ t, HasDerivAt (shiftedPoly N b) (shiftedPoly N b' t) t :=
    hasDerivAt_shiftedPoly N b
  have hPc := continuous_shiftedPoly N b
  have hP'c := continuous_shiftedPoly N b'
  have h1 : ∑ t ∈ W, ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * t)‖ ^ 2 =
      ∑ t ∈ W, ‖shiftedPoly N b t‖ ^ 2 :=
    sum_congr rfl fun t _ => by rw [norm_dirichlet_eq_norm_shiftedPoly N hN b t]
  have h2 : ∑ t ∈ W, ‖shiftedPoly N b t‖ ^ 2 ≤
      ∑ t ∈ W, ∫ x in (t - 1)..t, (2 * ‖shiftedPoly N b x‖ ^ 2 + ‖shiftedPoly N b' x‖ ^ 2) :=
    sum_le_sum fun t _ => norm_sq_le_integral hderiv hP'c t
  have h3 := sum_integral_le_integral
    (h := fun x => 2 * ‖shiftedPoly N b x‖ ^ 2 + ‖shiftedPoly N b' x‖ ^ 2)
    (by fun_prop) (fun x => by positivity) (by linarith) hW hsep
  have h4 : ∫ x in (T₀ - 1)..(T₀ + T), (2 * ‖shiftedPoly N b x‖ ^ 2 + ‖shiftedPoly N b' x‖ ^ 2) =
      2 * (∫ x in (T₀ - 1)..(T₀ + T), ‖shiftedPoly N b x‖ ^ 2) +
        ∫ x in (T₀ - 1)..(T₀ + T), ‖shiftedPoly N b' x‖ ^ 2 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => 2 * ‖shiftedPoly N b x‖ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => ‖shiftedPoly N b' x‖ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have e : T₀ - 1 + (T + 1) = T₀ + T := by ring
  have h5 := integral_norm_sq_shiftedPoly_le N hN b (T₀ - 1) (T + 1) (by linarith)
  have h6 := integral_norm_sq_shiftedPoly_le N hN b' (T₀ - 1) (T + 1) (by linarith)
  rw [e, ← hS] at h5 h6
  have h7 : ∑ n ∈ S, ‖b' n‖ ^ 2 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 := by
    refine sum_le_sum fun n hn => ?_
    rw [hb']
    simp only
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_freq_le N n hN hn))
  have hC := meanConst_nonneg
  have hSb : 0 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  have h8 : meanConst * (T + 1 + N) * ∑ n ∈ S, ‖b' n‖ ^ 2 ≤
      meanConst * (T + 1 + N) * ∑ n ∈ S, ‖b n‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 := mul_nonneg (mul_nonneg hC hSb) (show 0 ≤ T + N - 1 by linarith)
  rw [h1]
  linarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
