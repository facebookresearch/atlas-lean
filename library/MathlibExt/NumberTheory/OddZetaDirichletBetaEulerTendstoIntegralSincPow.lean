/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.Analysis.Ramanujan.Part1Ch7DirichletBeta
public import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerDirichletBetaTwoMulAddOne
public import MathlibExt.NumberTheory.OddZetaDirichletBetaEuler
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.SineIntegral

/-!
# Integrals of powers of `sin x / x`

This module proves `MetaMathlibExt.tendsto_integral_sinc_pow`: for every `k ≥ 1`,
`∫₀^R (sin x / x)^k dx` tends, as `R → ∞`, to
`π / (2^k (k-1)!) · ∑_{i ≤ ⌊k/2⌋} (-1)^i C(k,i) (k - 2i)^(k-1)`.

## Proof

Expanding `sin x = (e^{ix} - e^{-ix}) / (2i)` gives explicit functions `g p`, the real parts of
`(2i)^{-k} ∑_j (-1)^j C(k,j) (i (k - 2j))^p e^{i (k - 2j) x}`, with `g 0 = sin^k` and
`g p' = g (p + 1)`. The forward-difference identity `∑_j (-1)^j C(k,j) (k - 2j)^p = 0` for
`p < k` gives `g p 0 = 0` for `p < k`. Integrating by parts `k - 1` times (the boundary terms
vanish at `0` by the mean value theorem, and at infinity because every `g p` is bounded)
reduces the integral to `∫₀^R g (k-1) x / x dx / (k-1)!`. This is a combination of the sine
integrals `Si((k - 2j) R)`, which tend to `(π/2) sign (k - 2j)` by the Dirichlet integral.
Pairing `j` with `k - j` gives the stated sum.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry
open MathlibExt.Analysis.Ramanujan.Part1Ch7.DirichletBeta

section Helpers

open Filter Finset Set Topology MeasureTheory MathlibExt.Analysis.SineIntegral

/-- Near `0`, a function of a derivative chain whose first `m` members vanish at `0` is
`O(x^m)`. -/
private lemma chain_bound_near_zero (m : ℕ) : ∀ g : ℕ → ℝ → ℝ,
    (∀ p x, HasDerivAt (g p) (g (p + 1) x) x) → (∀ p, ∃ B, ∀ x, |g p x| ≤ B) →
    (∀ p < m, g p 0 = 0) → ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |g 0 x| ≤ C * x ^ m := by
  induction m with
  | zero =>
    intro g _ hb _
    obtain ⟨B, hB⟩ := hb 0
    exact ⟨B, (abs_nonneg _).trans (hB 0), fun x _ => by simpa using hB x⟩
  | succ m ih =>
    intro g hd hb h0
    obtain ⟨C, hC0, hC⟩ := ih (fun p => g (p + 1)) (fun p x => hd (p + 1) x)
      (fun p => hb (p + 1)) (fun p hp => h0 (p + 1) (by omega))
    have hC' : ∀ x ∈ Icc (0 : ℝ) 1, |g 1 x| ≤ C * x ^ m := hC
    refine ⟨C, hC0, fun x hx => ?_⟩
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g 0) (f' := g 1)
      (a := 0) (b := x) (C := C * x ^ m)
      (fun t _ => (hd 0 t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact (hC' t ⟨ht.1, ht.2.le.trans hx.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2.le m) hC0))
      x ⟨hx.1, le_rfl⟩
    rw [h0 0 (by omega), sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc |g 0 x| ≤ C * x ^ m * x := hmv
      _ = C * x ^ (m + 1) := by ring

/-- The quotient `g 0 x / x ^ m` is bounded on `(0, ∞)`. -/
private lemma chain_quot_bound (m : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ p x, HasDerivAt (g p) (g (p + 1) x) x) (hb : ∀ p, ∃ B, ∀ x, |g p x| ≤ B)
    (h0 : ∀ p < m, g p 0 = 0) : ∃ M, ∀ x, 0 < x → |g 0 x / x ^ m| ≤ M := by
  obtain ⟨C, -, hC⟩ := chain_bound_near_zero m g hd hb h0
  obtain ⟨B, hB⟩ := hb 0
  refine ⟨max C B, fun x hx => ?_⟩
  have hxm : 0 < x ^ m := pow_pos hx m
  rw [abs_div, abs_of_pos hxm, div_le_iff₀ hxm]
  rcases le_or_gt x 1 with h1 | h1
  · exact (hC x ⟨hx.le, h1⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxm.le)
  · have h1m : 1 ≤ x ^ m := one_le_pow₀ h1.le
    calc |g 0 x| ≤ max C B := (hB x).trans (le_max_right _ _)
      _ ≤ max C B * x ^ m :=
        le_mul_of_one_le_right ((abs_nonneg _).trans ((hB x).trans (le_max_right _ _))) h1m

/-- The quotient `g 0 x / x ^ m` is integrable on `[0, R]`. -/
private lemma chain_quot_intervalIntegrable (m : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ p x, HasDerivAt (g p) (g (p + 1) x) x) (hb : ∀ p, ∃ B, ∀ x, |g p x| ≤ B)
    (h0 : ∀ p < m, g p 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x => g 0 x / x ^ m) volume 0 R := by
  obtain ⟨M, hM⟩ := chain_quot_bound m g hd hb h0
  have hcont : Continuous (g 0) := continuous_iff_continuousAt.2 fun x => (hd 0 x).continuousAt
  have hco : ContinuousOn (fun x => g 0 x / x ^ m) (Ioc 0 R) :=
    hcont.continuousOn.div (continuous_pow m).continuousOn fun x hx => pow_ne_zero _ hx.1.ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hco.aestronglyMeasurable measurableSet_Ioc) M ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs]
    exact hM x hx.1

/-- One integration by parts. -/
private lemma chain_ibp (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ p x, HasDerivAt (g p) (g (p + 1) x) x) (hb : ∀ p, ∃ B, ∀ x, |g p x| ≤ B)
    (h0 : ∀ p ≤ n + 1, g p 0 = 0) {R : ℝ} (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, g 0 x / x ^ (n + 2) =
      ((∫ x in (0 : ℝ)..R, g 1 x / x ^ (n + 1)) - g 0 R / R ^ (n + 1)) / (n + 1) := by
  have hint0 := chain_quot_intervalIntegrable (n + 2) g hd hb (fun p hp => h0 p (by omega)) hR.le
  have hint1 : IntervalIntegrable (fun x => g 1 x / x ^ (n + 1)) volume 0 R :=
    chain_quot_intervalIntegrable (n + 1) (fun p => g (p + 1)) (fun p x => hd (p + 1) x)
      (fun p => hb (p + 1)) (fun p hp => h0 (p + 1) (by omega)) hR.le
  obtain ⟨C, -, hC⟩ := chain_bound_near_zero (n + 2) g hd hb (fun p hp => h0 p (by omega))
  have hcont : ContinuousOn (fun x => g 0 x / x ^ (n + 1)) (Icc 0 R) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [ContinuousWithinAt, zero_pow (by omega), div_zero]
      have hlin : Tendsto (fun y : ℝ => C * y) (𝓝[Icc 0 R] 0) (𝓝 0) := by
        have h : Tendsto (fun y : ℝ => C * y) (𝓝 0) (𝓝 (C * 0)) :=
          (continuous_const.mul continuous_id).tendsto (0 : ℝ)
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
        with y hy hy1
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy0 _), div_le_iff₀ (pow_pos hy0 _)]
        calc |g 0 y| ≤ C * y ^ (n + 2) := hC y ⟨hy.1, (mem_Iio.mp hy1).le⟩
          _ = C * y * y ^ (n + 1) := by ring
    · exact ((hd 0 x).continuousAt.div (continuous_pow _).continuousAt
        (pow_ne_zero _ hx0.ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo 0 R, HasDerivAt (fun x => g 0 x / x ^ (n + 1))
      (g 1 x / x ^ (n + 1) - (n + 1) * (g 0 x / x ^ (n + 2))) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    refine ((hd 0 x).fun_div (hasDerivAt_pow (n + 1) x) (pow_ne_zero _ hx0)).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont hderiv
    (hint1.sub (hint0.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint0.const_mul _),
    intervalIntegral.integral_const_mul, zero_pow (by omega), div_zero, sub_zero] at hftc
  rw [eq_div_iff (by positivity)]
  linarith

/-- The induction: `k - 1` integrations by parts. -/
private lemma chain_tendsto (n : ℕ) : ∀ g : ℕ → ℝ → ℝ,
    (∀ p x, HasDerivAt (g p) (g (p + 1) x) x) → (∀ p, ∃ B, ∀ x, |g p x| ≤ B) →
    (∀ p ≤ n, g p 0 = 0) → ∀ L : ℝ,
    Tendsto (fun R => ∫ x in (0 : ℝ)..R, g n x / x) atTop (𝓝 L) →
    Tendsto (fun R => ∫ x in (0 : ℝ)..R, g 0 x / x ^ (n + 1)) atTop
      (𝓝 (L / n.factorial)) := by
  induction n with
  | zero =>
    intro g _ _ _ L hL
    simpa using hL
  | succ n ih =>
    intro g hd hb h0 L hL
    have h1 := ih (fun p => g (p + 1)) (fun p x => hd (p + 1) x) (fun p => hb (p + 1))
      (fun p hp => h0 (p + 1) (by omega)) L hL
    obtain ⟨B, hB⟩ := hb 0
    have hbd : Tendsto (fun R : ℝ => g 0 R / R ^ (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) atTop (𝓝 B)).div_atTop
          (tendsto_pow_atTop (n := n + 1) (by omega)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR _)]
      exact div_le_div_of_nonneg_right (hB R) (pow_pos hR _).le
    have hlim := (h1.sub hbd).div_const ((n : ℝ) + 1)
    have heq : (L / n.factorial - 0) / ((n : ℝ) + 1) = L / ((n + 1).factorial : ℕ) := by
      rw [sub_zero, Nat.factorial_succ]
      push_cast
      field_simp
    rw [heq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (chain_ibp n g hd hb h0 hR).symm

/-- The frequency `k - 2j`. -/
private noncomputable def freq (k j : ℕ) : ℝ := (k : ℝ) - 2 * j

/-- The coefficient `(-1)^j C(k,j) (k - 2j)^p`. -/
private noncomputable def coef (k p j : ℕ) : ℝ := (-1) ^ j * (k.choose j : ℝ) * freq k j ^ p

/-- The `p`-th derivative of `sin^k`, as a complex exponential sum. -/
private noncomputable def chainC (k p : ℕ) (x : ℝ) : ℂ :=
  ((2 * Complex.I) ^ k)⁻¹ * Complex.I ^ p *
    ∑ j ∈ range (k + 1), (coef k p j : ℂ) * Complex.exp (Complex.I * freq k j * x)

private lemma hasDerivAt_exp_I_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * c * y))
      (Complex.I * c * Complex.exp (Complex.I * c * x)) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * c)).cexp
  refine h.congr_deriv ?_
  simp only [id, Complex.ofReal_one, mul_one]
  ring

private lemma chainC_hasDerivAt (k p : ℕ) (x : ℝ) :
    HasDerivAt (chainC k p) (chainC k (p + 1) x) x := by
  have h : HasDerivAt (fun y : ℝ => ∑ j ∈ range (k + 1),
      (coef k p j : ℂ) * Complex.exp (Complex.I * freq k j * y))
      (∑ j ∈ range (k + 1),
        (coef k p j : ℂ) * (Complex.I * freq k j * Complex.exp (Complex.I * freq k j * x))) x :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_I_mul (freq k j) x).const_mul _
  refine (h.const_mul (((2 * Complex.I) ^ k)⁻¹ * Complex.I ^ p)).congr_deriv ?_
  simp only [chainC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coef, pow_succ]
  push_cast
  ring

private lemma chainC_re_hasDerivAt (k p : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (chainC k p y).re) (chainC k (p + 1) x).re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (chainC_hasDerivAt k p x)
  exact this

private lemma chainC_zero (k : ℕ) (x : ℝ) : chainC k 0 x = ((Real.sin x ^ k : ℝ) : ℂ) := by
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsin : ((Real.sin x : ℝ) : ℂ) =
      (-Complex.exp (-(Complex.I * x)) + Complex.exp (Complex.I * x)) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, eq_div_iff h2I, show -(Complex.I * x) = -x * Complex.I by ring,
      show Complex.I * x = x * Complex.I by ring]
    linear_combination Complex.I * Complex.two_sin (x : ℂ) +
      (Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) * Complex.I_mul_I
  rw [Complex.ofReal_pow, hsin, div_pow, add_pow, chainC, pow_zero, mul_one, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_sub hjk]
  have he : Complex.exp (j * -(Complex.I * x)) * Complex.exp ((k - j) * (Complex.I * x)) =
      Complex.exp (Complex.I * freq k j * x) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [freq]
    push_cast
    ring
  rw [mul_assoc ((-1 : ℂ) ^ j), he]
  simp only [coef, pow_zero, mul_one]
  push_cast
  ring

private lemma sum_coef_eq_zero {k p : ℕ} (hp : p < k) : ∑ j ∈ range (k + 1), coef k p j = 0 := by
  have hdeg1 : (Polynomial.C (k : ℝ) - 2 * Polynomial.X).natDegree ≤ 1 := by
    compute_degree
  have hdeg : ((Polynomial.C (k : ℝ) - 2 * Polynomial.X) ^ p).natDegree < k :=
    lt_of_le_of_lt (Polynomial.natDegree_pow_le_of_le p hdeg1) (by omega)
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Pi.zero_apply] at h
  have hsum : ∑ j ∈ range (k + 1), coef k p j = (-1) ^ k * ∑ j ∈ range (k + 1),
      (-1) ^ (k - j) * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
    simp only [coef, freq, Nat.add_sub_cancel_left]
    have ht : ((-1 : ℝ) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add]
    linear_combination (-((-1 : ℝ) ^ j * ((j + t).choose j : ℝ) *
      (((j + t : ℕ) : ℝ) - 2 * j) ^ p)) * ht
  rw [hsum, h, mul_zero]

private lemma chainC_at_zero {k p : ℕ} (hp : p < k) : chainC k p 0 = 0 := by
  simp only [chainC, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, sum_coef_eq_zero hp, Complex.ofReal_zero, mul_zero]

private lemma chainC_bound (k p : ℕ) : ∃ B, ∀ x, |(chainC k p x).re| ≤ B := by
  refine ⟨‖((2 * Complex.I) ^ k)⁻¹ * Complex.I ^ p‖ * ∑ j ∈ range (k + 1), |coef k p j|,
    fun x => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [chainC, norm_mul]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (freq k j : ℂ) * (x : ℂ) = ((freq k j * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma chainC_top_re (n : ℕ) (x : ℝ) :
    (chainC (n + 1) n x).re = (2 ^ (n + 1))⁻¹ *
      ∑ j ∈ range (n + 1 + 1), coef (n + 1) n j * Real.sin (freq (n + 1) j * x) := by
  have hc : ((2 * Complex.I) ^ (n + 1))⁻¹ * Complex.I ^ n =
      ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
    have h2 : ((2 : ℂ) ^ (n + 1))⁻¹ * 2 ^ (n + 1) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero))]
    push_cast
    linear_combination (Complex.I ^ 2 * Complex.I ^ n) * h2 + Complex.I ^ n * Complex.I_sq
  rw [chainC, hc, mul_assoc, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Complex.I * (freq (n + 1) j : ℂ) * (x : ℂ) =
      ((freq (n + 1) j * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

private lemma sin_mul_div_eq (f x : ℝ) (hx : x ≠ 0) :
    Real.sin (f * x) / x = f * Real.sinc (x * f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hx hf), mul_comm x f]
    field_simp

private lemma coef_reflect {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    coef k (k - 1) (k - j) = -coef k (k - 1) j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨s, hs⟩ : ∃ s, j + t = s + 1 := ⟨j + t - 1, by omega⟩
  have hf : freq (j + t) t = -freq (j + t) j := by
    simp only [freq]
    push_cast
    ring
  simp only [coef, Nat.add_sub_cancel_left, hf]
  rw [Nat.choose_symm_add, neg_pow, show j + t - 1 = s by omega]
  have h1 : (-1 : ℝ) ^ j * (-1) ^ t = (-1) ^ (s + 1) := by rw [← pow_add, hs]
  have h2 : (-1 : ℝ) ^ (s + 1) * (-1) ^ s = -1 := by
    rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]
    norm_num
  have h3 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (((j + t).choose t : ℝ) * freq (j + t) j ^ s) *
    (((-1) ^ j * (-1) ^ s) * h1 + (-1) ^ j * h2 - ((-1) ^ t * (-1) ^ s) * h3)

private lemma sum_coef_sign {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), coef k (k - 1) j * Real.sign (freq k j) =
      2 * ∑ i ∈ range (k / 2 + 1), coef k (k - 1) i := by
  set e : ℕ → ℝ := fun j => if 2 * j ≤ k then coef k (k - 1) j else 0 with he
  have hterm : ∀ j ∈ range (k + 1),
      coef k (k - 1) j * Real.sign (freq k j) = e j + e (k - j) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [he]
    rcases lt_trichotomy (2 * j) k with h | h | h
    · have hpos : 0 < freq k j := by
        have : ((2 * j : ℕ) : ℝ) < k := by exact_mod_cast h
        push_cast at this
        simp only [freq]
        linarith
      rw [Real.sign_of_pos hpos, ite_eq_left h.le, ite_eq_right (by omega)]
      ring
    · have h0 : freq k j = 0 := by
        have : ((2 * j : ℕ) : ℝ) = k := by exact_mod_cast h
        push_cast at this
        simp only [freq]
        linarith
      have hc0 : coef k (k - 1) j = 0 := by
        simp only [coef, h0]
        rw [zero_pow (by omega), mul_zero]
      rw [show k - j = j by omega, ite_eq_left h.le, hc0, h0, Real.sign_zero]
      ring
    · have hneg : freq k j < 0 := by
        have : (k : ℝ) < ((2 * j : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this
        simp only [freq]
        linarith
      rw [Real.sign_of_neg hneg, ite_eq_right (by omega), ite_eq_left (by omega),
        coef_reflect hk hjk]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h2 : ∑ j ∈ range (k + 1), e (k - j) = ∑ j ∈ range (k + 1), e j := by
    simpa using Finset.sum_range_reflect e (k + 1)
  rw [h2, ← two_mul, he, ← Finset.sum_filter]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Helpers

/-- **Integrals of powers of $\sin x / x$.** For every natural number $k \ge 1$, the improper
integral $\lim_{R \to \infty} \int_0^R (\sin x / x)^k \, dx$ exists and
$$
\lim_{R \to \infty} \int_0^R \Bigl(\frac{\sin x}{x}\Bigr)^k dx =
\frac{\pi}{2^k (k-1)!} \sum_{i=0}^{\lfloor k/2 \rfloor} (-1)^i \binom{k}{i} (k-2i)^{k-1}.
$$

For $k = 1$ the integral converges only conditionally, hence the limit over $R$.

Source: Jan W. H. Swanepoel, *A Short Simple Probabilistic Proof of a Well Known Identity
and the Derivation of Related New Identities Involving the Bernoulli Numbers and the Euler
Numbers*, INTEGERS 25 (2025), Article A50, Theorem 1 (`integers-2025-A50-thm-1`). -/
public theorem tendsto_integral_sinc_pow (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k) Filter.atTop
      (nhds (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
        (2 ^ k * ((k - 1).factorial : ℝ)))))
    := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set L : ℝ := (2 ^ (n + 1))⁻¹ * ∑ j ∈ Finset.range (n + 1 + 1),
    coef (n + 1) n j * (Real.pi / 2 * Real.sign (freq (n + 1) j)) with hLdef
  have hint : ∀ R : ℝ, 0 ≤ R → ∫ x in (0 : ℝ)..R, (chainC (n + 1) n x).re / x =
      (2 ^ (n + 1))⁻¹ * ∑ j ∈ Finset.range (n + 1 + 1),
        coef (n + 1) n j * MathlibExt.Analysis.SineIntegral.sineIntegral (freq (n + 1) j * R) := by
    intro R hR
    rw [intervalIntegral.integral_congr_ae (g := fun x => (2 ^ (n + 1))⁻¹ *
      ∑ j ∈ Finset.range (n + 1 + 1),
        coef (n + 1) n j * (freq (n + 1) j * Real.sinc (x * freq (n + 1) j))) ?_]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, MathlibExt.Analysis.SineIntegral.integral_mul_sinc]
      · intro j _
        exact (continuous_const.mul (continuous_const.mul
          (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))).intervalIntegrable
            _ _
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le hR] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      rw [chainC_top_re, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, sin_mul_div_eq _ _ hx0]
  have hL : Filter.Tendsto (fun R => ∫ x in (0 : ℝ)..R, (chainC (n + 1) n x).re / x)
      Filter.atTop (nhds L) := by
    refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds.mul (tendsto_finsetSum _
      fun j _ => tendsto_const_nhds.mul
        (MathlibExt.Analysis.SineIntegral.tendsto_sineIntegral_mul_atTop (freq (n + 1) j))))
    filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    exact (hint R hR).symm
  have hfin := chain_tendsto n (fun p x => (chainC (n + 1) p x).re)
    (fun p x => chainC_re_hasDerivAt (n + 1) p x) (fun p => chainC_bound (n + 1) p)
    (fun p hp => by simp [chainC_at_zero (show p < n + 1 by omega)]) L hL
  have hfun : (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ (n + 1)) =
      fun R : ℝ => ∫ x in (0 : ℝ)..R, (chainC (n + 1) 0 x).re / x ^ (n + 1) := by
    funext R
    congr 1
    funext x
    rw [chainC_zero, Complex.ofReal_re, div_pow]
  rw [hfun]
  convert hfin using 2
  have hp := sum_coef_sign (k := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hp
  have hL' : ∑ j ∈ Finset.range (n + 1 + 1),
      coef (n + 1) n j * (Real.pi / 2 * Real.sign (freq (n + 1) j)) =
      Real.pi / 2 * ∑ j ∈ Finset.range (n + 1 + 1),
        coef (n + 1) n j * Real.sign (freq (n + 1) j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hLdef, hL', hp, Nat.add_sub_cancel]
  simp only [coef, freq]
  field_simp

end

end MetaMathlibExt
