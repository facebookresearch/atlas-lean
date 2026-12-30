/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import MathlibExt.Probability.Statistics.SteinLemma

/-!
# The Tracy–Widom limit of the trace-normalized largest Wishart eigenvalue

Patterson, Price and Reich's Theorem 2: for an `m × n` matrix `M` with independent standard
Gaussian entries, the trace-normalized largest eigenvalue `L' = m n λ₁ / Σᵢ λᵢ` of `X = M Mᵀ`,
centered by `μ = (√(n - 1) + √m)²` and scaled by
`σ = (√(n - 1) + √m) (1/√(n - 1) + 1/√m)^{1/3}`, converges in distribution to the Tracy–Widom
law of order one as `m, n → ∞` with `n / m → γ ≥ 1`.

## Main results

* `WantedExt.Biology.TraceNormalizedWishartWanted.trace_normalized_largest_eigenvalue_tracyWidom` :
  the limit law, with the Tracy–Widom distribution function
  `F₁(s) = exp (-(1/2) ∫ₛ^∞ (q x + (x - s) q x ²) dx)` written through the Hastings–McLeod
  solution `q` of Painlevé II.

## Proof

The limit of the unnormalized eigenvalue `λ₁` is proved here too, as a private step.

* Eigenvalue law. Integration by parts gives recursions for the joint moments of the traces
  `tr X ^ k`. The density `∏_{i < j} |xᵢ - xⱼ| ∏ᵢ xᵢ ^ b e ^ (-xᵢ / 2)` satisfies the same
  recursions, and moments determine these laws, so for `n - m = 2 b + 1` the distribution function
  of `λ₁` is a normalized integral of this density over a cube.
* Determinant. For `m` even and `n - m` odd, the product of the distribution functions of `λ₁` for
  the sizes `(m, n)` and `(m + 1, n + 1)` is one determinant built from Laguerre functions. Its
  logarithmic derivative in the threshold is the value at zero of the solution of a linear equation
  on bounded continuous functions.
* Edge scaling. Contour integrals show that the rescaled Laguerre functions converge, with an
  exponential bound, to the Airy function. The linear equations converge to an equation with the
  Airy kernel, whose solution is expressed through `q` by uniqueness for Painlevé II with the given
  behaviour at infinity. So the product of the two distribution functions converges to `F₁ ²`.
* All sizes. The distribution function of `λ₁` is symmetric and antitone in `(m, n)`, which
  sandwiches its square between two such products.
* Trace normalization. By Chebyshev's inequality `Σᵢⱼ Mᵢⱼ² / (m n) - 1` has order `(m n) ^ (-1/2)`,
  while `μ / σ` is of smaller order than `(m n) ^ (1/2)`. So the two centered and scaled statistics
  differ by a quantity that tends to zero in probability, and the limit law is the same.

Sources: N. Patterson, A. L. Price and D. Reich, "Population structure and eigenanalysis",
PLoS Genet. 2 (2006), e190, Theorem 2; I. M. Johnstone, "On the distribution of the largest
eigenvalue in principal components analysis", Ann. Statist. 29 (2001), 295–327, Theorem 1.1;
C. A. Tracy and H. Widom, "On orthogonal and symplectic matrix ensembles", Comm. Math. Phys.
177 (1996), 727–754 (the order-one law `F₁`); S. P. Hastings and J. B. McLeod, "A boundary value
problem associated with the second Painlevé transcendent and the Korteweg–de Vries equation",
Arch. Rational Mech. Anal. 73 (1980), 31–51.
-/

set_option linter.style.longFile 8300

namespace WantedExt.Biology.TraceNormalizedWishartWanted

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The integrand of the contour integral for the Airy function, on the line of abscissa `δ`. -/
private noncomputable def aker (δ x u : ℝ) : ℂ :=
  Complex.exp ((δ + u * Complex.I) ^ 3 / 3 - x * (δ + u * Complex.I))

/-- The moments of the Airy integrand. -/
private noncomputable def amom (n : ℕ) (δ x : ℝ) : ℂ :=
    ∫ u : ℝ, (δ + u * Complex.I) ^ n * aker δ x u

/-- The Airy function. -/
private noncomputable def airy (x : ℝ) : ℝ := (amom 0 1 x).re / (2 * Real.pi)

/-- The derivative of the Airy function. -/
private noncomputable def airyD (x : ℝ) : ℝ := -(amom 1 1 x).re / (2 * Real.pi)

private theorem norm_aker (δ x u : ℝ) :
    ‖aker δ x u‖ = Real.exp (δ ^ 3 / 3 - δ * u ^ 2 - x * δ) := by
  have h : ((δ : ℂ) + u * Complex.I) ^ 3 / 3 - x * (δ + u * Complex.I) =
      ((δ ^ 3 / 3 - δ * u ^ 2 - x * δ : ℝ) : ℂ) +
        ((δ ^ 2 * u - u ^ 3 / 3 - x * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((δ : ℂ) * u ^ 2 + u ^ 3 * Complex.I / 3) * Complex.I_sq
  rw [aker, Complex.norm_exp, h]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring_nf

private theorem gauss_poly (n : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ, (c + |u|) ^ n * Real.exp (-(2 * b) * u ^ 2) ≤
      C * Real.exp (-b * u ^ 2) := by
  refine ⟨n.factorial * Real.exp (c + 1 / (4 * b)), by positivity, fun u => ?_⟩
  have h0 : 0 ≤ c + |u| := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c + |u|) h0 n
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : |u| ≤ 1 / (4 * b) + b * u ^ 2 := by
    have h3 : 0 ≤ b * (|u| - 1 / (2 * b)) ^ 2 := by positivity
    have h4 : b * (|u| - 1 / (2 * b)) ^ 2 = b * |u| ^ 2 - |u| + 1 / (4 * b) := by
      field_simp; ring
    rw [h4, sq_abs] at h3
    linarith
  calc (c + |u|) ^ n * Real.exp (-(2 * b) * u ^ 2)
      ≤ (Real.exp (c + |u|) * n.factorial) * Real.exp (-(2 * b) * u ^ 2) := by gcongr
    _ = n.factorial * Real.exp (c + |u| + -(2 * b) * u ^ 2) := by
        rw [Real.exp_add (c + |u|)]; ring
    _ ≤ n.factorial * Real.exp (c + 1 / (4 * b) + -b * u ^ 2) := by
        gcongr ?_ * Real.exp ?_
        linarith
    _ = _ := by rw [Real.exp_add (c + 1 / (4 * b))]; ring

private theorem norm_line_le (δ u : ℝ) : ‖(δ : ℂ) + u * Complex.I‖ ≤ |δ| + |u| := by
  refine (norm_add_le _ _).trans ?_
  simp

private theorem aker_bound (n : ℕ) {δ₀ : ℝ} (hδ : 0 < δ₀) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, 0 ≤ C ∧ ∀ δ x u : ℝ, δ₀ / 2 ≤ δ → δ ≤ 2 * δ₀ → |x| ≤ X →
      ‖(δ + u * Complex.I) ^ n * aker δ x u‖ ≤ C * Real.exp (-(δ₀ / 4) * u ^ 2) := by
  obtain ⟨C, hC, h⟩ := gauss_poly n (b := δ₀ / 4) (c := 2 * δ₀) (by positivity) (by positivity)
  refine ⟨Real.exp ((2 * δ₀) ^ 3 / 3 + X * (2 * δ₀)) * C, by positivity, fun δ x u h1 h2 h3 => ?_⟩
  have hδ' : 0 < δ := by linarith
  rw [norm_mul, norm_pow, norm_aker]
  have h4 : ‖(δ : ℂ) + u * Complex.I‖ ≤ 2 * δ₀ + |u| := by
    refine (norm_line_le δ u).trans ?_
    rw [abs_of_pos hδ']; linarith
  have h5 : δ ^ 3 / 3 - δ * u ^ 2 - x * δ ≤
      ((2 * δ₀) ^ 3 / 3 + X * (2 * δ₀)) + -(2 * (δ₀ / 4)) * u ^ 2 := by
    have e1 : δ ^ 3 ≤ (2 * δ₀) ^ 3 := by gcongr
    have e2 : -x * δ ≤ X * (2 * δ₀) := by
      have : -x ≤ X := (neg_le_abs x).trans h3
      nlinarith
    have e3 : δ₀ / 2 * u ^ 2 ≤ δ * u ^ 2 := by gcongr
    linarith
  calc ‖(δ : ℂ) + u * Complex.I‖ ^ n * Real.exp (δ ^ 3 / 3 - δ * u ^ 2 - x * δ)
      ≤ (2 * δ₀ + |u|) ^ n * Real.exp (((2 * δ₀) ^ 3 / 3 + X * (2 * δ₀)) +
          -(2 * (δ₀ / 4)) * u ^ 2) := by gcongr
    _ = Real.exp ((2 * δ₀) ^ 3 / 3 + X * (2 * δ₀)) *
          ((2 * δ₀ + |u|) ^ n * Real.exp (-(2 * (δ₀ / 4)) * u ^ 2)) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp ((2 * δ₀) ^ 3 / 3 + X * (2 * δ₀)) * (C * Real.exp (-(δ₀ / 4) * u ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (h u) (Real.exp_pos _).le
    _ = _ := by ring

private theorem aker_cont (n : ℕ) (δ x : ℝ) :
    Continuous fun u : ℝ => (δ + u * Complex.I) ^ n * aker δ x u := by
  unfold aker; fun_prop

private theorem aker_int (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Integrable fun u : ℝ => (δ + u * Complex.I) ^ n * aker δ x u := by
  obtain ⟨C, -, h⟩ := aker_bound n hδ (abs_nonneg x)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := δ / 4) (by positivity)).const_mul C)
    (aker_cont n δ x).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  exact h δ x u (by linarith) (by linarith) le_rfl

private theorem hasDerivAt_amom (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun x => amom n δ x) (-amom (n + 1) δ x) x := by
  obtain ⟨C, hC, h⟩ := aker_bound (n + 1) hδ (X := |x| + 1) (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun x u => ((δ : ℂ) + u * Complex.I) ^ n * aker δ x u)
    (F' := fun x u => -(((δ : ℂ) + u * Complex.I) ^ (n + 1) * aker δ x u))
    (bound := fun u => C * Real.exp (-(δ / 4) * u ^ 2)) (x₀ := x) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (aker_cont n δ y).aestronglyMeasurable) (aker_int n hδ x)
    (aker_cont (n + 1) δ x).neg.aestronglyMeasurable
    (ae_of_all _ fun u y hy => ?_)
    ((integrable_exp_neg_mul_sq (b := δ / 4) (by positivity)).const_mul C)
    (ae_of_all _ fun u y _ => ?_)
  · have := key.2
    rwa [integral_neg] at this
  · rw [norm_neg]
    refine h δ y u (by linarith) (by linarith) ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub y x
    linarith
  · have h1 : HasDerivAt (fun y : ℝ => ((δ : ℂ) + u * Complex.I) ^ 3 / 3 -
        (y : ℂ) * (δ + u * Complex.I)) (-(1 * ((δ : ℂ) + u * Complex.I))) y :=
      ((hasDerivAt_id y).ofReal_comp.mul_const _).const_sub _
    have h2 := (h1.cexp).const_mul (((δ : ℂ) + u * Complex.I) ^ n)
    refine h2.congr_deriv ?_
    rw [aker]; ring

private theorem hasDerivAt_aker_u (δ x u : ℝ) :
    HasDerivAt (fun u => aker δ x u)
      (Complex.I * (((δ : ℂ) + u * Complex.I) ^ 2 * aker δ x u - x * aker δ x u)) u := by
  have h0 : HasDerivAt (fun u : ℝ => (δ : ℂ) + (u : ℂ) * Complex.I) (1 * Complex.I) u :=
    ((hasDerivAt_id u).ofReal_comp.mul_const _).const_add _
  have h1 : HasDerivAt (fun u : ℝ => ((δ : ℂ) + u * Complex.I) ^ 3 / 3 - x * (δ + u * Complex.I))
      (Complex.I * (((δ : ℂ) + u * Complex.I) ^ 2 - x)) u :=
    (((h0.pow 3).div_const 3).sub (h0.const_mul (x : ℂ))).congr_deriv (by push_cast; ring)
  refine h1.cexp.congr_deriv ?_
  rw [aker]; ring

private theorem amom_two {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : amom 2 δ x = x * amom 0 δ x := by
  have i2 := aker_int 2 hδ x
  have i0 : Integrable fun u : ℝ => aker δ x u := by simpa using aker_int 0 hδ x
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_aker_u δ x)
    ((i2.sub (i0.const_mul (x : ℂ))).const_mul Complex.I) i0
  rw [integral_const_mul, integral_sub i2 (i0.const_mul _), integral_const_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [sub_eq_zero] at h'
  simpa [amom] using h'

private theorem hasDerivAt_amom_delta {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun δ => amom 0 δ x) 0 δ := by
  obtain ⟨C2, hC2, h2⟩ := aker_bound 2 hδ (X := |x|) (by positivity)
  obtain ⟨C0, hC0, h0⟩ := aker_bound 0 hδ (X := |x|) (by positivity)
  have i2 := aker_int 2 hδ x
  have i0 : Integrable fun u : ℝ => aker δ x u := by simpa using aker_int 0 hδ x
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun (δ : ℝ) u => ((δ : ℂ) + u * Complex.I) ^ 0 * aker δ x u)
    (F' := fun (δ : ℝ) u => ((δ : ℂ) + u * Complex.I) ^ 2 * aker δ x u - x * aker δ x u)
    (bound := fun u => (C2 + |x| * C0) * Real.exp (-(δ / 4) * u ^ 2)) (x₀ := δ)
    (Metric.ball_mem_nhds δ (half_pos hδ))
    (Eventually.of_forall fun y => (aker_cont 0 y x).aestronglyMeasurable) (aker_int 0 hδ x)
    (i2.sub (i0.const_mul (x : ℂ))).aestronglyMeasurable
    (ae_of_all _ fun u y hy => ?_)
    ((integrable_exp_neg_mul_sq (b := δ / 4) (by positivity)).const_mul _)
    (ae_of_all _ fun u y _ => ?_)
  · have h3 := key.2
    rw [integral_sub i2 (i0.const_mul _), integral_const_mul] at h3
    have h4 := amom_two hδ x
    simp only [amom, pow_zero, one_mul] at h4
    rw [h4, sub_self] at h3
    exact h3
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have e2 := h2 y x u (by linarith) (by linarith) le_rfl
    have e0 := h0 y x u (by linarith) (by linarith) le_rfl
    rw [pow_zero, one_mul] at e0
    calc _ ≤ ‖((y : ℂ) + u * Complex.I) ^ 2 * aker y x u‖ + ‖(x : ℂ) * aker y x u‖ :=
          norm_sub_le _ _
      _ ≤ C2 * Real.exp (-(δ / 4) * u ^ 2) + |x| * (C0 * Real.exp (-(δ / 4) * u ^ 2)) := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
      _ = _ := by ring
  · have h0 : HasDerivAt (fun y : ℝ => (y : ℂ) + (u : ℂ) * Complex.I) 1 y :=
      (hasDerivAt_id y).ofReal_comp.add_const _
    have h1 : HasDerivAt (fun y : ℝ => ((y : ℂ) + u * Complex.I) ^ 3 / 3 -
        x * (y + u * Complex.I)) (((y : ℂ) + u * Complex.I) ^ 2 - x) y :=
      (((h0.pow 3).div_const 3).sub (h0.const_mul (x : ℂ))).congr_deriv (by push_cast; ring)
    simp only [pow_zero, one_mul]
    refine h1.cexp.congr_deriv ?_
    rw [aker]; ring

private theorem amom_zero_eq {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (x : ℝ) :
    amom 0 δ x = amom 0 δ' x := by
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun δ => amom 0 δ x) (fun y hy => ?_) (fun y hy => ?_) hδ hδ'
  · exact (hasDerivAt_amom_delta hy x).differentiableAt.differentiableWithinAt
  · have h := (hasDerivAt_amom_delta hy x).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioi 0)
    rw [h.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
    ext; simp

private theorem airy_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : airy x = (amom 0 δ x).re / (2 * Real.pi) :=
    by
  rw [airy, amom_zero_eq one_pos hδ]

private theorem hasDerivAt_airy (x : ℝ) : HasDerivAt airy (airyD x) x := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_amom 0 one_pos x)).div_const (2 * Real.pi)
  refine h.congr_deriv ?_
  simp [airyD]

private theorem hasDerivAt_airyD (x : ℝ) : HasDerivAt airyD (x * airy x) x := by
  have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_amom 1 one_pos x)).neg).div_const (2 * Real.pi)
  refine h.congr_deriv ?_
  rw [amom_two one_pos]
  simp [airy]; ring

private theorem amom_le (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x, ‖amom n 1 x‖ ≤ C * Real.exp (-x) := by
  obtain ⟨C, hC, h⟩ := aker_bound n one_pos (X := 0) le_rfl
  have hi := (integrable_exp_neg_mul_sq (b := (1 : ℝ) / 4) (by norm_num)).const_mul C
  refine ⟨∫ u : ℝ, C * Real.exp (-(1 / 4) * u ^ 2), by positivity, fun x => ?_⟩
  rw [amom, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun u => ?_)
  have h1 := h 1 0 u (by norm_num) (by norm_num) (by simp)
  rw [norm_mul, norm_aker] at h1 ⊢
  have e : (1 : ℝ) ^ 3 / 3 - 1 * u ^ 2 - x * 1 = (1 ^ 3 / 3 - 1 * u ^ 2 - 0 * 1) + -x := by ring
  rw [e, Real.exp_add, ← mul_assoc]
  gcongr

private theorem airy_le : ∃ C, 0 ≤ C ∧ ∀ x, |airy x| ≤ C * Real.exp (-x) ∧
    |airyD x| ≤ C * Real.exp (-x) := by
  obtain ⟨C0, h0, H0⟩ := amom_le 0
  obtain ⟨C1, h1, H1⟩ := amom_le 1
  have hp : (1 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
  refine ⟨C0 + C1, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [airy, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine (div_le_self (abs_nonneg _) hp).trans ((Complex.abs_re_le_norm _).trans
      ((H0 x).trans ?_))
    gcongr; linarith
  · rw [airyD, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine (div_le_self (abs_nonneg _) hp).trans ((Complex.abs_re_le_norm _).trans
      ((H1 x).trans ?_))
    gcongr; linarith

/-- The reciprocal of the leading Airy asymptotics. -/
private noncomputable def airyG (s : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) * Real.exp (2 / 3 * s ^ (3 / 2 : ℝ))

private theorem airyG_pos {s : ℝ} (hs : 0 < s) : 0 < airyG s := by
  unfold airyG; have := Real.pi_pos; positivity

private theorem rpow_gap {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    2 / 3 * x ^ (3 / 2 : ℝ) + (y - x) * Real.sqrt x ≤ 2 / 3 * y ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e : ∀ z : ℝ, 0 < z → z ^ (3 / 2 : ℝ) = Real.sqrt z ^ 3 := fun z hz => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  rw [e x hx0, e y hy0]
  set a := Real.sqrt x
  set b := Real.sqrt y
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt hxy
  have e1 : x = a ^ 2 := (Real.sq_sqrt hx0.le).symm
  have e2 : y = b ^ 2 := (Real.sq_sqrt hy0.le).symm
  rw [e1, e2]
  have h : 0 ≤ (b - a) ^ 2 * (2 * b + a) := by
    have : 0 ≤ b := ha.trans hab
    positivity
  nlinarith [h]

private theorem airyG_growth {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    airyG x * Real.exp (y - x) ≤ airyG y := by
  have hx0 : 0 < x := by linarith
  have h1 := rpow_gap hx hxy
  have h2 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have h3 : y - x ≤ (y - x) * Real.sqrt x := by nlinarith
  have := Real.pi_pos
  have hy0 : 0 < y := by linarith
  unfold airyG
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  gcongr
  linarith

private theorem tendsto_airyG : Tendsto airyG atTop atTop := by
  have h : Tendsto (fun y : ℝ => airyG 1 * Real.exp (y - 1)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul_atTop
      (airyG_pos one_pos)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 1] with y hy using airyG_growth le_rfl hy

private theorem decay_bound {f f' : ℝ → ℝ} {x K c : ℝ} (hc : 0 < c)
    (hf : ∀ y ≥ x, HasDerivAt f (f' y) y)
    (hb : ∀ y ≥ x, |f' y| ≤ K * Real.exp (-c * (y - x))) {y : ℝ} (hy : x ≤ y) :
    |f y - f x| ≤ K / c := by
  have hK : 0 ≤ K := by have := (abs_nonneg _).trans (hb x le_rfl); simpa using this
  have hB : ∀ y, HasDerivAt (fun y => K / c * (1 - Real.exp (-c * (y - x))))
      (K * Real.exp (-c * (y - x))) y := fun y => by
    have h1 : HasDerivAt (fun y => -c * (y - x)) (-c * 1) y :=
      ((hasDerivAt_id y).sub_const x).const_mul (-c)
    refine ((h1.exp.const_sub 1).const_mul (K / c)).congr_deriv ?_
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := x) (b := y)
    (f := fun y => f y - f x) (f' := f') (B := fun y => K / c * (1 - Real.exp (-c * (y - x))))
    (B' := fun y => K * Real.exp (-c * (y - x)))
    (fun z hz => ((hf z hz.1).sub_const (f x)).continuousAt.continuousWithinAt)
    (fun z hz => ((hf z hz.1).sub_const (f x)).hasDerivWithinAt) (by simp)
    (fun z => hB z) (fun z hz => by simpa using hb z hz.1)
    (Set.right_mem_Icc.mpr hy)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have : 0 ≤ K / c := by positivity
  nlinarith [Real.exp_pos (-c * (y - x))]

private theorem linear_zero {d e c : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt d (e t) t)
    (he : ∀ t ∈ Set.Icc a b, HasDerivAt e (c t * d t) t)
    (hc : ∀ t ∈ Set.Icc a b, |c t| ≤ K) (h1 : d b = 0) (h2 : e b = 0) : d a = 0 := by
  have hN : ∀ t ∈ Set.Icc a b, HasDerivAt
      (fun t => (d t ^ 2 + e t ^ 2) * Real.exp ((1 + K) * t))
      ((2 * d t * e t + 2 * e t * (c t * d t)) * Real.exp ((1 + K) * t) +
        (d t ^ 2 + e t ^ 2) * (Real.exp ((1 + K) * t) * (1 + K))) t := fun t ht => by
    have h3 : HasDerivAt (fun t => (1 + K) * t) (1 + K) t := by
      simpa using (hasDerivAt_id t).const_mul (1 + K)
    refine ((((hd t ht).pow 2).add ((he t ht).pow 2)).mul h3.exp).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    push_cast; ring
  have hm : MonotoneOn (fun t => (d t ^ 2 + e t ^ 2) * Real.exp ((1 + K) * t)) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hN t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hN t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(hN t ht').deriv]
    have hk := abs_le.mp (hc t ht')
    have h4 : 0 ≤ 2 * d t * e t + 2 * e t * (c t * d t) + (d t ^ 2 + e t ^ 2) * (1 + K) := by
      have h5 : 0 ≤ 1 + K := by linarith [abs_nonneg (c t), hc t ht']
      rcases le_total 0 (d t * e t) with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr hk.1) h, sq_nonneg (d t - e t),
          mul_nonneg h5 (sq_nonneg (d t - e t))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) (neg_nonneg.mpr h),
          mul_nonneg h5 (sq_nonneg (d t + e t))]
    have h6 := mul_nonneg h4 (Real.exp_pos ((1 + K) * t)).le
    linarith
  have h7 := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [h1, h2] at h7
  have h8 : d a ^ 2 + e a ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos h (Real.exp_pos ((1 + K) * a))
    norm_num at h7
    linarith
  nlinarith [sq_nonneg (d a), sq_nonneg (e a)]

private theorem pii_unique_near {q1 q2 p1 p2 : ℝ → ℝ} {T : ℝ}
    (h1 : ∀ t > T, HasDerivAt q1 (p1 t) t) (h1' :
        ∀ t > T, HasDerivAt p1 (t * q1 t + 2 * q1 t ^ 3) t)
    (h2 : ∀ t > T, HasDerivAt q2 (p2 t) t) (h2' :
        ∀ t > T, HasDerivAt p2 (t * q2 t + 2 * q2 t ^ 3) t)
    (a1 : Tendsto (fun s => q1 s * airyG s) atTop (𝓝 1))
    (a2 : Tendsto (fun s => q2 s * airyG s) atTop (𝓝 1)) :
    ∃ T1, T < T1 ∧ ∀ t ≥ T1, q1 t = q2 t := by
  have hr : Tendsto (fun s => (q1 s * airyG s) / (q2 s * airyG s) - 1) atTop (𝓝 0) := by
    simpa using (a1.div a2 one_ne_zero).sub_const 1
  have ev := ((((((a1.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) one_lt_two)).and
    (a2.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) one_lt_two))).and
    (hr.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos))).and
    (tendsto_airyG.eventually_ge_atTop 10)).and (eventually_ge_atTop (1 : ℝ))).and
    (eventually_gt_atTop T))
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp ev
  refine ⟨T1, (hT1 T1 le_rfl).2, ?_⟩
  set r : ℝ → ℝ := fun t => q1 t / q2 t - 1 with hrdef
  have pos : ∀ t ≥ T1, 0 < airyG t := fun t ht => by have := (hT1 t ht).1.1.2; linarith
  have hq2 : ∀ t ≥ T1, 1 / (2 * airyG t) ≤ q2 t ∧ q2 t ≤ 2 / airyG t := fun t ht => by
    have h := (hT1 t ht).1.1.1.1.2
    have hp := pos t ht
    constructor
    · rw [div_le_iff₀ (by positivity)]; linarith [h.1]
    · rw [le_div_iff₀ hp]; exact h.2.le
  have hq1 : ∀ t ≥ T1, 0 ≤ q1 t ∧ q1 t ≤ 2 / airyG t := fun t ht => by
    have h := (hT1 t ht).1.1.1.1.1
    have hp := pos t ht
    constructor
    · by_contra hn
      push Not at hn
      nlinarith [h.1]
    · rw [le_div_iff₀ hp]; exact h.2.le
  have q2pos : ∀ t ≥ T1, 0 < q2 t := fun t ht =>
    lt_of_lt_of_le (by have := pos t ht; positivity) (hq2 t ht).1
  have r1 : ∀ t ≥ T1, |r t| ≤ 1 := fun t ht => by
    have h := (hT1 t ht).1.1.1.2
    have hp := (pos t ht).ne'
    rw [mul_div_mul_right _ _ hp] at h
    exact abs_le.mpr ⟨h.1.le, h.2.le⟩
  have rlim : Tendsto r atTop (𝓝 0) := by
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop T1] with t ht
    rw [mul_div_mul_right _ _ (pos t ht).ne']
  set W : ℝ → ℝ := fun t => p1 t * q2 t - q1 t * p2 t with hW
  have dW : ∀ t ≥ T1, HasDerivAt W (2 * q1 t * q2 t ^ 3 * (r t * (r t + 2))) t := fun t ht => by
    have h0 := (hT1 t ht).2
    refine (((h1' t h0).mul (h2 t h0)).sub ((h1 t h0).mul (h2' t h0))).congr_deriv ?_
    have := (q2pos t ht).ne'
    simp only [hrdef]; field_simp; ring
  have dr : ∀ t ≥ T1, HasDerivAt r (W t / q2 t ^ 2) t := fun t ht => by
    have h0 := (hT1 t ht).2
    exact ((h1 t h0).div (h2 t h0) (q2pos t ht).ne').sub_const 1
  have G1 : ∀ x ≥ T1, ∀ y ≥ x, airyG x * Real.exp (y - x) ≤ airyG y := fun x hx y hy =>
    airyG_growth (hT1 x hx).1.2 hy
  have step : ∀ m : ℝ, 0 ≤ m → (∀ t ≥ T1, |r t| ≤ m) → ∀ t ≥ T1, |r t| ≤ m / 2 := by
    intro m hm hrm
    have bW' : ∀ x ≥ T1, ∀ y ≥ x, |2 * q1 y * q2 y ^ 3 * (r y * (r y + 2))| ≤
        96 * m / airyG x ^ 4 * Real.exp (-4 * (y - x)) := fun x hx y hy => by
      have hy1 : y ≥ T1 := le_trans hx hy
      have hp := pos y hy1
      have hpx := pos x hx
      have b1 := hq1 y hy1
      have b2 := (hq2 y hy1).2
      have b3 := (q2pos y hy1).le
      have b4 : |r y * (r y + 2)| ≤ m * 3 := by
        rw [abs_mul]
        have : |r y + 2| ≤ 3 := by
          have := abs_le.mp (r1 y hy1)
          rw [abs_le]; constructor <;> linarith
        exact mul_le_mul (hrm y hy1) this (abs_nonneg _) hm
      rw [abs_mul, abs_of_nonneg (by have := b1.1; positivity : 0 ≤ 2 * q1 y * q2 y ^ 3)]
      calc 2 * q1 y * q2 y ^ 3 * |r y * (r y + 2)|
          ≤ 2 * (2 / airyG y) * (2 / airyG y) ^ 3 * (m * 3) := by
            have := b1.1; have := b1.2; gcongr
        _ = 96 * m / airyG y ^ 4 := by field_simp; ring
        _ ≤ 96 * m / (airyG x * Real.exp (y - x)) ^ 4 := by
            gcongr; exact G1 x hx y hy
        _ = _ := by
            rw [mul_pow, ← Real.exp_nat_mul, div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp _),
              ← Real.exp_neg]
            congr 2; push_cast; ring
    have bW : ∀ x ≥ T1, |W x| ≤ 24 * m / airyG x ^ 4 := by
      intro x hx
      by_contra hcon
      push Not at hcon
      set d := |W x| - 24 * m / airyG x ^ 4 with hd
      have hd0 : 0 < d := by linarith
      have hpx := pos x hx
      have far : ∀ y ≥ x, |W y - W x| ≤ 24 * m / airyG x ^ 4 := fun y hy => by
        have := decay_bound (by norm_num : (0 : ℝ) < 4) (fun z hz => dW z (le_trans hx hz))
          (fun z hz => bW' x hx z hz) hy
        refine this.trans (le_of_eq ?_); ring
      have low : ∀ y ≥ x, d * (airyG x ^ 2 / 4) ≤ |W y / q2 y ^ 2| ∧
          0 ≤ W x * (W y / q2 y ^ 2) := fun y hy => by
        have hy1 : y ≥ T1 := le_trans hx hy
        have f := far y hy
        have qp := q2pos y hy1
        have h3 : d ≤ |W y| := by
          have := abs_sub_abs_le_abs_sub (W x) (W y)
          rw [abs_sub_comm (W x) (W y)] at this
          linarith
        constructor
        · rw [abs_div, abs_of_pos (by positivity : 0 < q2 y ^ 2), div_eq_mul_inv |W y|]
          refine mul_le_mul h3 ?_ (by positivity) (abs_nonneg _)
          have h4 : q2 y ≤ 2 / airyG x := (hq2 y hy1).2.trans (by
            gcongr
            refine le_trans ?_ (G1 x hx y hy)
            have : 1 ≤ Real.exp (y - x) := Real.one_le_exp (by linarith)
            nlinarith)
          rw [show airyG x ^ 2 / 4 = ((2 / airyG x) ^ 2)⁻¹ by field_simp; norm_num]
          gcongr
        · rw [mul_div_assoc']
          refine div_nonneg ?_ (by positivity)
          have h5 : |W y - W x| < |W x| := by linarith
          rcases abs_cases (W x) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            rcases abs_lt.mp h5 with ⟨e3, e4⟩
          · refine mul_nonneg e2 ?_; linarith
          · refine mul_nonneg_of_nonpos_of_nonpos e2.le ?_; linarith
      have hW0 : W x ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hd
        have : 0 ≤ 24 * m / airyG x ^ 4 := by positivity
        linarith
      set c := d * (airyG x ^ 2 / 4) with hc
      have hc0 : 0 < c := by positivity
      set σ := W x / |W x| with hσ
      have grow : MonotoneOn (fun y => σ * r y - c * y) (Set.Ici x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x)
          (fun y hy => (((dr y (le_trans hx hy)).const_mul σ).sub
            ((hasDerivAt_id y).const_mul c)).continuousAt.continuousWithinAt)
          (fun y hy => (((dr y (le_trans hx (interior_subset hy))).const_mul σ).sub
            ((hasDerivAt_id y).const_mul c)).differentiableAt.differentiableWithinAt)
          (fun y hy => ?_)
        have hy' : y ≥ x := interior_subset hy
        have hdv : HasDerivAt (fun y => σ * r y - c * y) (σ * (W y / q2 y ^ 2) - c * 1) y :=
          ((dr y (le_trans hx hy')).const_mul σ).sub ((hasDerivAt_id y).const_mul c)
        rw [hdv.deriv]
        obtain ⟨l1, l2⟩ := low y hy'
        have l3 : σ * (W y / q2 y ^ 2) = |W y / q2 y ^ 2| := by
          rw [hσ, div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr hW0), ← abs_of_nonneg l2,
            abs_mul, mul_comm]
        rw [l3]; linarith
      have hσ1 : |σ| = 1 := by
        rw [hσ, abs_div, abs_abs, div_self (abs_ne_zero.mpr hW0)]
      have h9 := grow (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (by have : 0 ≤ 3 / c := by positivity
                             linarith : x ≤ x + 3 / c))
        (by have : 0 ≤ 3 / c := by positivity
            linarith)
      simp only at h9
      have h10 : c * (x + 3 / c) = c * x + 3 := by field_simp
      have h11 := r1 x hx
      have h12 := r1 (x + 3 / c) (by have : 0 ≤ 3 / c := by positivity
                                     linarith)
      have h13 : |σ * r x| ≤ 1 := by rw [abs_mul, hσ1, one_mul]; exact h11
      have h14 : |σ * r (x + 3 / c)| ≤ 1 := by rw [abs_mul, hσ1, one_mul]; exact h12
      rw [h10] at h9
      linarith [(abs_le.mp h13).1, (abs_le.mp h14).2]
    intro x hx
    have hpx := pos x hx
    have br : ∀ y ≥ x, |W y / q2 y ^ 2| ≤ 96 * m / airyG x ^ 2 * Real.exp (-2 * (y - x)) :=
      fun y hy => by
        have hy1 : y ≥ T1 := le_trans hx hy
        have hp := pos y hy1
        have qp := q2pos y hy1
        rw [abs_div, abs_of_pos (by positivity : 0 < q2 y ^ 2)]
        calc |W y| / q2 y ^ 2 ≤ (24 * m / airyG y ^ 4) / (1 / (2 * airyG y)) ^ 2 := by
              gcongr
              · exact bW y hy1
              · exact (hq2 y hy1).1
          _ = 96 * m / airyG y ^ 2 := by field_simp; ring
          _ ≤ 96 * m / (airyG x * Real.exp (y - x)) ^ 2 := by gcongr; exact G1 x hx y hy
          _ = _ := by
            rw [mul_pow, ← Real.exp_nat_mul, div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp _),
              ← Real.exp_neg]
            congr 2; push_cast; ring
    have b1 : ∀ y ≥ x, |r y - r x| ≤ 96 * m / airyG x ^ 2 / 2 := fun y hy =>
      decay_bound two_pos (fun z hz => dr z (le_trans hx hz)) br hy
    have b2 : |0 - r x| ≤ 96 * m / airyG x ^ 2 / 2 := by
      refine le_of_tendsto ((rlim.sub_const (r x)).abs) ?_
      filter_upwards [eventually_ge_atTop x] with y hy using b1 y hy
    rw [zero_sub, abs_neg] at b2
    refine b2.trans ?_
    have h10 : 10 ≤ airyG x := (hT1 x hx).1.1.2
    rw [div_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hm (by nlinarith : (0 : ℝ) ≤ airyG x ^ 2 - 96)]
  have iter : ∀ n : ℕ, ∀ t ≥ T1, |r t| ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa using r1
    | succ n ih =>
      have := step _ (by positivity) ih
      intro t ht
      rw [pow_succ]; linarith [this t ht]
  intro t ht
  have h0 : |r t| ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 : ℝ) / 2 < 1)) fun n => iter n t ht
  have h3 : r t = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  have h4 : q1 t / q2 t = 1 := by simp only [hrdef] at h3; linarith
  exact (div_eq_one_iff_eq (q2pos t ht).ne').mp h4

private theorem pii_unique {q1 q2 p1 p2 : ℝ → ℝ} {T : ℝ}
    (h1 : ∀ t > T, HasDerivAt q1 (p1 t) t) (h1' :
        ∀ t > T, HasDerivAt p1 (t * q1 t + 2 * q1 t ^ 3) t)
    (h2 : ∀ t > T, HasDerivAt q2 (p2 t) t) (h2' :
        ∀ t > T, HasDerivAt p2 (t * q2 t + 2 * q2 t ^ 3) t)
    (a1 : Tendsto (fun s => q1 s * airyG s) atTop (𝓝 1))
    (a2 : Tendsto (fun s => q2 s * airyG s) atTop (𝓝 1)) : ∀ t > T, q1 t = q2 t := by
  obtain ⟨T1, hT, h⟩ := pii_unique_near h1 h1' h2 h2' a1 a2
  intro t ht
  rcases le_or_gt T1 t with h3 | h3
  · exact h t h3
  have e1 : q1 (T1 + 1) = q2 (T1 + 1) := h _ (by linarith)
  have e2 : p1 (T1 + 1) = p2 (T1 + 1) := by
    refine (h1 (T1 + 1) (by linarith)).unique ((h2 (T1 + 1) (by linarith)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (by linarith : T1 < T1 + 1)] with s hs using h s (le_of_lt hs)
  have co : ContinuousOn (fun s => s + 2 * (q1 s ^ 2 + q1 s * q2 s + q2 s ^ 2))
      (Set.Icc t (T1 + 1)) := by
    have c1 : ContinuousOn q1 (Set.Icc t (T1 + 1)) := fun s hs =>
      (h1 s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
    have c2 : ContinuousOn q2 (Set.Icc t (T1 + 1)) := fun s hs =>
      (h2 s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
    fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn co
  have := linear_zero (d := fun s => q1 s - q2 s) (e := fun s => p1 s - p2 s)
    (c := fun s => s + 2 * (q1 s ^ 2 + q1 s * q2 s + q2 s ^ 2)) (K := K)
    (by linarith : t ≤ T1 + 1)
    (fun s hs => (h1 s (lt_of_lt_of_le ht hs.1)).sub (h2 s (lt_of_lt_of_le ht hs.1)))
    (fun s hs => ((h1' s (lt_of_lt_of_le ht hs.1)).sub
      (h2' s (lt_of_lt_of_le ht hs.1))).congr_deriv (by ring))
    (fun s hs => hK s hs) (by simp [e1]) (by simp [e2])
  linarith

/-- Bounded continuous functions; only the values on the half line matter. -/
private abbrev EE := ℝ →ᵇ ℝ

/-- Admissible kernels on the half line. -/
private def GoodK (k : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry k) ∧
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ y > 0, |k x y| ≤ C * Real.exp (-(1 / 2) * y)

private theorem int_half (C : ℝ) : IntegrableOn (fun y =>
    C * Real.exp (-(1 / 2) * y)) (Set.Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C

private theorem integral_half (C : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), C * Real.exp (-(1 / 2) * y) = 2 * C := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  norm_num
  ring

private theorem kbound {k : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ x, ∀ y > 0, |k x y| ≤ C * Real.exp (-(1 / 2) * y)) (f : EE) (x : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖k x y * f y‖ ≤ (C * ‖f‖) * Real.exp (-(1 / 2) * y) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, mul_right_comm]
  exact mul_le_mul (h x y hy) (f.norm_coe_le_norm y) (norm_nonneg _)
    ((abs_nonneg _).trans (h x y hy))

private theorem GoodK.int {k : ℝ → ℝ → ℝ} (hk : GoodK k) (f : EE) (x : ℝ) :
    IntegrableOn (fun y => k x y * f y) (Set.Ioi 0) := by
  obtain ⟨hc, C, hC, h⟩ := hk
  refine Integrable.mono' (int_half (C * ‖f‖)) ?_ (kbound h f x)
  exact (((hc.comp (Continuous.prodMk_right x)).mul f.continuous)).aestronglyMeasurable

private theorem GoodK.cont {k : ℝ → ℝ → ℝ} (hk : GoodK k) (f : EE) :
    Continuous fun x => ∫ y in Set.Ioi (0 : ℝ), k x y * f y := by
  have hi := hk.int f
  obtain ⟨hc, C, hC, h⟩ := hk
  refine continuous_of_dominated (fun x => (hi x).aestronglyMeasurable) (fun x => kbound h f x)
    (int_half (C * ‖f‖)) (ae_of_all _ fun y => ?_)
  exact (hc.comp (Continuous.prodMk_left y)).mul continuous_const

private theorem kint_le {k : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ x, ∀ y > 0, |k x y| ≤ C * Real.exp (-(1 / 2) * y)) (f : EE) (x : ℝ) :
    ‖∫ y in Set.Ioi (0 : ℝ), k x y * f y‖ ≤ 2 * C * ‖f‖ := by
  refine (norm_integral_le_of_norm_le (int_half (C * ‖f‖)) (kbound h f x)).trans (le_of_eq ?_)
  rw [integral_half]; ring

open Classical in
/-- The integral operator of a kernel. -/
private noncomputable def Kop (k : ℝ → ℝ → ℝ) : EE →L[ℝ] EE :=
  if hk : GoodK k then
    LinearMap.mkContinuousOfExistsBound
      { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x => ∫ y in Set.Ioi (0 : ℝ), k x y * f y) (hk.cont f) (2 * hk.2.choose * ‖f‖)
          (kint_le hk.2.choose_spec.2 f)
        map_add' := fun f g => by
          ext x
          simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
            FunLike.coe_add, Pi.add_apply, mul_add]
          exact integral_add (hk.int f x) (hk.int g x)
        map_smul' := fun c f => by
          ext x
          change _ = c * ∫ y in Set.Ioi (0 : ℝ), k x y * f y
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          change k x y * (c * f y) = c * (k x y * f y)
          ring }
      ⟨2 * hk.2.choose, fun (f : EE) => by
        have h0 := hk.2.choose_spec.1
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
        exact kint_le hk.2.choose_spec.2 f x⟩
  else 0

private theorem Kop_apply {k : ℝ → ℝ → ℝ} (hk : GoodK k) (f : EE) (x : ℝ) :
    Kop k f x = ∫ y in Set.Ioi (0 : ℝ), k x y * f y := by
  rw [Kop, dite_eq_left hk]; rfl

private theorem Kop_norm_le {k : ℝ → ℝ → ℝ} (hk : GoodK k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∀ y > 0, |k x y| ≤ C * Real.exp (-(1 / 2) * y)) : ‖Kop k‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [Kop_apply hk]
  exact kint_le h f x

private theorem Kop_congr {k k' : ℝ → ℝ → ℝ} (h : k = k') : Kop k = Kop k' := by rw [h]

private theorem GoodK.lin {k l : ℝ → ℝ → ℝ} (hk : GoodK k) (hl : GoodK l) (c : ℝ) :
    GoodK fun x y => k x y + c * l x y := by
  obtain ⟨hc, C, hC, h⟩ := hk
  obtain ⟨hc', C', hC', h'⟩ := hl
  refine ⟨?_, C + |c| * C', by positivity, fun x y hy => ?_⟩
  · exact hc.add (continuous_const.mul hc')
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add (h x y hy) (mul_le_mul_of_nonneg_left (h' x y hy) (abs_nonneg _))

private theorem Kop_lin {k l : ℝ → ℝ → ℝ} (hk : GoodK k) (hl : GoodK l) (c : ℝ) :
    Kop (fun x y => k x y + c * l x y) = Kop k + c • Kop l := by
  ext f x
  rw [Kop_apply (hk.lin hl c)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [Kop_apply hk, Kop_apply hl, ← integral_const_mul,
    ← integral_add (hk.int f x) ((hl.int f x).const_mul c)]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- Continuous functions with locally uniform exponential decay at `+∞`. -/
private def ExpB (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ t, ∃ C, 0 ≤ C ∧ ∀ z ≥ t, |g z| ≤ C * Real.exp (-(1 / 2) * z)

/-- The shifted kernel. -/
private def shk (g : ℝ → ℝ) (t x y : ℝ) : ℝ := g (t + max x 0 + y)

private theorem ExpB.shk_le {g : ℝ → ℝ} {t C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ≥ t, |g z| ≤ C * Real.exp (-(1 / 2) * z)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    |shk g t x y| ≤ C * Real.exp (-(1 / 2) * t) * Real.exp (-(1 / 2) * y) := by
  have hx := le_max_right x 0
  refine (h _ (by linarith)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  linarith

private theorem ExpB.good {g : ℝ → ℝ} (hg : ExpB g) (t : ℝ) : GoodK (shk g t) := by
  obtain ⟨hc, h⟩ := hg
  obtain ⟨C, hC, h⟩ := h t
  refine ⟨?_, C * Real.exp (-(1 / 2) * t), by positivity, fun x y hy => ExpB.shk_le hC h x hy⟩
  unfold shk
  exact hc.comp (by fun_prop)

/-- The Hankel operator of `g(t + x + y)`. -/
private noncomputable def Hk (g : ℝ → ℝ) (t : ℝ) : EE →L[ℝ] EE := Kop (shk g t)

private theorem Hk_apply {g : ℝ → ℝ} (hg : ExpB g) (t : ℝ) (f : EE) (x : ℝ) :
    Hk g t f x = ∫ y in Set.Ioi (0 : ℝ), g (t + max x 0 + y) * f y := Kop_apply (hg.good t) f x

open Classical in
/-- The translate `x ↦ g (t + max x 0)` as a bounded continuous function (zero if `¬ ExpB g`). -/
private noncomputable def vec (g : ℝ → ℝ) (t : ℝ) : EE :=
  if hg : ExpB g then BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g (t + max x 0))
    (hg.1.comp (by fun_prop)) ((hg.2 t).choose * Real.exp (-(1 / 2) * t)) (fun x => by
      obtain ⟨hC, h⟩ := (hg.2 t).choose_spec
      have hx := le_max_right x 0
      have h2 : Real.exp (-(1 / 2) * (t + max x 0)) ≤ Real.exp (-(1 / 2) * t) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (h _ (by linarith)).trans (mul_le_mul_of_nonneg_left h2 hC))
  else 0

private theorem vec_apply {g : ℝ → ℝ} (hg : ExpB g) (t x : ℝ) : vec g t x = g (t + max x 0) := by
  rw [vec, dite_eq_left hg]; rfl

private theorem taylor_le {g g' g2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z)
    (h2 : ∀ z, HasDerivAt g' (g2 z) z) {t C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ≥ t - 1, |g2 z| ≤ C * Real.exp (-(1 / 2) * z)) {z h : ℝ} (hz : t ≤ z)
    (hh : |h| ≤ 1) :
    |g (z + h) - g z - h * g' z| ≤ C * Real.exp (1 / 2) * h ^ 2 * Real.exp (-(1 / 2) * z) := by
  have hcv : Convex ℝ (Set.Icc (-|h|) |h|) := convex_Icc _ _
  have h0 : (0 : ℝ) ∈ Set.Icc (-|h|) |h| := ⟨by simp, abs_nonneg _⟩
  have hhm : h ∈ Set.Icc (-|h|) |h| := ⟨neg_abs_le h, le_abs_self h⟩
  set K := C * Real.exp (1 / 2) * Real.exp (-(1 / 2) * z) with hK
  have hK0 : 0 ≤ K := by positivity
  have b2 : ∀ s ∈ Set.Icc (-|h|) |h|, |g2 (z + s)| ≤ K := fun s hs => by
    refine (hb _ (by linarith [hs.1])).trans ?_
    rw [hK, mul_assoc, ← Real.exp_add]
    gcongr
    linarith [hs.1]
  have b1 : ∀ s ∈ Set.Icc (-|h|) |h|, |g' (z + s) - g' z| ≤ K * |h| := fun s hs => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => g' (z + s))
      (f' := fun s => g2 (z + s)) (C := K)
      (fun s _ => ((h2 (z + s)).comp_const_add z s).hasDerivWithinAt) b2 hcv h0 hs
    simp only [add_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hK0)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => g (z + s) - s * g' z)
      (f' := fun s => g' (z + s) - 1 * g' z) (C := K * |h|)
      (fun s _ => (((h1 (z + s)).comp_const_add z s).sub
        ((hasDerivAt_id s).mul_const (g' z))).hasDerivWithinAt)
      (fun s hs => by rw [one_mul]; exact b1 s hs) hcv h0 hhm
  simp only [add_zero, sub_zero, Real.norm_eq_abs, zero_mul] at this
  rw [sub_right_comm]
  refine this.trans (le_of_eq ?_)
  rw [hK, mul_assoc _ |h| |h|, abs_mul_abs_self]; ring

private theorem deriv_of_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {f' :
    F}
    {t C : ℝ} (H : ∀ h : ℝ, |h| ≤ 1 → ‖f (t + h) - f t - h • f'‖ ≤ C * h ^ 2) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h : ℝ => f (t + h) - f t - h • f') =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    rw [Real.norm_of_nonneg (sq_nonneg h)]
    exact H h (by simpa using hh)
  refine h1.trans_isLittleO ?_
  exact Asymptotics.isLittleO_pow_id one_lt_two

private theorem hasDerivAt_Hk {g g' g2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z)
    (h2 : ∀ z, HasDerivAt g' (g2 z) z) (e0 : ExpB g) (e1 : ExpB g') (e2 : ExpB g2) (t : ℝ) :
    HasDerivAt (Hk g) (Hk g' t) t := by
  obtain ⟨C, hC, hb⟩ := e2.2 (t - 1)
  refine deriv_of_sq (F := EE →L[ℝ] EE) (C :=
      2 * (C * Real.exp (1 / 2) * Real.exp (-(1 / 2) * t))) fun h hh => ?_
  have e : Hk g (t + h) - Hk g t - h • Hk g' t =
      Kop (fun x y => (shk g (t + h) x y + (-1) * shk g t x y) + (-h) * shk g' t x y) := by
    rw [Kop_lin ((e0.good _).lin (e0.good _) (-1)) (e1.good _), Kop_lin (e0.good _) (e0.good _)]
    simp only [Hk]; module
  rw [e]
  refine (Kop_norm_le (((e0.good _).lin (e0.good _) (-1)).lin (e1.good _) _)
    (C := C * Real.exp (1 / 2) * Real.exp (-(1 / 2) * t) * h ^ 2) (by positivity)
    fun x y hy => ?_).trans (le_of_eq (by ring))
  have hx := le_max_right x 0
  have := taylor_le h1 h2 hC hb (z := t + max x 0 + y) (h := h) (by linarith) hh
  simp only [shk]
  rw [show t + h + max x 0 + y = t + max x 0 + y + h by ring]
  refine (le_of_eq (by congr 1; ring)).trans (this.trans ?_)
  have h5 : Real.exp (-(1 / 2) * (t + max x 0 + y)) ≤
      Real.exp (-(1 / 2) * t) * Real.exp (-(1 / 2) * y) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq (by ring))

private theorem hasDerivAt_vec {g g' g2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z)
    (h2 : ∀ z, HasDerivAt g' (g2 z) z) (e0 : ExpB g) (e1 : ExpB g') (e2 : ExpB g2) (t : ℝ) :
    HasDerivAt (vec g) (vec g' t) t := by
  obtain ⟨C, hC, hb⟩ := e2.2 (t - 1)
  refine deriv_of_sq (F := EE) (C := C * Real.exp (1 / 2) * Real.exp (-(1 / 2) * t)) fun h hh => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, vec_apply e0, vec_apply e1]
  have hx := le_max_right x 0
  have := taylor_le h1 h2 hC hb (z := t + max x 0) (h := h) (by linarith) hh
  rw [show t + h + max x 0 = t + max x 0 + h by ring]
  have h5 : Real.exp (-(1 / 2) * (t + max x 0)) ≤ Real.exp (-(1 / 2) * t) :=
    Real.exp_le_exp.mpr (by linarith)
  exact this.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq (by ring)))

private theorem expB_mul_bdd {g : ℝ → ℝ} (hg : ExpB g) (t : ℝ) (f : EE) :
    Tendsto (fun y => g (t + y) * f y) atTop (𝓝 0) := by
  obtain ⟨hc, h⟩ := hg
  obtain ⟨C, hC, h⟩ := h t
  have h1 : Tendsto (fun y : ℝ => C * Real.exp (-(1 / 2) * (t + y)) * ‖f‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => -(1 / 2) * (t + y)) atTop atBot :=
      (tendsto_atTop_add_const_left _ t tendsto_id).const_mul_atTop_of_neg (by norm_num)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul C).mul_const ‖f‖
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [norm_mul]
  exact mul_le_mul (h _ (by linarith)) (f.norm_coe_le_norm y) (norm_nonneg _) (by positivity)

/-- Integration by parts in the Hankel operator. -/
private theorem Hk_ibp {g g' : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z) (e0 : ExpB g) (e1 : ExpB g')
    (t : ℝ) {f f' : EE} (hf : ∀ y > 0, HasDerivAt f (f' y) y) :
    Hk g t f' = -Hk g' t f - f 0 • vec g t := by
  ext x
  simp only [FunLike.coe_sub, FunLike.coe_neg,
    FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  rw [Hk_apply e0, Hk_apply e1, vec_apply e0]
  have i1 := (e0.good t).int f' x
  have i2 := (e1.good t).int f x
  simp only [shk] at i1 i2
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f := fun y => g (t + max x 0 + y) * f y)
    (f' := fun y => g' (t + max x 0 + y) * f y + g (t + max x 0 + y) * f' y) (m := 0)
    (((e0.1.comp (by fun_prop)).mul f.continuous).continuousWithinAt)
    (fun y hy => ((h1 _).comp_const_add (t + max x 0) y).mul (hf y hy))
    (i2.add i1) (expB_mul_bdd e0 _ f)
  rw [integral_add i2 i1, add_zero] at this
  linarith

/-- Differentiation in the space variable. -/
private theorem Hk_D {g g' : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z) (e0 : ExpB g) (e1 : ExpB g')
    (t : ℝ) (f : EE) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Hk g t f) (Hk g' t f x) x := by
  obtain ⟨C, hC, hb⟩ := e1.2 t
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun x y => g (t + x + y) * f y) (F' := fun x y => g' (t + x + y) * f y)
    (bound := fun y => (C * Real.exp (-(1 / 2) * t) * ‖f‖) * Real.exp (-(1 / 2) * y)) (x₀ := x)
    (Ioi_mem_nhds hx)
    (Eventually.of_forall fun y =>
        ((e0.1.comp (by fun_prop)).mul f.continuous).aestronglyMeasurable)
    (by have := (e0.good t).int f x
        simp only [shk, max_eq_left hx.le] at this
        exact this)
    ((e1.1.comp (by fun_prop)).mul f.continuous).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy z hz
      have h3 := ExpB.shk_le hC hb z hy
      rw [shk, max_eq_left (le_of_lt hz)] at h3
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul h3 (f.norm_coe_le_norm y) (norm_nonneg _) (by positivity))
    (int_half _)
    (ae_of_all _ fun y z _ => by
      have h4 : HasDerivAt (fun z => t + z + y) 1 z :=
        ((hasDerivAt_id z).const_add t).add_const y
      simpa using ((h1 _).comp z h4).mul_const (f y))
  have h5 := key.2
  rw [Hk_apply e1, max_eq_left hx.le]
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  rw [Hk_apply e0, max_eq_left (le_of_lt hz)]

private theorem vec_D {g g' : ℝ → ℝ} (h1 : ∀ z, HasDerivAt g (g' z) z) (e0 : ExpB g) (e1 : ExpB g')
    (t : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (vec g t) (vec g' t x) x := by
  rw [vec_apply e1, max_eq_left hx.le]
  refine ((h1 (t + x)).comp_const_add t x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  rw [vec_apply e0, max_eq_left (le_of_lt hz)]

private theorem ban_BB {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {B : ℝ → R} {B' : R} {t : ℝ}
    (h : HasDerivAt B B' t) :
    HasDerivAt (fun t => 1 - B t * B t) (-(B' * B t + B t * B')) t := by
  have h1 := (h.mul h).const_sub (1 : R)
  exact h1

private theorem ban_inv {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {A : ℝ → R}
    {A' : R} {t : ℝ} (h : HasDerivAt A A' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun t => Ring.inverse (A t)) (-(Ring.inverse (A t) * A' * Ring.inverse (A t))) t :=
        by
  obtain ⟨u, hu⟩ := hu
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h3 : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹)) (A t) := by
    rw [← hu]; exact h2
  refine (h3.comp_hasDerivAt t h).congr_deriv ?_
  rw [← hu, Ring.inverse_unit]
  simp [ContinuousLinearMap.mulLeftRight_apply]

private theorem ban_open {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {B : ℝ →
    R}
    (h : ∀ t, ∃ B', HasDerivAt B B' t) : IsOpen {t | IsUnit (1 - B t * B t)} := by
  have h1 : Continuous B := continuous_iff_continuousAt.mpr fun t => (h t).choose_spec.continuousAt
  exact Units.isOpen.preimage (continuous_const.sub (h1.mul h1))

private theorem ban_unit {R : Type*} [NormedRing R] [CompleteSpace R] {b : R} (h : ‖b‖ < 1 / 2) :
    IsUnit (1 - b * b) := by
  refine isUnit_one_sub_of_norm_lt_one ((norm_mul_le b b).trans_lt ?_)
  have := norm_nonneg b
  nlinarith

private theorem ban_near {R : Type*} [NormedRing R] [CompleteSpace R] {b c T : R} {M : ℝ}
    (hu : IsUnit (1 - b * b)) (hT : (1 - b * b) * T = 1) (hM : ‖T‖ ≤ M)
    (h : M * ‖c * c - b * b‖ < 1) : IsUnit (1 - c * c) := by
  have e : 1 - c * c = (1 - b * b) * (1 - T * (c * c - b * b)) := by
    rw [mul_sub (1 - b * b), mul_one, ← mul_assoc, hT, one_mul]; abel
  rw [e]
  exact hu.mul (isUnit_one_sub_of_norm_lt_one (((norm_mul_le T _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))).trans_lt h))

private theorem ban_tend {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {B : ℝ → R} {B' : R} {a : ℝ}
    (h : HasDerivAt B B' a) (M : ℝ) :
    Tendsto (fun s => M * ‖B a * B a - B s * B s‖) (𝓝 a) (𝓝 0) := by
  have h0 := h.continuousAt
  have : ContinuousAt (fun s => M * ‖B a * B a - B s * B s‖) a :=
    continuousAt_const.mul (continuousAt_const.sub (h0.mul h0)).norm
  simpa using this.tendsto

private theorem ban_solve {R : Type*} [NormedRing R] [CompleteSpace R] {ι : Type*} {l : Filter ι}
    {K : ι → R} {K0 : R} (hU : IsUnit (1 - K0)) (hK : Tendsto K l (𝓝 K0)) :
    (∀ᶠ i in l, IsUnit (1 - K i)) ∧
      Tendsto (fun i => Ring.inverse (1 - K i)) l (𝓝 (Ring.inverse (1 - K0))) := by
  obtain ⟨u, hu⟩ := hU
  have h1 : Tendsto (fun i => 1 - K i) l (𝓝 (1 - K0)) := tendsto_const_nhds.sub hK
  have h2 : ContinuousAt Ring.inverse (1 - K0) := by
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  exact ⟨h1.eventually (Units.isOpen.mem_nhds ⟨u, hu⟩), h2.tendsto.comp h1⟩

private theorem ban_inv' {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {A : ℝ →
    R}
    {X : R} {t : ℝ} (h : HasDerivAt A (-X) t) (hu : IsUnit (A t)) :
    HasDerivAt (fun t => Ring.inverse (A t)) (Ring.inverse (A t) * X * Ring.inverse (A t)) t := by
  refine (ban_inv h hu).congr_deriv ?_
  rw [mul_neg, neg_mul, neg_neg]

/-- `z Ai(z) = Ai''(z)`. -/
private noncomputable def airy2 (z : ℝ) : ℝ := z * airy z

/-- The third derivative of the Airy function. -/
private noncomputable def airy3 (z : ℝ) : ℝ := airy z + z * airyD z

private theorem expB_of {g : ℝ → ℝ} (hc : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, |g z| ≤ C * (1 + |z|) * Real.exp (-z)) : ExpB g := by
  refine ⟨hc, fun t => ⟨C * (2 * Real.exp |t|), by positivity, fun z hz => (h z).trans ?_⟩⟩
  have h1 : 1 + |z| ≤ 2 * Real.exp (|z| / 2) := by
    have := Real.add_one_le_exp (|z| / 2)
    linarith
  have h2 : |z| / 2 + -z ≤ |t| + -(1 / 2) * z := by
    rcases abs_cases z with ⟨e, h3⟩ | ⟨e, h3⟩ <;> rcases abs_cases t with ⟨e', h4⟩ | ⟨e', h4⟩ <;>
      rw [e, e'] <;> linarith
  calc C * (1 + |z|) * Real.exp (-z) ≤ C * (2 * Real.exp (|z| / 2)) * Real.exp (-z) := by gcongr
    _ = C * 2 * Real.exp (|z| / 2 + -z) := by rw [Real.exp_add]; ring
    _ ≤ C * 2 * Real.exp (|t| + -(1 / 2) * z) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

private theorem hasDerivAt_airy2 (z : ℝ) : HasDerivAt airy2 (airy3 z) z := by
  refine ((hasDerivAt_id z).mul (hasDerivAt_airy z)).congr_deriv ?_
  simp [airy3]

private theorem cont_airy : Continuous airy :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airy x).continuousAt

private theorem cont_airyD : Continuous airyD :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airyD x).continuousAt

private theorem expB0 : ExpB airy := by
  obtain ⟨C, hC, h⟩ := airy_le
  refine expB_of cont_airy hC fun z => (h z).1.trans ?_
  gcongr
  exact le_mul_of_one_le_right hC (by linarith [abs_nonneg z])

private theorem expB1 : ExpB airyD := by
  obtain ⟨C, hC, h⟩ := airy_le
  refine expB_of cont_airyD hC fun z => (h z).2.trans ?_
  gcongr
  exact le_mul_of_one_le_right hC (by linarith [abs_nonneg z])

private theorem expB2 : ExpB airy2 := by
  obtain ⟨C, hC, h⟩ := airy_le
  refine expB_of (continuous_id.mul cont_airy) hC fun z => ?_
  rw [airy2, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (h z).1 (abs_nonneg z)
  have : 0 ≤ C * Real.exp (-z) := by positivity
  nlinarith

private theorem expB3 : ExpB airy3 := by
  obtain ⟨C, hC, h⟩ := airy_le
  refine expB_of (cont_airy.add (continuous_id.mul cont_airyD)) hC fun z => ?_
  rw [airy3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (h z).2 (abs_nonneg z)
  have h2 := (h z).1
  nlinarith

/-- The Airy Hankel operator. -/
private noncomputable def Bo (t : ℝ) : EE →L[ℝ] EE := Hk airy t

/-- Its derivative. -/
private noncomputable def Bo1 (t : ℝ) : EE →L[ℝ] EE := Hk airyD t

/-- Its second derivative. -/
private noncomputable def Bo2 (t : ℝ) : EE →L[ℝ] EE := Hk airy2 t

private theorem hasDerivAt_Bo (t : ℝ) : HasDerivAt Bo (Bo1 t) t :=
  hasDerivAt_Hk hasDerivAt_airy hasDerivAt_airyD expB0 expB1 expB2 t

private theorem hasDerivAt_a (t : ℝ) : HasDerivAt (vec airy) (vec airyD t) t :=
  hasDerivAt_vec hasDerivAt_airy hasDerivAt_airyD expB0 expB1 expB2 t

private theorem hasDerivAt_a1 (t : ℝ) : HasDerivAt (vec airyD) (vec airy2 t) t :=
  hasDerivAt_vec hasDerivAt_airyD hasDerivAt_airy2 expB1 expB2 expB3 t

private theorem Bo_Bo1 (t : ℝ) (f : EE) :
    Bo t (Bo1 t f) = -Bo1 t (Bo t f) - Bo t f 0 • vec airy t :=
  Hk_ibp hasDerivAt_airy expB0 expB1 t fun _ hy => Hk_D hasDerivAt_airy expB0 expB1 t f hy

private theorem Bo1_Bo1 (t : ℝ) (f : EE) :
    Bo1 t (Bo1 t f) = -Bo2 t (Bo t f) - Bo t f 0 • vec airyD t :=
  Hk_ibp hasDerivAt_airyD expB1 expB2 t fun _ hy => Hk_D hasDerivAt_airy expB0 expB1 t f hy

private theorem Bo_Bo2 (t : ℝ) (f : EE) :
    Bo t (Bo2 t f) = -Bo1 t (Bo1 t f) - Bo1 t f 0 • vec airy t :=
  Hk_ibp hasDerivAt_airy expB0 expB1 t fun _ hy => Hk_D hasDerivAt_airyD expB1 expB2 t f hy

private theorem Bo_a1 (t : ℝ) :
    Bo t (vec airyD t) = -Bo1 t (vec airy t) - vec airy t 0 • vec airy t :=
  Hk_ibp hasDerivAt_airy expB0 expB1 t fun _ hy => vec_D hasDerivAt_airy expB0 expB1 t hy

private theorem Bo1_one (t : ℝ) : Bo1 t 1 = -vec airy t := by
  have h := Hk_ibp hasDerivAt_airy expB0 expB1 t (f := 1) (f' := 0)
    (fun y _ => hasDerivAt_const y (1 : ℝ))
  rw [map_zero] at h
  simp only [FunLike.coe_one, Pi.one_apply, one_smul] at h
  have h' : -Bo1 t 1 = vec airy t := (sub_eq_zero.mp h.symm)
  rw [← h', neg_neg]

/-- Kernel of `x B`. -/
private noncomputable def xk (t x y : ℝ) : ℝ := max x 0 * airy (t + max x 0 + y)

/-- Kernel of `B x`. -/
private noncomputable def yk (t x y : ℝ) : ℝ := max y 0 * airy (t + max x 0 + y)

private theorem xy_good (t : ℝ) : GoodK (xk t) ∧ GoodK (yk t) := by
  obtain ⟨C0, h0, H0⟩ := expB0.2 t
  obtain ⟨C2, h2, H2⟩ := expB2.2 t
  have key : ∀ x y w : ℝ, 0 < y → 0 ≤ w → w ≤ max x 0 + y →
      |w * airy (t + max x 0 + y)| ≤
        (C2 + |t| * C0) * Real.exp (-(1 / 2) * t) * Real.exp (-(1 / 2) * y) := by
    intro x y w hy hw hw'
    have hx := le_max_right x 0
    set z := t + max x 0 + y with hz
    have hzt : z ≥ t := by linarith
    have h3 : w ≤ |z| + |t| := by
      have := le_abs_self z; have := neg_abs_le t; have := le_abs_self t; linarith
    have h4 := H2 z hzt
    rw [airy2, abs_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left (H0 z hzt) (abs_nonneg t)
    rw [abs_mul, abs_of_nonneg hw]
    calc w * |airy z| ≤ (|z| + |t|) * |airy z| := by gcongr
      _ ≤ (C2 + |t| * C0) * Real.exp (-(1 / 2) * z) := by linarith
      _ ≤ (C2 + |t| * C0) * Real.exp (-(1 / 2) * t + -(1 / 2) * y) := by gcongr; linarith
      _ = _ := by rw [Real.exp_add]; ring
  have hc := cont_airy
  refine ⟨⟨?_, _, by positivity, fun x y hy => key x y (max x 0) hy (le_max_right _ _)
    (by linarith)⟩, ⟨?_, _, by positivity, fun x y hy => key x y (max y 0) hy (le_max_right _ _)
    (by rw [max_eq_left hy.le]; linarith [le_max_right x 0])⟩⟩
  · unfold xk; simp only [Function.uncurry_def]; fun_prop
  · unfold yk; simp only [Function.uncurry_def]; fun_prop

private theorem xy_add (t : ℝ) (f : EE) :
    Kop (yk t) f = Bo2 t f - t • Bo t f - Kop (xk t) f := by
  ext x
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Bo, Bo2]
  rw [Hk_apply expB0, Hk_apply expB2, Kop_apply (xy_good t).1, Kop_apply (xy_good t).2]
  have i0 := (expB0.good t).int f x
  have i2 := (expB2.good t).int f x
  have i3 := (xy_good t).1.int f x
  simp only [shk] at i0 i2
  have s1 : Integrable (fun y => airy2 (t + max x 0 + y) * f y - t * (airy (t + max x 0 + y) * f y))
    (volume.restrict (Set.Ioi 0)) := i2.sub (i0.const_mul t)
  have e : ∫ y in Set.Ioi (0 : ℝ), yk t x y * f y = ∫ y in Set.Ioi (0 : ℝ),
      ((airy2 (t + max x 0 + y) * f y - t * (airy (t + max x 0 + y) * f y)) - xk t x y * f y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [xk, yk, airy2, max_eq_left (le_of_lt hy)]
    ring
  rw [e, integral_sub s1 i3, integral_sub i2 (i0.const_mul t), integral_const_mul]

private theorem Bo_mul (t : ℝ) {f g : EE} (h : ∀ y > 0, g y = y * f y) : Bo t g = Kop (yk t) f := by
  ext x
  rw [Bo, Hk_apply expB0, Kop_apply (xy_good t).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [yk, max_eq_left (le_of_lt hy), h y hy]
  ring

private theorem xk_apply (t : ℝ) (f : EE) {x : ℝ} (hx : 0 ≤ x) : Kop (xk t) f x = x * Bo t f x := by
  rw [Bo, Hk_apply expB0, Kop_apply (xy_good t).1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [xk, max_eq_left hx]
  ring

/-- `(1 - B²)⁻¹`. -/
private noncomputable def To (t : ℝ) : EE →L[ℝ] EE := Ring.inverse (1 - Bo t * Bo t)

/-- The invertibility set. -/
private def Uo : Set ℝ := {t | IsUnit (1 - Bo t * Bo t)}

private theorem To_left {t : ℝ} (h : t ∈ Uo) (f : EE) : To t (f - Bo t (Bo t f)) = f := by
  have := congrArg (fun A : EE →L[ℝ] EE => A f) (Ring.inverse_mul_cancel _ h)
  rw [To, map_sub]
  simpa using this

private theorem To_right {t : ℝ} (h : t ∈ Uo) (f : EE) : To t f = f + Bo t (Bo t (To t f)) := by
  have := congrArg (fun A : EE →L[ℝ] EE => A f) (Ring.mul_inverse_cancel _ h)
  have h2 : To t f - Bo t (Bo t (To t f)) = f := by rw [To]; simpa using this
  exact sub_eq_iff_eq_add.mp h2

private theorem To_comm {t : ℝ} (h : t ∈ Uo) (f : EE) : Bo t (To t f) = To t (Bo t f) := by
  have h1 := To_left h (Bo t (To t f))
  have h3 : Bo t (To t f) - Bo t (Bo t (Bo t (To t f))) = Bo t f := by
    rw [← map_sub]
    exact congrArg (Bo t) (sub_eq_of_eq_add (To_right h f))
  rw [h3] at h1
  exact h1.symm

private theorem hasDerivAt_BB (t : ℝ) : HasDerivAt (fun t => 1 - Bo t * Bo t)
    (-(Bo1 t * Bo t + Bo t * Bo1 t)) t :=
  ban_BB (R := EE →L[ℝ] EE) (hasDerivAt_Bo t)

private theorem hasDerivAt_To {t : ℝ} (h : t ∈ Uo) :
    HasDerivAt To (To t * (Bo1 t * Bo t + Bo t * Bo1 t) * To t) t :=
  ban_inv' (R := EE →L[ℝ] EE) (hasDerivAt_BB t) h

private theorem Uo_open : IsOpen Uo :=
  ban_open (R := EE →L[ℝ] EE) fun t => ⟨_, hasDerivAt_Bo t⟩

private theorem To_deriv_apply {t : ℝ} (f : EE) :
    (To t * (Bo1 t * Bo t + Bo t * Bo1 t) * To t) f =
      -(Bo t (To t f) 0 • To t (vec airy t)) := by
  simp only [mul_apply_eq_comp, add_apply]
  rw [Bo_Bo1, show ∀ u v : EE, u + (-u - v) = -v from fun u v => by abel, map_neg, map_smul]

private theorem hasDerivAt_To_apply {t : ℝ} (h : t ∈ Uo) {f : ℝ → EE} {f' : EE} (hf :
    HasDerivAt f f' t) :
    HasDerivAt (fun t => To t (f t))
      (-(Bo t (To t (f t)) 0 • To t (vec airy t)) + To t f') t := by
  have := (hasDerivAt_To h).clm_apply hf
  rwa [To_deriv_apply] at this

private theorem hasDerivAt_eval {f : ℝ → EE} {f' : EE} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => f t 0) (f' 0) t :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- The Painlevé function. -/
private noncomputable def qf (t : ℝ) : ℝ := To t (vec airy t) 0

/-- The companion of the Painlevé function. -/
private noncomputable def pf (t : ℝ) : ℝ := To t (Bo t (vec airy t)) 0

/-- The value of `(1 - B²)⁻¹ Ai'`. -/
private noncomputable def rf (t : ℝ) : ℝ := To t (vec airyD t) 0

/-- The solution of `e + B e = 1`. -/
private noncomputable def ef (t : ℝ) : EE := To t (1 - Bo t 1)

private theorem hasDerivAt_Qf {t : ℝ} (h : t ∈ Uo) : HasDerivAt (fun t => To t (vec airy t))
    (To t (vec airyD t) - pf t • To t (vec airy t)) t := by
  refine (hasDerivAt_To_apply h (hasDerivAt_a t)).congr_deriv ?_
  rw [To_comm h, pf]; abel

private theorem hasDerivAt_Pf {t : ℝ} (h : t ∈ Uo) : HasDerivAt (fun t => To t (Bo t (vec airy t)))
    (-(qf t • To t (vec airy t))) t := by
  refine (hasDerivAt_To_apply h ((hasDerivAt_Bo t).clm_apply (hasDerivAt_a t))).congr_deriv ?_
  rw [Bo_a1]
  have h1 := congrArg (fun f : EE => f 0) (To_right h (vec airy t))
  simp only [FunLike.coe_add, Pi.add_apply] at h1
  rw [qf, h1, To_comm h (vec airy t), add_smul, map_add, map_sub, map_neg, map_smul]
  abel

private theorem hasDerivAt_ef {t : ℝ} (h : t ∈ Uo) : HasDerivAt ef (ef t 0 • To t (vec airy t)) t :=
    by
  have h1 : HasDerivAt (fun t => 1 - Bo t 1) (vec airy t) t := by
    have := ((hasDerivAt_Bo t).clm_apply (hasDerivAt_const t (1 : EE))).const_sub 1
    refine this.congr_deriv ?_
    rw [Bo1_one, map_zero]; simp
  refine (hasDerivAt_To_apply h h1).congr_deriv ?_
  have h2 : Bo t (ef t) = 1 - ef t := by
    have h3 := To_left h (1 - Bo t 1 : EE)
    have h4 : To t (Bo t (1 - Bo t 1)) + To t (1 - Bo t 1) = 1 := by
      rw [← map_add]
      convert To_left h 1 using 2
      rw [map_sub]; abel
    rw [ef, To_comm h]; exact eq_sub_of_add_eq h4
  change -(Bo t (ef t) 0 • _) + _ = _
  rw [h2]
  simp only [FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply,
    Pi.one_apply]
  module

private theorem Ta2 {t : ℝ} (h : t ∈ Uo) : To t (vec airy2 t) 0 =
    t * qf t + pf t * rf t - Bo1 t (To t (vec airy t)) 0 * qf t := by
  set Q := To t (vec airy t) with hQ
  set P := To t (Bo t (vec airy t)) with hP
  set R := To t (vec airyD t) with hR
  have hBQ : Bo t Q = P := To_comm h _
  have hQ' : Q = vec airy t + Bo t P := by rw [← hBQ]; exact To_right h _
  have hp : P 0 = pf t := rfl
  have hA : ∀ y > 0, (vec airy2 t - t • vec airy t + Kop (xk t) P) y = y * Q y := by
    intro y hy
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, FunLike.coe_add, Pi.add_apply]
    rw [xk_apply t P hy.le, vec_apply expB0, vec_apply expB2, max_eq_left hy.le, airy2, hQ']
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [vec_apply expB0, max_eq_left hy.le]; ring
  have hX : ∀ y > 0, (Kop (xk t) Q) y = y * P y := fun y hy => by rw [xk_apply t Q hy.le, hBQ]
  have e1 : Bo t (Bo t (vec airy2 t - t • vec airy t + Kop (xk t) P)) =
      Kop (xk t) P + pf t • vec airyD t - Bo1 t Q 0 • vec airy t := by
    rw [Bo_mul t hA, xy_add, map_sub, map_sub, map_smul, hBQ, Bo_mul t hX, xy_add, Bo_Bo2,
      Bo1_Bo1, hBQ, hp]
    abel
  have e2 := To_left h (vec airy2 t - t • vec airy t + Kop (xk t) P)
  rw [e1] at e2
  have e3 : vec airy2 t - t • vec airy t + Kop (xk t) P - (Kop (xk t) P + pf t • vec airyD t -
      Bo1 t Q 0 • vec airy t) = vec airy2 t - t • vec airy t - pf t • vec airyD t +
      Bo1 t Q 0 • vec airy t := by abel
  rw [e3, map_add, map_sub, map_sub, map_smul, map_smul, map_smul] at e2
  have e4 := congrArg (fun f : EE => f 0) e2
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, FunLike.coe_add, Pi.add_apply] at e4
  rw [xk_apply t P le_rfl, vec_apply expB0, vec_apply expB2, max_self, airy2] at e4
  change To t (vec airy2 t) 0 - t * qf t - pf t * rf t + _ * qf t = _ at e4
  linarith

private theorem hasDerivAt_pf {t : ℝ} (h : t ∈ Uo) : HasDerivAt pf (-(qf t ^ 2)) t := by
  refine (hasDerivAt_eval (hasDerivAt_Pf h)).congr_deriv ?_
  simp [qf]; ring

private theorem hasDerivAt_qf {t : ℝ} (h : t ∈ Uo) : HasDerivAt qf (rf t - pf t * qf t) t := by
  refine (hasDerivAt_eval (hasDerivAt_Qf h)).congr_deriv ?_
  simp [qf, rf]

private theorem hasDerivAt_mf {t : ℝ} (h : t ∈ Uo) : HasDerivAt (fun t =>
    ef t 0) (qf t * ef t 0) t := by
  refine (hasDerivAt_eval (hasDerivAt_ef h)).congr_deriv ?_
  simp [qf]; ring

private theorem hasDerivAt_rf {t : ℝ} (h : t ∈ Uo) : HasDerivAt rf
    (To t (vec airy2 t) 0 - Bo t (To t (vec airyD t)) 0 * qf t) t := by
  refine (hasDerivAt_eval (hasDerivAt_To_apply h (hasDerivAt_a1 t))).congr_deriv ?_
  simp [qf]; ring

private theorem painleve {t : ℝ} (h : t ∈ Uo) :
    HasDerivAt (fun t => rf t - pf t * qf t) (t * qf t + 2 * qf t ^ 3) t := by
  refine ((hasDerivAt_rf h).fun_sub ((hasDerivAt_pf h).mul (hasDerivAt_qf h))).congr_deriv ?_
  rw [Ta2 h]
  have h1 := (hasDerivAt_Bo t).clm_apply (hasDerivAt_Qf h)
  have h2 : HasDerivAt (fun t => Bo t (To t (vec airy t))) (-(qf t • To t (vec airy t))) t := by
    refine (hasDerivAt_Pf h).congr_of_eventuallyEq ?_
    filter_upwards [Uo_open.mem_nhds h] with s hs
    exact To_comm hs _
  have h3 := congrArg (fun f : EE => f 0) (h1.unique h2)
  simp only [map_sub, map_smul, FunLike.coe_sub,
    FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_neg,
    Pi.neg_apply] at h3
  rw [To_comm h (vec airy t)] at h3
  change _ + (_ - pf t * pf t) = -(qf t * qf t) at h3
  linear_combination (-qf t) * h3

/-- The normalised saddle-point integral of the Airy function. -/
private noncomputable def asyI (ε : ℝ) : ℂ :=
  ∫ v : ℝ, Complex.exp (-(v : ℂ) ^ 2 - Complex.I * ((v : ℂ) ^ 3 * ε / 3))

private theorem norm_asy (ε v : ℝ) :
    ‖Complex.exp (-(v : ℂ) ^ 2 - Complex.I * ((v : ℂ) ^ 3 * ε / 3))‖ = Real.exp (-1 * v ^ 2) := by
  have h : -(v : ℂ) ^ 2 - Complex.I * ((v : ℂ) ^ 3 * ε / 3) =
      ((-1 * v ^ 2 : ℝ) : ℂ) + ((-(v ^ 3 * ε / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.norm_exp, h]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring_nf

private theorem tendsto_asyI : Tendsto asyI (𝓝 0) (𝓝 (Real.sqrt Real.pi : ℂ)) := by
  have h0 : asyI 0 = (Real.sqrt Real.pi : ℂ) := by
    have h := integral_gaussian 1
    rw [div_one] at h
    rw [asyI, ← h, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp
  have hc : Continuous asyI := by
    refine continuous_of_dominated (bound := fun v => Real.exp (-1 * v ^ 2))
      (fun ε => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun ε => ae_of_all _ fun v => (norm_asy ε v).le)
      (integrable_exp_neg_mul_sq one_pos) (ae_of_all _ fun v => by fun_prop)
  rw [← h0]
  exact hc.tendsto 0

private theorem amom_scale {r : ℝ} (hr : 0 < r) :
    amom 0 (r ^ 2) (r ^ 4) =
      ((Real.exp (-(2 / 3 * r ^ 6)) * r⁻¹ : ℝ) : ℂ) * asyI ((r⁻¹) ^ 3) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := Measure.integral_comp_div (fun u : ℝ => aker (r ^ 2) (r ^ 4) u) r
  rw [abs_of_pos hr] at h
  have h1 : ∀ v : ℝ, aker (r ^ 2) (r ^ 4) (v / r) = (Real.exp (-(2 / 3 * r ^ 6)) : ℂ) *
      Complex.exp (-(v : ℂ) ^ 2 - Complex.I * ((v : ℂ) ^ 3 * ((r⁻¹ ^ 3 : ℝ) : ℂ) / 3)) := by
    intro v
    rw [aker, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (3 * (r : ℂ) ^ 3 * v ^ 2 + v ^ 3 * Complex.I) * Complex.I_sq
  simp_rw [h1] at h
  rw [integral_const_mul] at h
  simp only [amom, pow_zero, one_mul]
  rw [Complex.real_smul] at h
  have h2 : ∫ u : ℝ, aker (r ^ 2) (r ^ 4) u = (r : ℂ)⁻¹ * ((r : ℂ) * ∫ u : ℝ,
      aker (r ^ 2) (r ^ 4) u) := by rw [inv_mul_cancel_left₀ hrc]
  rw [h2, ← h, asyI]
  push_cast; ring

private theorem airy_asymp : Tendsto (fun s => airy s * airyG s) atTop (𝓝 1) := by
  have hr : Tendsto (fun s : ℝ => s ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h1 : Tendsto (fun s : ℝ => ((s ^ (1 / 4 : ℝ))⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using hr.inv_tendsto_atTop.pow 3
  have h2 := (Complex.continuous_re.tendsto _).comp (tendsto_asyI.comp h1)
  have h3 := h2.mul_const ((Real.sqrt Real.pi)⁻¹)
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Complex.ofReal_re, mul_inv_cancel₀ hp.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have r0 : 0 < s ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
  have e4 : (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have e6 : s ^ (3 / 2 : ℝ) = (s ^ (1 / 4 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have h := amom_scale r0
  rw [e4] at h
  rw [airy_eq (δ := (s ^ (1 / 4 : ℝ)) ^ 2) (by positivity), h, Complex.re_ofReal_mul, airyG, e6]
  set r := s ^ (1 / 4 : ℝ)
  simp only [Function.comp]
  have e : Real.exp (-(2 / 3 * r ^ 6)) * Real.exp (2 / 3 * r ^ 6) = 1 := by
    rw [← Real.exp_add]; simp
  have epi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  set A := (asyI (r⁻¹ ^ 3)).re
  set p := Real.sqrt Real.pi
  rw [epi]
  generalize Real.exp (-(2 / 3 * r ^ 6)) = E1 at *
  generalize Real.exp (2 / 3 * r ^ 6) = E2 at *
  field_simp
  linear_combination (-A) * e

private theorem Hk_norm {g : ℝ → ℝ} (hg : ExpB g) (t0 : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ≥ t0,
    ‖Hk g t‖ ≤ C * Real.exp (-(1 / 2) * t) ∧ ‖vec g t‖ ≤ C * Real.exp (-(1 / 2) * t) := by
  obtain ⟨C, hC, h⟩ := hg.2 t0
  refine ⟨2 * C, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have := Kop_norm_le (hg.good t) (C := C * Real.exp (-(1 / 2) * t)) (by positivity)
      fun x y hy => ExpB.shk_le hC (fun z hz => h z (le_trans ht hz)) x hy
    rw [Hk]; linarith
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [vec_apply hg]
    have hx := le_max_right x 0
    refine (h _ (by linarith)).trans ?_
    have h1 : Real.exp (-(1 / 2) * (t + max x 0)) ≤ Real.exp (-(1 / 2) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hC
    have h3 : 0 ≤ C * Real.exp (-(1 / 2) * t) := by positivity
    linarith

private theorem tendsto_ehalf (C : ℝ) :
    Tendsto (fun t : ℝ => C * Real.exp (-(1 / 2) * t)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun y : ℝ => -(1 / 2) * y) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C

private theorem tendsto_Bo : Tendsto (fun t => ‖Bo t‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := Hk_norm expB0 0
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg (Bo s)) ?_ (tendsto_ehalf C)
  filter_upwards [eventually_ge_atTop 0] with t ht using (h t ht).1

private theorem tendsto_vec : Tendsto (fun t => ‖vec airy t‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := Hk_norm expB0 0
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_ehalf C)
  filter_upwards [eventually_ge_atTop 0] with t ht using (h t ht).2

private theorem Uo_large : ∃ t1, ∀ t ≥ t1, t ∈ Uo ∧ ∀ f, ‖To t f‖ ≤ 2 * ‖f‖ := by
  obtain ⟨t1, h⟩ := eventually_atTop.mp
    (tendsto_Bo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨t1, fun t ht => ?_⟩
  have hb := h t ht
  have h0 := norm_nonneg (Bo t)
  have hU : t ∈ Uo := ban_unit (R := EE →L[ℝ] EE) hb
  refine ⟨hU, fun f => ?_⟩
  have h2 : ‖Bo t (Bo t (To t f))‖ ≤ 1 / 2 * (1 / 2 * ‖To t f‖) :=
    ((Bo t).le_of_opNorm_le hb.le _).trans
      (mul_le_mul_of_nonneg_left ((Bo t).le_of_opNorm_le hb.le _) (by norm_num))
  have h3 : ‖To t f‖ ≤ ‖f‖ + ‖Bo t (Bo t (To t f))‖ := by
    conv_lhs => rw [To_right hU f]
    exact norm_add_le _ _
  have := norm_nonneg f
  linarith

private theorem Bo_zero_le : ∃ t1, 0 < t1 ∧ ∀ t ≥ t1, ∀ f, |Bo t f 0| * airyG t ≤ 4 * ‖f‖ := by
  obtain ⟨t1, h⟩ := eventually_atTop.mp
    ((airy_asymp.abs.eventually (gt_mem_nhds (by norm_num : |(1 : ℝ)| < 2))).and
      (eventually_ge_atTop 1))
  refine ⟨max t1 1, by positivity, fun t ht f => ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have hG := airyG_pos (by linarith : 0 < t)
  rw [← le_div_iff₀ hG, Bo, Hk_apply expB0, max_self, add_zero]
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖airy (t + y) * f y‖ ≤ (2 / airyG t * ‖f‖) * Real.exp (-(1 / 2) * y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy : 0 < y := hy
    have h1 := (h (t + y) (by linarith [le_max_left t1 1])).1
    have hG' := airyG_pos (by linarith : 0 < t + y)
    rw [abs_mul, abs_of_pos hG'] at h1
    have h2 := airyG_growth ht1 (by linarith : t ≤ t + y)
    rw [add_sub_cancel_left] at h2
    have h3 : |airy (t + y)| * Real.exp y ≤ 2 / airyG t := by
      rw [le_div_iff₀ hG]
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (airy (t + y)))
      linarith
    have h4 : |airy (t + y)| ≤ 2 / airyG t * Real.exp (-(1 / 2) * y) := by
      calc |airy (t + y)| = |airy (t + y)| * Real.exp y * Real.exp (-y) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 2 / airyG t * Real.exp (-(1 / 2) * y) := by gcongr; linarith
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul h4 (f.norm_coe_le_norm y) (norm_nonneg _) (by positivity)
  refine (norm_integral_le_of_norm_le (int_half _) hb).trans (le_of_eq ?_)
  rw [integral_half]; ring

private theorem qf_asymp : Tendsto (fun s => qf s * airyG s) atTop (𝓝 1) := by
  obtain ⟨t1, h1⟩ := Uo_large
  obtain ⟨t2, h20, h2⟩ := Bo_zero_le
  have h3 : Tendsto (fun s => 4 * (‖Bo s‖ * (2 * ‖vec airy s‖))) atTop (𝓝 0) := by
    simpa using (tendsto_Bo.mul (tendsto_vec.const_mul 2)).const_mul 4
  have h4 : Tendsto (fun s => (qf s - airy s) * airyG s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop t1, eventually_ge_atTop t2] with t ht ht'
    have hU := (h1 t ht).1
    have hG := airyG_pos (by linarith : 0 < t)
    have e := congrArg (fun f : EE => f 0) (To_right hU (vec airy t))
    simp only [FunLike.coe_add, Pi.add_apply] at e
    rw [vec_apply expB0, max_self, add_zero] at e
    rw [qf, e, add_sub_cancel_left, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hG.le]
    refine (h2 t ht' _).trans ?_
    gcongr
    refine ((Bo t).le_opNorm _).trans ?_
    gcongr
    exact (h1 t ht).2 _
  have h5 := h4.add airy_asymp
  rw [zero_add] at h5
  refine h5.congr fun s => by ring

private theorem gron {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F F' : ℝ → V} {a K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hF : ∀ t > a, HasDerivAt F (F' t) t)
    (hb : ∀ t > a, t ≤ a + 1 → ‖F' t‖ ≤ K * ‖F t‖ + ε) :
    ∃ M, ∀ t > a, t ≤ a + 1 → ‖F t‖ ≤ M := by
  refine ⟨gronwallBound ‖F (a + 1)‖ K ε 1, fun t ht ht' => ?_⟩
  have hd : ∀ s ∈ Set.Icc 0 (a + 1 - t), HasDerivAt (fun s => F (a + 1 - s)) (-F' (a + 1 - s)) s :=
    fun s hs => by
      have := (hF (a + 1 - s) (by linarith [hs.2])).scomp s
        ((hasDerivAt_id s).const_sub (a + 1))
      rw [neg_one_smul] at this
      exact this
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => F (a + 1 - s))
    (f' := fun s => -F' (a + 1 - s)) (δ := ‖F (a + 1)‖) (K := K) (ε := ε) (a := 0)
    (b := a + 1 - t) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp)
    (fun s hs => by
      rw [norm_neg]
      exact hb _ (by linarith [hs.2]) (by linarith [hs.1]))
    (a + 1 - t) ⟨by linarith, le_rfl⟩
  simp only [sub_sub_cancel, sub_zero] at h
  exact h.trans (gronwallBound_mono (norm_nonneg _) hε hK (by linarith))

private theorem qf_eq_ray {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (ha : Tendsto (fun s => q s * airyG s) atTop (𝓝 1)) {T : ℝ} (hT : ∀ t > T, t ∈ Uo) :
    ∀ t > T, qf t = q t := by
  have h1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv q) := by
    have : ContDiff ℝ 1 (deriv q) := ((contDiff_succ_iff_deriv (n := 1)).mp hq).2.2
    exact this.differentiable (by norm_num)
  exact pii_unique (fun t ht => hasDerivAt_qf (hT t ht)) (fun t ht => painleve (hT t ht))
    (fun t _ => (h1 t).hasDerivAt) (fun t _ => by rw [← hq_ode]; exact (h2 t).hasDerivAt)
    qf_asymp ha

private theorem unit_near {t s M : ℝ} (ht : t ∈ Uo) (hM : ‖To t‖ ≤ M)
    (h : M * ‖Bo s * Bo s - Bo t * Bo t‖ < 1) : s ∈ Uo :=
  ban_near (R := EE →L[ℝ] EE) ht (Ring.mul_inverse_cancel _ ht) hM h

private theorem Uo_all {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (ha : Tendsto (fun s => q s * airyG s) atTop (𝓝 1)) (t : ℝ) : t ∈ Uo := by
  by_contra hcon
  obtain ⟨t1, h1⟩ := Uo_large
  set A : Set ℝ := Uoᶜ
  have hbd : BddAbove A := ⟨t1, fun s hs => by
    by_contra h; push Not at h; exact hs (h1 s h.le).1⟩
  have hmem : sSup A ∈ A := Uo_open.isClosed_compl.csSup_mem ⟨t, hcon⟩ hbd
  set a := sSup A
  have hray : ∀ s > a, s ∈ Uo := fun s hs => by
    by_contra h; exact absurd (le_csSup hbd h) (not_le.mpr hs)
  have heq := qf_eq_ray hq hq_ode ha hray
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := a + 1)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, by linarith⟩)
  obtain ⟨C, hC, hB⟩ := Hk_norm expB0 a
  set N := C * Real.exp (-(1 / 2) * a) with hN
  have hN0 : 0 ≤ N := by positivity
  have hBN : ∀ s ≥ a, ‖Bo s‖ ≤ N ∧ ‖vec airy s‖ ≤ N := fun s hs => by
    have e : C * Real.exp (-(1 / 2) * s) ≤ N :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
    exact ⟨(hB s hs).1.trans e, (hB s hs).2.trans e⟩
  have hQ : ∀ s > a, ‖To s (vec airy s)‖ ≤ N + N * ‖To s (Bo s (vec airy s))‖ := fun s hs => by
    conv_lhs => rw [To_right (hray s hs), To_comm (hray s hs)]
    exact (norm_add_le _ _).trans (add_le_add (hBN s hs.le).2
      ((Bo s).le_of_opNorm_le (hBN s hs.le).1 _))
  obtain ⟨M, hM⟩ := gron (a := a) (K := K * N) (ε := K * N) (by positivity) (by positivity)
    (fun s hs => hasDerivAt_Pf (hray s hs)) (fun s hs hs' => by
      rw [norm_neg, norm_smul, heq s hs]
      calc _ ≤ K * (N + N * ‖To s (Bo s (vec airy s))‖) := by
            gcongr
            · exact hK s ⟨hs.le, hs'⟩
            · exact hQ s hs
        _ = _ := by ring)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (a + 1) (by simp) le_rfl)
  obtain ⟨M', hM'⟩ := gron (V := EE →L[ℝ] EE) (F := To)
    (F' := fun t => To t * (Bo1 t * Bo t + Bo t * Bo1 t) * To t) (a := a) (K :=
        N * (N + N * M)) (ε := 0) (by positivity) le_rfl
    (fun s hs => hasDerivAt_To (hray s hs)) (fun s hs hs' => by
      rw [add_zero]
      refine ContinuousLinearMap.opNorm_le_bound (To s * (Bo1 s * Bo s + Bo s * Bo1 s) * To s)
        (by positivity) fun f => ?_
      rw [To_deriv_apply, norm_neg, norm_smul]
      have e0 : ‖Bo s (To s f)‖ ≤ N * (‖To s‖ * ‖f‖) :=
        ((Bo s).le_of_opNorm_le (hBN s hs.le).1 (To s f)).trans
          (mul_le_mul_of_nonneg_left ((To s).le_opNorm f) hN0)
      have e1 := ((Bo s (To s f)).norm_coe_le_norm 0).trans e0
      have e2 : ‖To s (vec airy s)‖ ≤ N + N * M := (hQ s hs).trans (by
        gcongr; exact hM s hs hs')
      calc _ ≤ N * (‖To s‖ * ‖f‖) * (N + N * M) := by gcongr
        _ = _ := by ring)
  have hM0' : 0 ≤ M' := (norm_nonneg (To (a + 1))).trans (hM' (a + 1) (by simp) le_rfl)
  have hc : Tendsto (fun s => M' * ‖Bo a * Bo a - Bo s * Bo s‖) (𝓝[>] a) (𝓝 0) := by
    exact (ban_tend (R := EE →L[ℝ] EE) (hasDerivAt_Bo a) M').mono_left nhdsWithin_le_nhds
  have h9 := hc.eventually (gt_mem_nhds one_pos)
  have h10 : ∀ᶠ s in 𝓝[>] a, s ∈ Set.Ioc a (a + 1) := Ioc_mem_nhdsGT (by linarith)
  obtain ⟨s, hs1, hs3, hs2⟩ := (h9.and h10).exists
  exact hmem (unit_near (hray s hs3) (hM' s hs3 hs2) hs1)

private theorem Bo_ef {t : ℝ} (h : t ∈ Uo) : Bo t (ef t) = 1 - ef t := by
  have h4 : To t (Bo t (1 - Bo t 1)) + To t (1 - Bo t 1) = 1 := by
    rw [← map_add]
    convert To_left h 1 using 2
    rw [map_sub]; abel
  rw [ef, To_comm h]; exact eq_sub_of_add_eq h4

private theorem norm_one_EE : ‖(1 : EE)‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => by simp

private theorem tendsto_ef : Tendsto (fun t => ef t 0) atTop (𝓝 1) := by
  obtain ⟨t1, h1⟩ := Uo_large
  have h3 : Tendsto (fun s => ‖Bo s‖ * (2 * (1 + ‖Bo s‖))) atTop (𝓝 0) := by
    simpa using tendsto_Bo.mul ((tendsto_Bo.const_add 1).const_mul 2)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop t1] with t ht
  obtain ⟨hU, hT⟩ := h1 t ht
  have e := congrArg (fun f : EE => f 0) (Bo_ef hU)
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one,
    Pi.one_apply] at e
  rw [← neg_sub, ← e, norm_neg]
  refine ((Bo t (ef t)).norm_coe_le_norm 0).trans (((Bo t).le_opNorm _).trans ?_)
  gcongr
  refine (hT _).trans ?_
  gcongr
  refine (norm_sub_le _ _).trans (add_le_add norm_one_EE ?_)
  exact ((Bo t).le_opNorm 1).trans (mul_le_of_le_one_right (norm_nonneg _) norm_one_EE)

private theorem ef_ne_zero (hU : ∀ t, t ∈ Uo) {q : ℝ → ℝ} (hq : Continuous q) (hqf :
    ∀ t, qf t = q t)
    (t : ℝ) : ef t 0 ≠ 0 := by
  intro h0
  have hW : ∀ s, HasDerivAt (fun s => ef s 0 * Real.exp (-∫ x in t..s, q x)) 0 s := fun s => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable t s)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).neg.exp
    refine ((hasDerivAt_mf (hU s)).mul h1).congr_deriv ?_
    rw [hqf]; ring
  have h2 : ∀ s, ef s 0 = 0 := fun s => by
    have := is_const_of_deriv_eq_zero (fun s => (hW s).differentiableAt) (fun s => (hW s).deriv) s t
    simp only [intervalIntegral.integral_same, h0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right (Real.exp_pos _).ne'
  have h3 : Tendsto (fun t => ef t 0) atTop (𝓝 0) := by simp [h2]
  exact one_ne_zero (tendsto_nhds_unique tendsto_ef h3)

private theorem pf_le : ∃ t1 C, 0 ≤ C ∧ ∀ t ≥ t1, |pf t| ≤ C * Real.exp (-t) := by
  obtain ⟨t1, h1⟩ := Uo_large
  obtain ⟨C, hC, hB⟩ := Hk_norm expB0 0
  refine ⟨max t1 0, 2 * (C * C), by positivity, fun t ht => ?_⟩
  obtain ⟨hU, hT⟩ := h1 t ((le_max_left _ _).trans ht)
  obtain ⟨b1, b2⟩ := hB t ((le_max_right _ _).trans ht)
  refine ((To t (Bo t (vec airy t))).norm_coe_le_norm 0).trans ((hT _).trans ?_)
  have h2 : ‖Bo t (vec airy t)‖ ≤ (C * Real.exp (-(1 / 2) * t)) * (C * Real.exp (-(1 / 2) * t)) :=
    ((Bo t).le_of_opNorm_le b1 _).trans (mul_le_mul_of_nonneg_left b2 (by positivity))
  have h3 : Real.exp (-t) = Real.exp (-(1 / 2) * t) * Real.exp (-(1 / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  linarith

private theorem pf_integrable (hU : ∀ t, t ∈ Uo) (s : ℝ) : IntegrableOn pf (Set.Ioi s) := by
  obtain ⟨t1, C, hC, h⟩ := pf_le
  have hc : Continuous pf := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pf (hU t)).continuousAt
  refine integrable_of_isBigO_exp_neg one_pos hc.continuousOn (.of_bound C ?_)
  filter_upwards [eventually_ge_atTop t1] with x hx
  simpa [abs_of_pos (Real.exp_pos _)] using h x hx

/-- Fubini-free form of `∫ₛ^∞ ∫ₜ^∞ q² = ∫ₛ^∞ (x - s) q²`. -/
private theorem integral_pf (hU : ∀ t, t ∈ Uo) (s : ℝ)
    (hi : IntegrableOn (fun x => (x - s) * qf x ^ 2) (Set.Ioi s)) :
    ∫ x in Set.Ioi s, pf x = ∫ x in Set.Ioi s, (x - s) * qf x ^ 2 := by
  obtain ⟨t1, C, hC, h⟩ := pf_le
  have hd : ∀ x, HasDerivAt (fun x => (x - s) * pf x) (pf x - (x - s) * qf x ^ 2) x := fun x => by
    refine (((hasDerivAt_id x).sub_const s).mul (hasDerivAt_pf (hU x))).congr_deriv ?_
    simp only [id]; ring
  have hlim : Tendsto (fun x => (x - s) * pf x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => C * (x * Real.exp (-x)) + |s| * (C * Real.exp (-x))) atTop
        (𝓝 0) := by
      have e1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have e2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero
      simpa using (e1.const_mul C).add ((e2.const_mul C).const_mul |s|)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop t1, eventually_ge_atTop 0] with x hx hx0
    rw [norm_mul]
    have e3 : ‖x - s‖ ≤ x + |s| := by
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_of_nonneg hx0, Real.norm_eq_abs]
    calc _ ≤ (x + |s|) * (C * Real.exp (-x)) :=
        mul_le_mul e3 (h x hx) (norm_nonneg (pf x)) (by positivity)
      _ = _ := by ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun x _ => hd x)
    ((pf_integrable hU s).sub hi) hlim
  rw [integral_sub (pf_integrable hU s) hi] at this
  simp only [sub_self, zero_mul] at this
  linarith

/-- The functional `f ↦ (B f)(0)`. -/
private noncomputable def lam (t : ℝ) : EE →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp (Bo t)

private theorem lam_apply (t : ℝ) (f : EE) : lam t f = Bo t f 0 := rfl

/-- The limiting operator of the edge kernels. -/
private noncomputable def KKo (t : ℝ) : EE →L[ℝ] EE := Bo t * Bo t + (lam t).smulRight (1 - Bo t 1)

/-- The limiting section of the edge kernels. -/
private noncomputable def kvec (t : ℝ) : EE := Bo t (vec airy t) + airy t • (1 - Bo t 1)

private theorem KKo_apply (t : ℝ) (f : EE) :
    KKo t f = Bo t (Bo t f) + Bo t f 0 • (1 - Bo t 1) := rfl

private theorem KKo_unit {t : ℝ} (h : t ∈ Uo) (hm : ef t 0 ≠ 0) : IsUnit (1 - KKo t) := by
  set m := ef t 0 with hmdef
  have hlam : lam t (ef t) = 1 - m := by
    rw [lam_apply, Bo_ef h]; simp [hmdef]
  have hTe : To t (1 - Bo t 1) = ef t := rfl
  have hR : ∀ f : EE, (1 - KKo t) f = f - Bo t (Bo t f) - lam t f • (1 - Bo t 1) := fun f => by
    change f - KKo t f = _
    rw [KKo_apply, lam_apply]; abel
  -- the inverse is `f ↦ T f + m⁻¹ λ(T f) e`
  set S : EE →L[ℝ] EE := (1 + (lam t).smulRight (m⁻¹ • ef t)) * To t with hS
  have hSa : ∀ f, S f = To t f + lam t (To t f) • (m⁻¹ • ef t) := fun f => rfl
  have h1 : S * (1 - KKo t) = 1 := by
    ext1 f
    change S ((1 - KKo t) f) = f
    rw [hR, hSa, map_sub, To_left h, map_smul, hTe, map_sub, map_smul, hlam, smul_eq_mul]
    have e : (lam t f - lam t f * (1 - m)) • (m⁻¹ • ef t) = lam t f • ef t := by
      rw [smul_smul]; congr 1; field_simp; ring
    rw [e]; abel
  have h2 : (1 - KKo t) * S = 1 := by
    ext1 f
    change (1 - KKo t) (S f) = f
    have e1 : ∀ g : EE, To t g - Bo t (Bo t (To t g)) = g := fun g =>
      sub_eq_of_eq_add (To_right h g)
    have e2 := e1 (1 - Bo t 1)
    rw [hTe] at e2
    rw [hR, hSa]
    simp only [map_add, map_smul, hlam, smul_eq_mul]
    set c := lam t (To t f)
    have e3 : c + c * (m⁻¹ * (1 - m)) = c * m⁻¹ := by field_simp; ring
    rw [e3, smul_smul]
    have e4 : To t f + (c * m⁻¹) • ef t - (Bo t (Bo t (To t f)) +
        c • m⁻¹ • Bo t (Bo t (ef t))) - (c * m⁻¹) • (1 - Bo t 1) =
        (To t f - Bo t (Bo t (To t f))) + (c * m⁻¹) • ((ef t - Bo t (Bo t (ef t))) -
          (1 - Bo t 1)) := by
      module
    rw [e4, e1, e2]; simp
  exact ⟨⟨1 - KKo t, S, h2, h1⟩, rfl⟩

private theorem KKo_solve {t : ℝ} (h : t ∈ Uo) {r : EE} (hr : r = KKo t r + kvec t) :
    r 0 = qf t + pf t := by
  have hTe : To t (1 - Bo t 1) = ef t := rfl
  set c := Bo t r 0 + airy t with hc
  have h1 : r - Bo t (Bo t r) = Bo t (vec airy t) + c • (1 - Bo t 1) := by
    have h0 : r - Bo t (Bo t r) = KKo t r + kvec t - Bo t (Bo t r) :=
      congrArg (fun f => f - Bo t (Bo t r)) hr
    rw [h0, KKo_apply, kvec, hc, add_smul]; abel
  have h2 := To_left h r
  rw [h1, map_add, map_smul, hTe] at h2
  have h3 := congrArg (fun f : EE => f 0) h2
  have h4 := congrArg (fun f : EE => Bo t f 0) h2
  have h5 := congrArg (fun f : EE => f 0) (To_right h (vec airy t))
  rw [To_comm h] at h5
  simp only [map_add, map_smul, Bo_ef h, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one,
    Pi.one_apply] at h3 h4 h5
  rw [vec_apply expB0, max_self, add_zero] at h5
  change qf t = _ at h5
  change pf t + _ = _ at h3
  rw [← h3, h5]
  linear_combination hc - h4

private theorem solve_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ι : Type*} {l : Filter ι} {K : ι → V →L[ℝ] V} {K0 : V →L[ℝ] V} {k : ι → V} {k0 : V}
    (hU : IsUnit (1 - K0)) (hK : Tendsto K l (𝓝 K0)) (hk : Tendsto k l (𝓝 k0)) :
    (∀ᶠ i in l, IsUnit (1 - K i)) ∧
      Tendsto (fun i => Ring.inverse (1 - K i) (k i)) l (𝓝 (Ring.inverse (1 - K0) k0)) := by
  obtain ⟨h1, h2⟩ := ban_solve (R := V →L[ℝ] V) hU hK
  refine ⟨h1, ?_⟩
  exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.tendsto
    (Ring.inverse (1 - K0), k0)).comp (h2.prodMk_nhds hk)

/-- Convergence of logarithmic derivatives with a uniform exponential bound. -/
private theorem log_limit {D : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s G c : ℝ} (hc : 0 < c) (R : ℕ → ℝ → ℝ)
    (hder : ∀ᶠ n in atTop, ∀ t ≥ s, HasDerivAt (fun t => Real.log (D n t)) (R n t) t)
    (hb : ∀ᶠ n in atTop, ∀ t ≥ s, |R n t| ≤ G * Real.exp (-c * t))
    (hpos : ∀ᶠ n in atTop, ∀ t, 0 < D n t) (hone : ∀ᶠ n in atTop, Tendsto (D n) atTop (𝓝 1))
    (hlim : ∀ t, Tendsto (fun n => R n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => D n s) atTop (𝓝 (Real.exp (-∫ x in Set.Ioi s, g x))) := by
  have hgi : IntegrableOn (fun t => G * Real.exp (-c * t)) (Set.Ioi s) :=
    (exp_neg_integrableOn_Ioi s hc).const_mul G
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun t => R n t)
      (volume.restrict (Set.Ioi s)) := by
    filter_upwards [hder] with n h1
    refine (measurable_deriv fun t => Real.log (D n t)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (h1 t (le_of_lt ht)).deriv
  have hbae : ∀ᶠ n in atTop, ∀ᵐ t ∂(volume.restrict (Set.Ioi s)),
      ‖R n t‖ ≤ G * Real.exp (-c * t) := by
    filter_upwards [hb] with n h1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h1 t (le_of_lt ht)
  have hint : Tendsto (fun n => ∫ t in Set.Ioi s, R n t) atTop
      (𝓝 (∫ t in Set.Ioi s, g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ hmeas hbae hgi
      (ae_of_all _ fun t => hlim t)
  refine ((Real.continuous_exp.tendsto _).comp hint.neg).congr' ?_
  filter_upwards [hder, hmeas, hbae, hpos, hone] with n h1 h2 h3 h4 h5
  have h6 : Tendsto (fun t => Real.log (D n t)) atTop (𝓝 0) := by
    simpa using h5.log one_ne_zero
  have h7 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun t ht => h1 t ht)
    (Integrable.mono' hgi h2 h3) h6
  simp only [Function.comp]
  rw [h7, zero_sub, neg_neg, Real.exp_log (h4 s)]

/-- The solution of `r = K r + k` when `1 - K` is invertible (defined via `Ring.inverse`). -/
private noncomputable def solR (K : EE →L[ℝ] EE) (k : EE) : EE := Ring.inverse (1 - K) k

private theorem solR_eq {K : EE →L[ℝ] EE} (h : IsUnit (1 - K)) (k : EE) :
    solR K k = K (solR K k) + k := by
  have h1 := congrArg (fun A : EE →L[ℝ] EE => A k) (Ring.mul_inverse_cancel _ h)
  have h2 : solR K k - K (solR K k) = k := h1
  exact sub_eq_iff_eq_add'.mp h2

private theorem solR_lim {t : ℝ} (hU : t ∈ Uo) (hm : ef t 0 ≠ 0) {ι : Type*} {l : Filter ι}
    {K : ι → EE →L[ℝ] EE} {k : ι → EE} (hK : Tendsto K l (𝓝 (KKo t)))
    (hk : Tendsto k l (𝓝 (kvec t))) : (∀ᶠ p in l, IsUnit (1 - K p)) ∧
      Tendsto (fun p => solR (K p) (k p) 0) l (𝓝 (qf t + pf t)) := by
  obtain ⟨h1, h2⟩ := solve_near (KKo_unit hU hm) hK hk
  refine ⟨h1, ?_⟩
  rw [← KKo_solve hU (solR_eq (KKo_unit hU hm) (kvec t))]
  exact ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).continuous.tendsto _).comp h2

private theorem solR_tail {K : EE →L[ℝ] EE} {k : EE} {b : ℝ} (h1 : ‖K‖ < 1 / 2) (h2 : ‖k‖ ≤ b) :
    IsUnit (1 - K) ∧ |solR K k 0| ≤ 2 * b := by
  have hu : IsUnit (1 - K) :=
    isUnit_one_sub_of_norm_lt_one (R := EE →L[ℝ] EE) (h1.trans (by norm_num))
  refine ⟨hu, ?_⟩
  have h7 : ‖solR K k‖ ≤ ‖K (solR K k)‖ + ‖k‖ := by
    conv_lhs => rw [solR_eq hu]
    exact norm_add_le _ _
  have h8 : ‖K (solR K k)‖ ≤ 1 / 2 * ‖solR K k‖ := K.le_of_opNorm_le h1.le _
  have h9 := (solR K k).norm_coe_le_norm 0
  rw [Real.norm_eq_abs] at h9
  linarith

private theorem comp_bound {P : ℕ → ℝ → Prop} {R : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (loc : ∀ t, (∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, P p.1 p.2) ∧
      Tendsto (fun p : ℕ × ℝ => R p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t))) (s T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ t ∈ Set.Icc s T, P n t ∧ |R n t| ≤ M := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨|M0| + 1, by positivity, ?_⟩
  have h1 := (isCompact_Icc (a := s) (b := T)).mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℕ))
    (s := {p : ℕ × ℝ | P p.1 p.2 ∧ |R p.1 p.2| ≤ |M0| + 1}) (fun t ht => by
      obtain ⟨h2, h3⟩ := loc t
      have h4 := (h3.sub_const (g t)).abs
      rw [sub_self, abs_zero] at h4
      filter_upwards [h2, h4.eventually (gt_mem_nhds one_pos)] with p hp1 hp2
      refine ⟨hp1, ?_⟩
      have h5 := hM0 t ht
      rw [Real.norm_eq_abs] at h5
      have h6 := abs_sub_abs_le_abs_sub (R p.1 p.2) (g t)
      have h7 := le_abs_self M0
      linarith)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.mp h1
  filter_upwards [ha] with n hn t ht
  exact hab hn (subset_of_mem_nhdsSet hb ht)

private theorem slice_lim {R : ℕ → ℝ → ℝ} {t a : ℝ}
    (h : Tendsto (fun p : ℕ × ℝ => R p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 a)) :
    Tendsto (fun n => R n t) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n : ℕ => (n, t)) atTop (atTop ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact h.comp h1

/-- **Abstract edge limit.** Convergence of the logarithmic-derivative data implies convergence of
the distribution functions. -/
private theorem edge_limit (hU : ∀ t, t ∈ Uo) (hm : ∀ t, ef t 0 ≠ 0)
    {D : ℕ → ℝ → ℝ} {K : ℕ → ℝ → EE →L[ℝ] EE} {k : ℕ → ℝ → EE}
    (hpos : ∀ᶠ n in atTop, ∀ t, 0 < D n t)
    (hD : ∀ᶠ n in atTop, ∀ t, ∀ r : EE, r = K n t r + k n t → HasDerivAt (D n) (r 0 * D n t) t)
    (hone : ∀ᶠ n in atTop, Tendsto (D n) atTop (𝓝 1))
    (hK : ∀ t, Tendsto (fun p : ℕ × ℝ => K p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (KKo t)))
    (hk : ∀ t, Tendsto (fun p : ℕ × ℝ => k p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (kvec t)))
    {T C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (htl : ∀ᶠ n in atTop, ∀ t ≥ T,
      ‖K n t‖ ≤ C * Real.exp (-c * t) ∧ ‖k n t‖ ≤ C * Real.exp (-c * t))
    (s : ℝ) : Tendsto (fun n => D n s) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi s, (qf x + pf x)))) := by
  have loc : ∀ t, (∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, IsUnit (1 - K p.1 p.2)) ∧
      Tendsto (fun p : ℕ × ℝ => solR (K p.1 p.2) (k p.1 p.2) 0) (atTop ×ˢ 𝓝 t)
        (𝓝 (qf t + pf t)) := fun t => solR_lim (hU t) (hm t) (hK t) (hk t)
  have hexp : Tendsto (fun t : ℝ => C * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => -c * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    (hexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hcont : Continuous fun t => qf t + pf t := by
    have h1 : Continuous qf := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_qf (hU t)).continuousAt
    have h2 : Continuous pf := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pf (hU t)).continuousAt
    exact h1.add h2
  obtain ⟨M, hM, hcomp⟩ := comp_bound (P := fun n t => IsUnit (1 - K n t))
    (R := fun n t => solR (K n t) (k n t) 0) hcont loc s (max T T0)
  have hbound : ∀ᶠ n in atTop, ∀ t ≥ s, IsUnit (1 - K n t) ∧ |solR (K n t) (k n t) 0| ≤
      (M * Real.exp (c * max T T0) + 2 * C) * Real.exp (-c * t) := by
    filter_upwards [hcomp, htl] with n h1 h2 t ht
    have h6 : 0 ≤ C * Real.exp (-c * t) := by positivity
    rcases le_total t (max T T0) with h | h
    · obtain ⟨h3, h4⟩ := h1 t ⟨ht, h⟩
      refine ⟨h3, h4.trans ?_⟩
      have h5 : 1 ≤ Real.exp (c * max T T0) * Real.exp (-c * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have h7 := mul_le_mul_of_nonneg_left h5 hM
      linarith
    · obtain ⟨h3, h4⟩ := h2 t ((le_max_left _ _).trans h)
      obtain ⟨h7, h8⟩ := solR_tail (h3.trans_lt (hT0 t ((le_max_right _ _).trans h))) h4
      have h10 : 0 ≤ M * Real.exp (c * max T T0) * Real.exp (-c * t) := by positivity
      exact ⟨h7, by linarith⟩
  refine log_limit hc (fun n t => solR (K n t) (k n t) 0) ?_
    (hbound.mono fun n h t ht => (h t ht).2) hpos hone fun t => ?_
  · filter_upwards [hbound, hpos, hD] with n h1 h2 h3 t ht
    have h4 := (h3 t _ (solR_eq (h1 t ht).1 (k n t))).log (h2 t).ne'
    rwa [mul_div_cancel_right₀ _ (h2 t).ne'] at h4
  · exact slice_lim (R := fun n t => solR (K n t) (k n t) 0) (loc t).2

/-- **Edge limit in Painlevé form.** With `q` the Hastings–McLeod solution, distribution functions
whose logarithmic derivatives solve the edge equations converge to the squared Tracy–Widom law. -/
private theorem edge_painleve {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (ha : Tendsto (fun s => q s * airyG s) atTop (𝓝 1))
    {D : ℕ → ℝ → ℝ} {K : ℕ → ℝ → EE →L[ℝ] EE} {k : ℕ → ℝ → EE}
    (hpos : ∀ᶠ n in atTop, ∀ t, 0 < D n t)
    (hD : ∀ᶠ n in atTop, ∀ t, ∀ r : EE, r = K n t r + k n t → HasDerivAt (D n) (r 0 * D n t) t)
    (hone : ∀ᶠ n in atTop, Tendsto (D n) atTop (𝓝 1))
    (hK : ∀ t, Tendsto (fun p : ℕ × ℝ => K p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (KKo t)))
    (hk : ∀ t, Tendsto (fun p : ℕ × ℝ => k p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (kvec t)))
    {T C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (htl : ∀ᶠ n in atTop, ∀ t ≥ T,
      ‖K n t‖ ≤ C * Real.exp (-c * t) ∧ ‖k n t‖ ≤ C * Real.exp (-c * t))
    (s : ℝ) (hi1 : IntegrableOn q (Set.Ioi s))
    (hi2 : IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s)) :
    Tendsto (fun n => D n s) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2)))) := by
  have hU : ∀ t, t ∈ Uo := Uo_all hq hq_ode ha
  have hqf : ∀ t, qf t = q t := fun t =>
    qf_eq_ray hq hq_ode ha (T := t - 1) (fun t _ => hU t) t (by linarith)
  have hm : ∀ t, ef t 0 ≠ 0 := ef_ne_zero hU hq.continuous hqf
  have h := edge_limit hU hm hpos hD hone hK hk hc hC htl s
  have e : ∫ x in Set.Ioi s, (qf x + pf x) = ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2) := by
    have hi2' : IntegrableOn (fun x => (x - s) * qf x ^ 2) (Set.Ioi s) := by
      simpa only [hqf] using hi2
    have hi1' : IntegrableOn qf (Set.Ioi s) := by
      rw [show qf = q from funext hqf]; exact hi1
    rw [integral_add hi1' (pf_integrable hU s), integral_pf hU s hi2', integral_add hi1 hi2]
    simp only [hqf]
  rwa [e] at h

/-- The functional `f ↦ (H_g f)(0)`. -/
private noncomputable def lamg (g : ℝ → ℝ) (t : ℝ) : EE →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp (Hk g t)

/-- The edge operator built from three consecutive orthogonal functions. -/
private noncomputable def kop (A0 A1 A2 : ℝ → ℝ) (c0 c1 α β t : ℝ) : EE →L[ℝ] EE :=
  (c1 / 2) • (Hk A2 t * Hk A1 t + Hk A1 t * Hk A2 t) +
    (lamg A0 t).smulRight (α • (1 : EE) - (c0 / 2) • Hk A1 t 1) +
    (lamg A1 t).smulRight (β • (1 : EE) - (c1 / 2) • Hk A2 t 1)

/-- The edge vector built from three consecutive orthogonal functions. -/
private noncomputable def kve (A0 A1 A2 : ℝ → ℝ) (c0 c1 α β t : ℝ) : EE :=
  (c1 / 2) • (Hk A2 t (vec A1 t) + Hk A1 t (vec A2 t)) +
    vec A0 t 0 • (α • (1 : EE) - (c0 / 2) • Hk A1 t 1) +
    vec A1 t 0 • (β • (1 : EE) - (c1 / 2) • Hk A2 t 1)

private theorem Hk_sub {g h : ℝ → ℝ} (hg : ExpB g) (hh : ExpB h) {t t0 ε : ℝ} (hε : 0 ≤ ε) (ht :
    t0 ≤ t)
    (hb : ∀ z ≥ t0, |g z - h z| ≤ ε * Real.exp (-(1 / 2) * z)) :
    ‖Hk g t - Hk h t‖ ≤ 2 * (ε * Real.exp (-(1 / 2) * t)) ∧
      ‖vec g t - vec h t‖ ≤ ε * Real.exp (-(1 / 2) * t) := by
  constructor
  · have e : Hk g t - Hk h t = Kop (fun x y => shk g t x y + (-1) * shk h t x y) := by
      rw [Kop_lin (hg.good t) (hh.good t)]; simp only [Hk]; module
    rw [e]
    refine Kop_norm_le ((hg.good t).lin (hh.good t) (-1)) (by positivity) fun x y hy => ?_
    have := ExpB.shk_le (g := fun z => g z - h z) (t := t) hε
      (fun z hz => hb z (le_trans ht hz)) x hy
    refine le_trans (le_of_eq ?_) this
    simp only [shk]; congr 1; ring
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply]
    rw [vec_apply hg, vec_apply hh]
    have hx := le_max_right x 0
    refine (hb _ (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hε)
    exact Real.exp_le_exp.mpr (by linarith)

private theorem ban_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : ℝ → V} {B' :
    V} {t : ℝ}
    (h : HasDerivAt B B' t) : Tendsto B (𝓝 t) (𝓝 (B t)) := h.continuousAt

private theorem joint_add {V : Type*} [NormedAddCommGroup V] {F : ℕ × ℝ → V} {G : ℝ → V} {v :
    V} {t : ℝ}
    (hG : Tendsto G (𝓝 t) (𝓝 v))
    (key : ∀ δ > 0, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, ‖F p - G p.2‖ < δ) :
    Tendsto F (atTop ×ˢ 𝓝 t) (𝓝 v) := by
  have h : Tendsto (fun p : ℕ × ℝ => F p - G p.2) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [key δ hδ] with p hp
    rw [dist_zero_right]; exact hp
  simpa using h.add (hG.comp tendsto_snd)

/-- Weighted uniform convergence of functions gives joint convergence of the operators. -/
private theorem Hk_joint {A : ℕ → ℝ → ℝ} (hA : ∀ n, ExpB (A n))
    (hlim : ∀ t0 : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ≥ t0,
      |A n z - airy z| ≤ ε * Real.exp (-(1 / 2) * z)) (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => Hk (A p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)) ∧
      Tendsto (fun p : ℕ × ℝ => vec (A p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (vec airy t)) := by
  have key : ∀ δ > 0, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      ‖Hk (A p.1) p.2 - Bo p.2‖ < δ ∧ ‖vec (A p.1) p.2 - vec airy p.2‖ < δ := by
    intro δ hδ
    set E := Real.exp (-(1 / 2) * (t - 1)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have h1 := hlim (t - 1) (δ / (3 * E)) (by positivity)
    have h2 : ∀ᶠ s in 𝓝 t, t - 1 ≤ s := (lt_mem_nhds (by linarith)).mono fun s hs => le_of_lt hs
    filter_upwards [h1.prod_inl (𝓝 t), h2.prod_inr atTop] with p hp1 hp2
    obtain ⟨h3, h4⟩ := Hk_sub (hA p.1) expB0 (by positivity) hp2 hp1
    have h5 : δ / (3 * E) * Real.exp (-(1 / 2) * p.2) ≤ δ / (3 * E) * E :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h6 : δ / (3 * E) * E = δ / 3 := by field_simp
    rw [h6] at h5
    exact ⟨lt_of_le_of_lt h3 (by linarith), lt_of_le_of_lt h4 (by linarith)⟩
  exact ⟨joint_add (V := EE →L[ℝ] EE) (ban_cont (V := EE →L[ℝ] EE) (hasDerivAt_Bo t))
      fun δ hδ => (key δ hδ).mono fun _ h => h.1,
    joint_add (V := EE) (ban_cont (V := EE) (hasDerivAt_a t))
      fun δ hδ => (key δ hδ).mono fun _ h => h.2⟩

private theorem ban_sym {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {ι : Type*} {l : Filter ι}
    {H1 H2 : ι → R} {B : R} {c : ι → ℝ} (h1 : Tendsto H1 l (𝓝 B)) (h2 : Tendsto H2 l (𝓝 B))
    (hc : Tendsto c l (𝓝 1)) :
    Tendsto (fun i => (c i / 2) • (H2 i * H1 i + H1 i * H2 i)) l (𝓝 (B * B)) := by
  have := (hc.div_const 2).smul ((h2.mul h1).add (h1.mul h2))
  refine this.trans (le_of_eq ?_)
  congr 1; module

private theorem app_lim {ι : Type*} {l : Filter ι} {H : ι → EE →L[ℝ] EE} {B : EE →L[ℝ] EE}
    (hH : Tendsto H l (𝓝 B)) {f : ι → EE} {f0 : EE} (hf : Tendsto f l (𝓝 f0)) :
    Tendsto (fun i => H i (f i)) l (𝓝 (B f0)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EE) (F := EE)).continuous.tendsto (B, f0)).comp
    (hH.prodMk_nhds hf)

private theorem rank_gen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {l :
    Filter ι}
    {φ : ι → V →L[ℝ] ℝ} {φ0 : V →L[ℝ] ℝ} {v : ι → V} {v0 : V} (h1 : Tendsto φ l (𝓝 φ0))
    (h2 : Tendsto v l (𝓝 v0)) :
    Tendsto (fun i => (φ i).smulRight (v i)) l (𝓝 (φ0.smulRight v0)) := by
  have h3 := ((ContinuousLinearMap.smulRightL ℝ V V).continuous.tendsto φ0).comp h1
  exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V →L[ℝ] V)).continuous.tendsto
    (_, v0)).comp (h3.prodMk_nhds h2)

private theorem rank_lim {ι : Type*} {l : Filter ι} {H H' : ι → EE →L[ℝ] EE} {B : EE →L[ℝ] EE}
    {α c : ι → ℝ} (hH : Tendsto H l (𝓝 B)) (hH' : Tendsto H' l (𝓝 B))
    (hα : Tendsto α l (𝓝 (1 / 2))) (hc : Tendsto c l (𝓝 1)) :
    Tendsto (fun i => ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp
        (H i)).smulRight (α i • (1 : EE) - (c i / 2) • H' i 1)) l
      (𝓝 (((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp B).smulRight
        ((1 / 2 : ℝ) • (1 - B 1)))) := by
  have h1 : Tendsto (fun i => (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp (H i))
      l (𝓝 ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).comp B)) :=
    ((ContinuousLinearMap.compL ℝ EE EE ℝ
      (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ))).continuous.tendsto B).comp hH
  have h2 : Tendsto (fun i => α i • (1 : EE) - (c i / 2) • H' i 1) l
      (𝓝 ((1 / 2 : ℝ) • (1 - B 1))) := by
    have h3 := (hα.smul_const (1 : EE)).sub ((hc.div_const 2).smul
      (app_lim hH' (tendsto_const_nhds (x := (1 : EE)))))
    refine h3.trans (le_of_eq ?_)
    congr 1; module
  exact rank_gen (V := EE) h1 h2

/-- Joint convergence of the edge operators. -/
private theorem kop_tendsto {A0 A1 A2 : ℕ → ℝ → ℝ} {c0 c1 α β : ℕ → ℝ} {t : ℝ}
    (h0 : Tendsto (fun p : ℕ × ℝ => Hk (A0 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)))
    (h1 : Tendsto (fun p : ℕ × ℝ => Hk (A1 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)))
    (h2 : Tendsto (fun p : ℕ × ℝ => Hk (A2 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)))
    (hc0 : Tendsto c0 atTop (𝓝 1)) (hc1 : Tendsto c1 atTop (𝓝 1))
    (hα : Tendsto α atTop (𝓝 (1 / 2))) (hβ : Tendsto β atTop (𝓝 (1 / 2))) :
    Tendsto (fun p : ℕ × ℝ => kop (A0 p.1) (A1 p.1) (A2 p.1) (c0 p.1) (c1 p.1) (α p.1) (β p.1) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (KKo t)) := by
  have hf : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 t) atTop := tendsto_fst
  have e1 := ban_sym (R := EE →L[ℝ] EE) h1 h2 (hc1.comp hf)
  have e2 := rank_lim h0 h1 (hα.comp hf) (hc0.comp hf)
  have e3 := rank_lim h1 h2 (hβ.comp hf) (hc1.comp hf)
  refine ((e1.add e2).add e3).trans (le_of_eq ?_)
  congr 1
  ext1 f
  change Bo t (Bo t f) + Bo t f 0 • ((1 / 2 : ℝ) • (1 - Bo t 1)) +
    Bo t f 0 • ((1 / 2 : ℝ) • (1 - Bo t 1)) = KKo t f
  rw [KKo_apply]; module

private theorem sym_norm {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {H1 H2 : R} {c e : ℝ}
    (h1 : ‖H1‖ ≤ e) (h2 : ‖H2‖ ≤ e) (hc : ‖c / 2‖ ≤ 1) (he : 0 ≤ e) :
    ‖(c / 2) • (H2 * H1 + H1 * H2)‖ ≤ 1 * (e * e + e * e) := by
  rw [norm_smul]
  refine mul_le_mul hc ?_ (norm_nonneg _) zero_le_one
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) he))
    ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) he)))

private theorem aff_lim {ι : Type*} {l : Filter ι} {H' : ι → EE →L[ℝ] EE} {B : EE →L[ℝ] EE}
    {α c : ι → ℝ} (hH' : Tendsto H' l (𝓝 B)) (hα : Tendsto α l (𝓝 (1 / 2)))
    (hc : Tendsto c l (𝓝 1)) :
    Tendsto (fun i => α i • (1 : EE) - (c i / 2) • H' i 1) l
      (𝓝 ((1 / 2 : ℝ) • (1 - B 1))) := by
  have h3 := (hα.smul_const (1 : EE)).sub ((hc.div_const 2).smul
    (app_lim hH' (tendsto_const_nhds (x := (1 : EE)))))
  refine h3.trans (le_of_eq ?_)
  congr 1; module

private theorem ev_lim {ι : Type*} {l : Filter ι} {f : ι → EE} {g : EE} (h : Tendsto f l (𝓝 g)) (x :
    ℝ) :
    Tendsto (fun i => f i x) l (𝓝 (g x)) :=
  ((BoundedContinuousFunction.evalCLM ℝ x : EE →L[ℝ] ℝ).continuous.tendsto g).comp h

/-- Joint convergence of the edge vectors. -/
private theorem kve_tendsto {A0 A1 A2 : ℕ → ℝ → ℝ} {c0 c1 α β : ℕ → ℝ} {t : ℝ}
    (h1 : Tendsto (fun p : ℕ × ℝ => Hk (A1 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)))
    (h2 : Tendsto (fun p : ℕ × ℝ => Hk (A2 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (Bo t)))
    (v0 : Tendsto (fun p : ℕ × ℝ => vec (A0 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (vec airy t)))
    (v1 : Tendsto (fun p : ℕ × ℝ => vec (A1 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (vec airy t)))
    (v2 : Tendsto (fun p : ℕ × ℝ => vec (A2 p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (vec airy t)))
    (hc0 : Tendsto c0 atTop (𝓝 1)) (hc1 : Tendsto c1 atTop (𝓝 1))
    (hα : Tendsto α atTop (𝓝 (1 / 2))) (hβ : Tendsto β atTop (𝓝 (1 / 2))) :
    Tendsto (fun p : ℕ × ℝ => kve (A0 p.1) (A1 p.1) (A2 p.1) (c0 p.1) (c1 p.1) (α p.1) (β p.1) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (kvec t)) := by
  have hf : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 t) atTop := tendsto_fst
  have e1 := ((hc1.comp hf).div_const 2).smul ((app_lim h2 v1).add (app_lim h1 v2))
  have e2 := (ev_lim v0 0).smul (aff_lim h1 (hα.comp hf) (hc0.comp hf))
  have e3 := (ev_lim v1 0).smul (aff_lim h2 (hβ.comp hf) (hc1.comp hf))
  refine ((e1.add e2).add e3).trans (le_of_eq ?_)
  congr 1
  rw [kvec, vec_apply expB0, max_self, add_zero]
  module

private theorem edge_norms {A0 A1 A2 : ℝ → ℝ} {c0 c1 α β t e E : ℝ} (he : 0 ≤ e) (heE : e ≤ E)
    (h0 : ‖Hk A0 t‖ ≤ e) (h1 : ‖Hk A1 t‖ ≤ e) (h2 : ‖Hk A2 t‖ ≤ e)
    (v0 : ‖vec A0 t‖ ≤ e) (v1 : ‖vec A1 t‖ ≤ e) (v2 : ‖vec A2 t‖ ≤ e)
    (hc0 : |c0| ≤ 2) (hc1 : |c1| ≤ 2) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    ‖kop A0 A1 A2 c0 c1 α β t‖ ≤ (4 * E + 2) * e ∧ ‖kve A0 A1 A2 c0 c1 α β t‖ ≤ (4 * E + 2) * e :=
        by
  have ha : ∀ {H : EE →L[ℝ] EE} {f : EE} {b : ℝ}, ‖H‖ ≤ e → ‖f‖ ≤ b → 0 ≤ b → ‖H f‖ ≤ e * b :=
    fun {H f b} h k hb => (H.le_opNorm f).trans (mul_le_mul h k (norm_nonneg _) he)
  have haf : ∀ {H : EE →L[ℝ] EE} {a c : ℝ}, ‖H‖ ≤ e → |a| ≤ 1 → |c| ≤ 2 →
      ‖a • (1 : EE) - (c / 2) • H 1‖ ≤ 1 + e := fun {H a c} h k k' => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two]
    have h3 := ha h norm_one_EE zero_le_one
    have h4 : |a| * ‖(1 : EE)‖ ≤ 1 * 1 := mul_le_mul k norm_one_EE (norm_nonneg _) zero_le_one
    have h5 : |c| / 2 * ‖H 1‖ ≤ 1 * (e * 1) :=
      mul_le_mul (by linarith) h3 (norm_nonneg _) zero_le_one
    linarith
  have hla : ∀ {A : ℝ → ℝ}, ‖Hk A t‖ ≤ e → ‖lamg A t‖ ≤ e := fun {A} h => by
    refine ContinuousLinearMap.opNorm_le_bound _ he fun f => ?_
    change ‖Hk A t f 0‖ ≤ _
    refine (BoundedContinuousFunction.norm_coe_le_norm _ _).trans ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have hee : e * e ≤ E * e := by gcongr
  have h12 : ‖c1 / 2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_div, abs_two]; linarith
  have hrk : ∀ {φ : EE →L[ℝ] ℝ} {f : EE}, ‖φ‖ ≤ e → ‖f‖ ≤ 1 + e → ‖φ.smulRight f‖ ≤ e * (1 + e) :=
    fun {φ f} h k => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul h k (norm_nonneg _) he
  constructor
  · rw [kop]
    refine (norm_add₃_le (E := EE →L[ℝ] EE)).trans ?_
    have k1 := sym_norm (R := EE →L[ℝ] EE) h1 h2 h12 he
    have k2 := hrk (hla h0) (haf h1 hα hc0)
    have k3 := hrk (hla h1) (haf h2 hβ hc1)
    linarith
  · rw [kve]
    refine (norm_add₃_le (E := EE)).trans ?_
    have k1 : ‖(c1 / 2) • (Hk A2 t (vec A1 t) + Hk A1 t (vec A2 t))‖ ≤ 1 * (e * e + e * e) := by
      rw [norm_smul]
      refine mul_le_mul h12 ?_ (norm_nonneg _) zero_le_one
      exact (norm_add_le _ _).trans (add_le_add (ha h2 v1 he) (ha h1 v2 he))
    have hs : ∀ {f g : EE}, ‖f‖ ≤ e → ‖g‖ ≤ 1 + e → ‖f 0 • g‖ ≤ e * (1 + e) := fun {f g} h k => by
      rw [norm_smul]
      exact mul_le_mul ((f.norm_coe_le_norm 0).trans h) k (norm_nonneg _) he
    have k2 := hs v0 (haf h1 hα hc0)
    have k3 := hs v1 (haf h2 hβ hc1)
    linarith

private theorem expB_norms {g : ℝ → ℝ} (hg : ExpB g) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hb : ∀ z ≥ 0, |g z| ≤ C * Real.exp (-(1 / 2) * z)) :
    ‖Hk g t‖ ≤ 2 * C * Real.exp (-(1 / 2) * t) ∧ ‖vec g t‖ ≤ 2 * C * Real.exp (-(1 / 2) * t) := by
  have hE := Real.exp_pos (-(1 / 2) * t)
  constructor
  · have := Kop_norm_le (hg.good t) (C := C * Real.exp (-(1 / 2) * t)) (by positivity)
      fun x y hy => ExpB.shk_le hC (fun z hz => hb z (ht.trans hz)) x hy
    rw [Hk]; linarith
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [vec_apply hg]
    have hx := le_max_right x 0
    refine (hb _ (by linarith)).trans ?_
    have h1 : Real.exp (-(1 / 2) * (t + max x 0)) ≤ Real.exp (-(1 / 2) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith

/-- **Edge limit from Airy asymptotics.** -/
private theorem edge_airy {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (ha : Tendsto (fun s => q s * airyG s) atTop (𝓝 1))
    {D : ℕ → ℝ → ℝ} {A0 A1 A2 : ℕ → ℝ → ℝ} {c0 c1 α β : ℕ → ℝ}
    (hA0 : ∀ n, ExpB (A0 n)) (hA1 : ∀ n, ExpB (A1 n)) (hA2 : ∀ n, ExpB (A2 n))
    (l0 : ∀ t0 : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ≥ t0,
      |A0 n z - airy z| ≤ ε * Real.exp (-(1 / 2) * z))
    (l1 : ∀ t0 : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ≥ t0,
      |A1 n z - airy z| ≤ ε * Real.exp (-(1 / 2) * z))
    (l2 : ∀ t0 : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ≥ t0,
      |A2 n z - airy z| ≤ ε * Real.exp (-(1 / 2) * z))
    (hc0 : Tendsto c0 atTop (𝓝 1)) (hc1 : Tendsto c1 atTop (𝓝 1))
    (hα : Tendsto α atTop (𝓝 (1 / 2))) (hβ : Tendsto β atTop (𝓝 (1 / 2)))
    (hpos : ∀ᶠ n in atTop, ∀ t, 0 < D n t)
    (hD : ∀ᶠ n in atTop, ∀ t, ∀ r : EE,
      r = kop (A0 n) (A1 n) (A2 n) (c0 n) (c1 n) (α n) (β n) t r +
        kve (A0 n) (A1 n) (A2 n) (c0 n) (c1 n) (α n) (β n) t → HasDerivAt (D n) (r 0 * D n t) t)
    (hone : ∀ᶠ n in atTop, Tendsto (D n) atTop (𝓝 1))
    (s : ℝ) (hi1 : IntegrableOn q (Set.Ioi s))
    (hi2 : IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s)) :
    Tendsto (fun n => D n s) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2)))) := by
  obtain ⟨C, hC, hCa⟩ := expB0.2 0
  have hbd : ∀ {A : ℕ → ℝ → ℝ}, (∀ t0 : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ≥ t0,
      |A n z - airy z| ≤ ε * Real.exp (-(1 / 2) * z)) →
      ∀ᶠ n in atTop, ∀ z ≥ 0, |A n z| ≤ (C + 1) * Real.exp (-(1 / 2) * z) := fun {A} h => by
    filter_upwards [h 0 1 one_pos] with n hn z hz
    have h1 := hn z hz
    have h2 := hCa z hz
    have h3 := abs_sub_abs_le_abs_sub (A n z) (airy z)
    linarith
  have hle : ∀ {c : ℕ → ℝ} {l b : ℝ}, Tendsto c atTop (𝓝 l) → |l| < b → ∀ᶠ n in atTop, |c n| ≤ b :=
    fun {c l b} h hb => (h.abs.eventually_lt_const hb).mono fun _ h => h.le
  refine edge_painleve hq hq_ode ha hpos hD hone
    (fun t => kop_tendsto (Hk_joint hA0 l0 t).1 (Hk_joint hA1 l1 t).1 (Hk_joint hA2 l2 t).1
      hc0 hc1 hα hβ)
    (fun t => kve_tendsto (Hk_joint hA1 l1 t).1 (Hk_joint hA2 l2 t).1 (Hk_joint hA0 l0 t).2
      (Hk_joint hA1 l1 t).2 (Hk_joint hA2 l2 t).2 hc0 hc1 hα hβ)
    (T := 0) (C := (4 * (2 * (C + 1)) + 2) * (2 * (C + 1))) (c := 1 / 2) (by norm_num)
    (by positivity) ?_ s hi1 hi2
  filter_upwards [hbd l0, hbd l1, hbd l2, hle hc0 (b := 2) (by norm_num), hle hc1 (b :=
      2) (by norm_num),
    hle hα (b := 1) (by norm_num [abs_of_pos]), hle hβ (b := 1) (by norm_num [abs_of_pos])]
    with n b0 b1 b2 k0 k1 ka kb t ht
  obtain ⟨p0, p0'⟩ := expB_norms (hA0 n) (by positivity) ht b0
  obtain ⟨p1, p1'⟩ := expB_norms (hA1 n) (by positivity) ht b1
  obtain ⟨p2, p2'⟩ := expB_norms (hA2 n) (by positivity) ht b2
  have hE : Real.exp (-(1 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨r1, r2⟩ := edge_norms (E := 2 * (C + 1)) (by positivity)
    (mul_le_of_le_one_right (by positivity) hE) p0 p1 p2 p0' p1' p2' k0 k1 ka kb
  have e : (4 * (2 * (C + 1)) + 2) * (2 * (C + 1) * Real.exp (-(1 / 2) * t)) =
      (4 * (2 * (C + 1)) + 2) * (2 * (C + 1)) * Real.exp (-(1 / 2) * t) := by ring
  rw [e] at r1 r2
  exact ⟨r1, r2⟩

/-- Continuous functions with exponential decay at both ends. -/
private def Dec (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ x, |f x| ≤ C * Real.exp (-c * |x|)

private theorem int_exp_abs {c : ℝ} (hc : 0 < c) : Integrable fun x : ℝ => Real.exp (-c * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only
    rw [abs_of_nonpos hx]; congr 1; ring
  · refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [abs_of_pos hx]

private theorem Dec.int {f : ℝ → ℝ} (hf : Dec f) : Integrable f := by
  obtain ⟨hc, C, c, hC, hc0, h⟩ := hf
  exact Integrable.mono' ((int_exp_abs hc0).const_mul C) hc.aestronglyMeasurable (ae_of_all _ h)

private theorem Dec.lin {f g : ℝ → ℝ} (hf : Dec f) (hg : Dec g) (a b : ℝ) :
    Dec fun x => a * f x + b * g x := by
  obtain ⟨hc, C, c, hC, hc0, h⟩ := hf
  obtain ⟨hc', C', c', hC', hc0', h'⟩ := hg
  refine ⟨by fun_prop, |a| * C + |b| * C', min c c', by positivity, lt_min hc0 hc0', fun x => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  have h1 : Real.exp (-c * |x|) ≤ Real.exp (-(min c c') * |x|) := Real.exp_le_exp.mpr (by
    nlinarith [min_le_left c c', abs_nonneg x])
  have h2 : Real.exp (-c' * |x|) ≤ Real.exp (-(min c c') * |x|) := Real.exp_le_exp.mpr (by
    nlinarith [min_le_right c c', abs_nonneg x])
  refine add_le_add (mul_le_mul_of_nonneg_left ((h x).trans ?_) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((h' x).trans ?_) (abs_nonneg _))
  · exact mul_le_mul_of_nonneg_left h1 hC
  · exact mul_le_mul_of_nonneg_left h2 hC'

private theorem Dec.bdd {f : ℝ → ℝ} (hf : Dec f) : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨-, C, c, hC, hc0, h⟩ := hf
  refine ⟨C, hC, fun x => (h x).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr ?_))⟩
  nlinarith [abs_nonneg x]

private theorem Dec.mul {f g : ℝ → ℝ} (hf : Dec f) (hg : Continuous g) (hb :
    ∃ B, 0 ≤ B ∧ ∀ x, |g x| ≤ B) :
    Dec fun x => f x * g x := by
  obtain ⟨hc, C, c, hC, hc0, h⟩ := hf
  obtain ⟨B, hB, h'⟩ := hb
  refine ⟨hc.mul hg, C * B, c, by positivity, hc0, fun x => ?_⟩
  rw [abs_mul, mul_right_comm]
  exact mul_le_mul (h x) (h' x) (abs_nonneg _) (by positivity)

private theorem Dec.lim {f : ℝ → ℝ} (hf : Dec f) : Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) :=
    by
  obtain ⟨-, C, c, hC, hc0, h⟩ := hf
  have h1 : Tendsto (fun y : ℝ => C * Real.exp (-c * y)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc0))).const_mul C)
  exact ⟨squeeze_zero_norm h (h1.comp tendsto_abs_atTop_atTop),
    squeeze_zero_norm h (h1.comp tendsto_abs_atBot_atTop)⟩

/-- The tail integral. -/
private noncomputable def Jt (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Ioi x, f y

private theorem Jt_shift (f : ℝ → ℝ) (t : ℝ) : ∫ y in Set.Ioi (0 : ℝ), f (t + y) = Jt f t := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (measurableEmbedding_addLeft t) f (Set.Ioi t)
  rw [Jt, ← h]
  congr 2
  ext y; simp

private theorem Jt_eq {f : ℝ → ℝ} (hf : Dec f) (x : ℝ) : Jt f x = Jt f 0 - ∫ y in (0 : ℝ)..x, f y :=
    by
  rw [Jt, Jt, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) hf.int.integrableOn
    hf.int.integrableOn]
  ring

private theorem hasDerivAt_Jt {f : ℝ → ℝ} (hf : Dec f) (x : ℝ) : HasDerivAt (Jt f) (-f x) x := by
  rw [show Jt f = fun x => Jt f 0 - ∫ y in (0 : ℝ)..x, f y from funext (Jt_eq hf)]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.1.intervalIntegrable _ _)
    (hf.1.stronglyMeasurableAtFilter _ _) hf.1.continuousAt).const_sub _

private theorem Jt_cont {f : ℝ → ℝ} (hf : Dec f) : Continuous (Jt f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Jt hf x).continuousAt

private theorem Jt_bdd {f : ℝ → ℝ} (hf : Dec f) : ∃ B, 0 ≤ B ∧ ∀ x, |Jt f x| ≤ B := by
  refine ⟨∫ x, |f x|, by positivity, fun x => ?_⟩
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral hf.int.abs (ae_of_all _ fun x => abs_nonneg _)

private theorem Jt_lim {f : ℝ → ℝ} (hf : Dec f) :
    Tendsto (Jt f) atTop (𝓝 0) ∧ Tendsto (Jt f) atBot (𝓝 (∫ x, f x)) := by
  rw [show Jt f = fun x => Jt f 0 - ∫ y in (0 : ℝ)..x, f y from funext (Jt_eq hf)]
  constructor
  · have h := intervalIntegral_tendsto_integral_Ioi 0 (hf.int.integrableOn) tendsto_id
    simpa [Jt] using h.const_sub (Jt f 0)
  · have h := intervalIntegral_tendsto_integral_Iic 0 (hf.int.integrableOn) tendsto_id
    have h2 := (h.const_add (Jt f 0))
    rw [Jt, add_comm, intervalIntegral.integral_Iic_add_Ioi hf.int.integrableOn
      hf.int.integrableOn] at h2
    refine h2.congr fun x => ?_
    rw [id, intervalIntegral.integral_symm 0 x, Jt]; ring

private theorem ibp1 {f f' g : ℝ → ℝ} (hf : Dec f) (hf' : Dec f') (hd : ∀ x, HasDerivAt f (f' x) x)
    (hg : Dec g) : ∫ x, f' x * Jt g x = ∫ x, f x * g x := by
  have hJ := Jt_cont hg
  have hB := Jt_bdd hg
  have h1 := hf'.mul hJ hB
  have h2 := hf.mul hg.1 hg.bdd
  have h3 : ∀ x, HasDerivAt (fun x => f x * Jt g x) (f' x * Jt g x - f x * g x) x := fun x =>
    ((hd x).mul (hasDerivAt_Jt hg x)).congr_deriv (by ring)
  have h4 := (hf.mul hJ hB).lim
  have h5 := integral_of_hasDerivAt_of_tendsto h3 (h1.int.sub h2.int) h4.2 h4.1
  rw [integral_sub h1.int h2.int] at h5
  linarith

private theorem ibp2 {f g : ℝ → ℝ} (hf : Dec f) (hg : Dec g) :
    (∫ x, f x * Jt g x) + ∫ x, g x * Jt f x = (∫ x, f x) * ∫ x, g x := by
  have h1 := hf.mul (Jt_cont hg) (Jt_bdd hg)
  have h2 := hg.mul (Jt_cont hf) (Jt_bdd hf)
  have h3 : ∀ x, HasDerivAt (fun x => Jt f x * Jt g x) (-(f x * Jt g x + g x * Jt f x)) x :=
    fun x => ((hasDerivAt_Jt hf x).mul (hasDerivAt_Jt hg x)).congr_deriv (by ring)
  have h5 := integral_of_hasDerivAt_of_tendsto h3 (h1.int.add h2.int).neg
    ((Jt_lim hf).2.mul (Jt_lim hg).2) ((Jt_lim hf).1.mul (Jt_lim hg).1)
  rw [integral_neg, integral_add h1.int h2.int] at h5
  linarith

/-- An orthonormal system with a skew two-term recurrence for the derivatives. -/
private structure OSys (ψ : ℕ → ℝ → ℝ) (v : ℕ → ℝ) : Prop where
  v0 : v 0 = 0
  vpos : ∀ k, 0 < v (k + 1)
  der : ∀ k x, HasDerivAt (ψ k) ((v k * ψ (k - 1) x - v (k + 1) * ψ (k + 1) x) / 2) x
  dec : ∀ k, Dec (ψ k)
  ex : ∀ k, ExpB (ψ k)
  orth : ∀ i j, ∫ x, ψ i x * ψ j x = if i = j then 1 else 0
  i0 : 0 < ∫ x, ψ 0 x

/-- The derivative of a member of the system. -/
private noncomputable def dps (ψ : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  v k / 2 * ψ (k - 1) x + -(v (k + 1) / 2) * ψ (k + 1) x

section OSys

variable {ψ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

private theorem OSys.der' (h : OSys ψ v) (k : ℕ) (x : ℝ) : HasDerivAt (ψ k) (dps ψ v k x) x :=
  (h.der k x).congr_deriv (by rw [dps]; ring)

private theorem OSys.ddec (h : OSys ψ v) (k : ℕ) : Dec (dps ψ v k) :=
  (h.dec (k - 1)).lin (h.dec (k + 1)) _ _

private theorem OSys.recI (h : OSys ψ v) (k : ℕ) :
    v k * ∫ x, ψ (k - 1) x = v (k + 1) * ∫ x, ψ (k + 1) x := by
  have h1 := integral_of_hasDerivAt_of_tendsto (h.der' k) (h.ddec k).int (h.dec k).lim.2
    (h.dec k).lim.1
  simp only [dps] at h1
  rw [integral_add ((h.dec _).int.const_mul _) ((h.dec _).int.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  linarith

private theorem OSys.recT (h : OSys ψ v) (i m : ℕ) :
    (v i * (∫ x, ψ (i - 1) x * Jt (ψ m) x) - v (i + 1) * ∫ x, ψ (i + 1) x * Jt (ψ m) x) =
      2 * if i = m then 1 else 0 := by
  have h1 := ibp1 (h.dec i) (h.ddec i) (h.der' i) (h.dec m)
  rw [h.orth] at h1
  have h2 := fun k => (h.dec k).mul (Jt_cont (h.dec m)) (Jt_bdd (h.dec m))
  have h3 : ∀ x, dps ψ v i x * Jt (ψ m) x = v i / 2 * (ψ (i - 1) x * Jt (ψ m) x) +
      -(v (i + 1) / 2) * (ψ (i + 1) x * Jt (ψ m) x) := fun x => by rw [dps]; ring
  simp only [h3] at h1
  rw [integral_add ((h2 _).int.const_mul _) ((h2 _).int.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  linarith

private theorem OSys.seq (h : OSys ψ v) {u w : ℕ → ℝ} {n : ℕ}
    (hu : ∀ i < n, v i * u (i - 1) = v (i + 1) * u (i + 1))
    (hw : ∀ i < n, v i * w (i - 1) = v (i + 1) * w (i + 1)) :
    ∀ i ≤ n, u i * w 0 = w i * u 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => ring
    | 1, _, hi =>
      have h1 := hu 0 hi
      have h2 := hw 0 hi
      rw [h.v0] at h1 h2
      have h3 := h.vpos 0
      have h4 : u (0 + 1) = 0 := by nlinarith
      have h5 : w (0 + 1) = 0 := by nlinarith
      rw [zero_add] at h4 h5
      rw [h4, h5]; ring
    | j + 2, ih, hi =>
      have h1 := hu (j + 1) (by omega)
      have h2 := hw (j + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      have h3 := h.vpos (j + 1)
      have h4 := ih j (by omega) (by omega)
      have h5 : v (j + 1 + 1) * (u (j + 2) * w 0) = v (j + 1 + 1) * (w (j + 2) * u 0) := by
        calc _ = (v (j + 1 + 1) * u (j + 1 + 1)) * w 0 := by ring
          _ = v (j + 1) * (u j * w 0) := by rw [← h1]; ring
          _ = (v (j + 1) * w j) * u 0 := by rw [h4]; ring
          _ = _ := by rw [h2]; ring
      exact mul_left_cancel₀ h3.ne' h5

private theorem OSys.odd (h : OSys ψ v) (k : ℕ) : ∫ x, ψ (2 * k + 1) x = 0 := by
  induction k with
  | zero =>
    have h1 := h.recI 0
    have h3 := h.vpos 0
    rw [h.v0, zero_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left h3.ne'
  | succ k ih =>
    have h1 := h.recI (2 * k + 2)
    have h3 := h.vpos (2 * k + 2)
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left h3.ne'

private theorem OSys.even (h : OSys ψ v) (k : ℕ) : 0 < ∫ x, ψ (2 * k) x := by
  induction k with
  | zero => exact h.i0
  | succ k ih =>
    have h1 := h.recI (2 * k + 1)
    have h3 := h.vpos (2 * k + 1)
    have h4 := h.vpos (2 * k)
    rw [Nat.add_sub_cancel] at h1
    have h5 : 0 < v (2 * k + 1 + 1) * ∫ x, ψ (2 * k + 1 + 1) x := h1 ▸ mul_pos h4 ih
    exact pos_of_mul_pos_right h5 h3.le

private theorem OSys.T1 (h : OSys ψ v) (M : ℕ) {i : ℕ} (hi : i ≤ 2 * M + 2) :
    ∫ x, ψ i x * Jt (ψ (2 * M + 2)) x = (∫ x, ψ i x) * (∫ x, ψ (2 * M + 2) x) / 2 := by
  have h1 := h.seq (n := 2 * M + 2) (u := fun i => ∫ x, ψ i x * Jt (ψ (2 * M + 2)) x)
    (w := fun i => ∫ x, ψ i x) (fun i hi => by
      have := h.recT i (2 * M + 2)
      rw [ite_eq_right (by omega)] at this
      linarith) (fun i _ => h.recI i)
  have h2 := h1 _ le_rfl
  have h3 := h1 _ hi
  have h4 := ibp2 (h.dec (2 * M + 2)) (h.dec (2 * M + 2))
  have h5 := h.even (M + 1)
  have h6 := h.i0
  rw [show 2 * (M + 1) = 2 * M + 2 by ring] at h5
  set I0 := ∫ x, ψ 0 x
  set IN := ∫ x, ψ (2 * M + 2) x
  set u0 := ∫ x, ψ 0 x * Jt (ψ (2 * M + 2)) x
  have h7 : u0 = I0 * IN / 2 := by
    have : IN * u0 = IN * (I0 * IN / 2) := by rw [← h2]; linear_combination I0 / 2 * h4
    exact mul_left_cancel₀ h5.ne' this
  rw [h7] at h3
  refine mul_right_cancel₀ h6.ne' ?_
  rw [h3]; ring

private theorem OSys.T2 (h : OSys ψ v) (M : ℕ) {i : ℕ} (hi : i ≤ 2 * M + 2) :
    v (2 * M + 3) / 2 * (∫ x, ψ i x * Jt (ψ (2 * M + 3)) x) =
      (∫ x, ψ i x) / (∫ x, ψ (2 * M + 2) x) := by
  have h1 := h.seq (n := 2 * M + 3) (u := fun i => ∫ x, ψ i x * Jt (ψ (2 * M + 3)) x)
    (w := fun i => ∫ x, ψ i x) (fun i hi => by
      have := h.recT i (2 * M + 3)
      rw [ite_eq_right (by omega)] at this
      linarith) (fun i _ => h.recI i)
  have h2 := h1 (2 * M + 2) (by omega)
  have h3 := h1 i (by omega)
  have h4 := ibp2 (h.dec (2 * M + 2)) (h.dec (2 * M + 3))
  have h5 := h.even (M + 1)
  have h6 := h.i0
  have h8 := h.recT (2 * M + 2) (2 * M + 2)
  rw [ite_eq_left rfl, show 2 * M + 2 - 1 = 2 * M + 1 by omega, h.T1 M (by omega), h.odd] at h8
  rw [show 2 * M + 3 = 2 * (M + 1) + 1 by ring, h.odd, ← show 2 * M + 3 = 2 * (M + 1) + 1 by ring]
    at h4
  rw [show 2 * (M + 1) = 2 * M + 2 by ring] at h5
  rw [show 2 * M + 2 + 1 = 2 * M + 3 by ring] at h8
  set I0 := ∫ x, ψ 0 x
  set IN := ∫ x, ψ (2 * M + 2) x
  set u0 := ∫ x, ψ 0 x * Jt (ψ (2 * M + 3)) x
  set V := v (2 * M + 3)
  have h9 : V / 2 * (IN * u0) = I0 := by rw [← h2]; linear_combination V / 2 * I0 * h4 + I0 / 2 * h8
  rw [eq_div_iff h5.ne']
  refine mul_right_cancel₀ h6.ne' ?_
  linear_combination V / 2 * IN * h3 + (∫ x, ψ i x) * h9

/-- The dual basis. -/
private noncomputable def Fd (ψ : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (M j : ℕ) (x : ℝ) : ℝ :=
  if j ≤ 2 * M then ψ j x else if j = 2 * M + 1 then
    ψ (2 * M + 1) x + (v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4 -
      v (2 * M + 2) / 2 * Jt (ψ (2 * M + 2)) x)
  else ψ (2 * M + 2) x + (1 / (∫ x, ψ (2 * M + 2) x) - v (2 * M + 3) / 2 * Jt (ψ (2 * M + 3)) x)

private theorem OSys.Fd_cont (h : OSys ψ v) (M j : ℕ) : Continuous (Fd ψ v M j) := by
  have h1 := fun k => (h.dec k).1
  have h2 := fun k => Jt_cont (h.dec k)
  unfold Fd
  split_ifs
  · exact h1 _
  · exact (h1 _).add (continuous_const.sub (continuous_const.mul (h2 _)))
  · exact (h1 _).add (continuous_const.sub (continuous_const.mul (h2 _)))

private theorem bdd_aux {f g : ℝ → ℝ} (hf : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B) (hg :
    ∃ B, 0 ≤ B ∧ ∀ x, |g x| ≤ B)
    (a b : ℝ) : ∃ B, 0 ≤ B ∧ ∀ x, |f x + (a - b * g x)| ≤ B := by
  obtain ⟨B, hB, h⟩ := hf
  obtain ⟨B', hB', h'⟩ := hg
  refine ⟨B + (|a| + |b| * B'), by positivity, fun x => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (h x) ((abs_sub _ _).trans ?_))
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h' x) (abs_nonneg _))

private theorem OSys.Fd_bdd (h : OSys ψ v) (M j : ℕ) : ∃ B, 0 ≤ B ∧ ∀ x, |Fd ψ v M j x| ≤ B := by
  unfold Fd
  split_ifs
  · exact (h.dec _).bdd
  · exact bdd_aux (h.dec _).bdd (Jt_bdd (h.dec _)) _ _
  · exact bdd_aux (h.dec _).bdd (Jt_bdd (h.dec _)) _ _

private theorem OSys.pdec (h : OSys ψ v) (M i j : ℕ) : Dec fun x => ψ i x * Fd ψ v M j x :=
  (h.dec i).mul (h.Fd_cont M j) (h.Fd_bdd M j)

private theorem OSys.dual (h : OSys ψ v) (M : ℕ) {i j : ℕ} (hi : i ≤ 2 * M + 2) (hj :
    j ≤ 2 * M + 2) :
    ∫ x, ψ i x * Fd ψ v M j x = if i = j then 1 else 0 := by
  have hs : ∀ (m k : ℕ) (a b : ℝ), ∫ x, ψ i x * (ψ m x + (a - b * Jt (ψ k) x)) =
      (∫ x, ψ i x * ψ m x) + (a * (∫ x, ψ i x) - b * ∫ x, ψ i x * Jt (ψ k) x) := fun m k a b => by
    have e : ∀ x, ψ i x * (ψ m x + (a - b * Jt (ψ k) x)) =
        ψ i x * ψ m x + (a * ψ i x - b * (ψ i x * Jt (ψ k) x)) := fun x => by ring
    have i1 := ((h.dec i).mul (h.dec m).1 (h.dec m).bdd).int
    have i2 := ((h.dec i).mul (Jt_cont (h.dec k)) (Jt_bdd (h.dec k))).int
    simp only [e]
    have i3 : Integrable fun x => a * ψ i x - b * (ψ i x * Jt (ψ k) x) :=
      ((h.dec i).int.const_mul a).sub (i2.const_mul b)
    rw [integral_add i1 i3, integral_sub ((h.dec i).int.const_mul a) (i2.const_mul b),
      integral_const_mul, integral_const_mul]
  unfold Fd
  by_cases h1 : j ≤ 2 * M
  · simp only [ite_eq_left h1]; exact h.orth i j
  by_cases h2 : j = 2 * M + 1
  · subst h2
    simp only [ite_eq_right h1, ite_true]
    rw [hs, h.orth, h.T1 M hi]; ring
  · obtain rfl : j = 2 * M + 2 := by omega
    simp only [ite_eq_right h1, ite_eq_right h2]
    rw [hs, h.orth, h.T2 M hi]; ring

end OSys

private theorem shift_der {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : ℝ → V} {B' : V}
    {t s : ℝ} (h : HasDerivAt B B' (t + s)) : HasDerivAt (fun s => B (t + s)) B' s :=
  h.comp_const_add t s

private theorem app_der {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : ℝ → V →L[ℝ] V}
    {B' : V →L[ℝ] V} {s : ℝ} (h : HasDerivAt B B' s) (r : V) :
    HasDerivAt (fun s => B s r) (B' r) s := by
  simpa using h.clm_apply (hasDerivAt_const s r)

open scoped Matrix.Norms.Elementwise in
private theorem jacobi_entry {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {A' :
    Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt (fun s => (A s).det) (Matrix.trace ((A t).adjugate * A')) t := by
  have h1 : HasDerivAt A A' t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  have h2 := Matrix.deriv_det_eq_trace_adjugate_mul A t h1.differentiableAt
  have h3 := h2.trans (congrArg (fun B => Matrix.trace ((A t).adjugate * B)) h1.deriv)
  rw [← h3]
  exact (DifferentiableAt.matrix_det fun i j => (h i j).differentiableAt).hasDerivAt

private theorem ExpB.lin {f g : ℝ → ℝ} (hf : ExpB f) (hg : ExpB g) (a b : ℝ) :
    ExpB fun x => a * f x + b * g x := by
  refine ⟨(continuous_const.mul hf.1).add (continuous_const.mul hg.1), fun t => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 t
  obtain ⟨C', hC', h'⟩ := hg.2 t
  refine ⟨|a| * C + |b| * C', by positivity, fun z hz => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h' z hz) (abs_nonneg _))

private theorem Hk_lin {f g : ℝ → ℝ} (hf : ExpB f) (hg : ExpB g) (a b t : ℝ) (r : EE) (x : ℝ) :
    Hk (fun x => a * f x + b * g x) t r x = a * Hk f t r x + b * Hk g t r x := by
  rw [Hk_apply (hf.lin hg a b), Hk_apply hf, Hk_apply hg, ← integral_const_mul,
    ← integral_const_mul]
  refine Eq.trans ?_ (integral_add (((hf.good t).int r x).const_mul a)
    (((hg.good t).int r x).const_mul b))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- The section attached to a member of the system. -/
private noncomputable def Ws (ψ : ℕ → ℝ → ℝ) (r : EE) (t : ℝ) (k : ℕ) : EE :=
    vec (ψ k) t + Hk (ψ k) t r

section OSysD

variable {ψ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

private theorem OSys.der2 (h : OSys ψ v) (k : ℕ) (x : ℝ) : HasDerivAt (dps ψ v k)
    (v k / 2 * dps ψ v (k - 1) x + -(v (k + 1) / 2) * dps ψ v (k + 1) x) x :=
  ((h.der' (k - 1) x).const_mul _).add ((h.der' (k + 1) x).const_mul _)

private theorem OSys.dex (h : OSys ψ v) (k : ℕ) : ExpB (dps ψ v k) :=
  (h.ex _).lin (h.ex _) _ _

private theorem OSys.Ws_shift (h : OSys ψ v) (r : EE) (t : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Ws ψ r t k s = Ws ψ r (t + s) k 0 := by
  simp only [Ws, FunLike.coe_add, Pi.add_apply]
  rw [vec_apply (h.ex k), vec_apply (h.ex k), Hk_apply (h.ex k), Hk_apply (h.ex k), max_self,
    max_eq_left hs, add_zero]

private theorem OSys.Ws_der (h : OSys ψ v) (r : EE) (t : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => Ws ψ r (t + s) k 0)
      ((v k * Ws ψ r (t + s) (k - 1) 0 - v (k + 1) * Ws ψ r (t + s) (k + 1) 0) / 2) s := by
  have h1 : HasDerivAt (fun s => vec (ψ k) (t + s)) (vec (dps ψ v k) (t + s)) s :=
    shift_der (V := EE) (hasDerivAt_vec (h.der' k) (h.der2 k) (h.ex k) (h.dex k)
      ((h.dex _).lin (h.dex _) _ _) (t + s))
  have h2 : HasDerivAt (fun s => Hk (ψ k) (t + s)) (Hk (dps ψ v k) (t + s)) s :=
    shift_der (V := EE →L[ℝ] EE) (hasDerivAt_Hk (h.der' k) (h.der2 k) (h.ex k) (h.dex k)
      ((h.dex _).lin (h.dex _) _ _) (t + s))
  have h3 := h1.add (app_der (V := EE) h2 r)
  have h4 := (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : EE →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    s h3
  refine h4.congr_deriv ?_
  change vec (dps ψ v k) (t + s) 0 + Hk (dps ψ v k) (t + s) r 0 = _
  rw [show dps ψ v k = fun x => v k / 2 * ψ (k - 1) x + -(v (k + 1) / 2) * ψ (k + 1) x
    from rfl, Hk_lin (h.ex _) (h.ex _), vec_apply ((h.ex _).lin (h.ex _) _ _)]
  simp only [Ws, FunLike.coe_add, Pi.add_apply]
  rw [vec_apply (h.ex _), vec_apply (h.ex _)]
  ring

/-- Telescoping of the derivative of a sum of products. -/
private theorem tele {f g : ℕ → ℝ → ℝ} (v0 : v 0 = 0)
    (hf : ∀ k x, HasDerivAt (f k) ((v k * f (k - 1) x - v (k + 1) * f (k + 1) x) / 2) x)
    (hg : ∀ k x, HasDerivAt (g k) ((v k * g (k - 1) x - v (k + 1) * g (k + 1) x) / 2) x)
    (n : ℕ) (x : ℝ) : HasDerivAt (fun x => ∑ k ∈ Finset.range (n + 1), f k x * g k x)
      (-(v (n + 1) / 2) * (f (n + 1) x * g n x + f n x * g (n + 1) x)) x := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    refine ((hf 0 x).mul (hg 0 x)).congr_deriv ?_
    rw [v0]; simp only [zero_add]; ring
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n + 1)]
    refine (ih.add ((hf (n + 1) x).mul (hg (n + 1) x))).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; ring

private theorem OSys.cd (h : OSys ψ v) (r : EE) (t : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range (n + 1), ψ k (t + x) * Ws ψ r t k 0 =
      v (n + 1) / 2 * (Hk (ψ (n + 1)) t (Ws ψ r t n) x + Hk (ψ n) t (Ws ψ r t (n + 1)) x) := by
  have hd := tele h.v0 (f := fun k s => ψ k (t + x + s)) (g := fun k s => Ws ψ r (t + s) k 0)
    (fun k s => (h.der k (t + x + s)).comp_const_add (t + x) s) (fun k s => h.Ws_der r t k s) n
  have hi : ∀ k l, IntegrableOn (fun s => ψ k (t + x + s) * Ws ψ r (t + s) l 0) (Set.Ioi 0) :=
    fun k l => by
      refine (((h.ex k).good t).int (Ws ψ r t l) x).congr_fun (fun s hs => ?_) measurableSet_Ioi
      simp only [shk, max_eq_left hx]
      rw [h.Ws_shift r t l (le_of_lt hs)]
  have hI : ∀ k l, Hk (ψ k) t (Ws ψ r t l) x =
      ∫ s in Set.Ioi 0, ψ k (t + x + s) * Ws ψ r (t + s) l 0 := fun k l => by
    rw [Hk_apply (h.ex k), max_eq_left hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [h.Ws_shift r t l (le_of_lt hs)]
  have hl : Tendsto (fun s => ∑ k ∈ Finset.range (n + 1), ψ k (t + x + s) * Ws ψ r (t + s) k 0)
      atTop (𝓝 0) := by
    have h0 : ∀ k ∈ Finset.range (n + 1),
        Tendsto (fun s => ψ k (t + x + s) * Ws ψ r (t + s) k 0) atTop (𝓝 0) := ?_
    · simpa using tendsto_finsetSum _ h0
    intro k _
    have h1 : Tendsto (fun s => |ψ k (t + x + s)| * ‖Ws ψ r t k‖) atTop (𝓝 0) := by
      have := ((h.dec k).lim.1.comp (tendsto_atTop_add_const_left atTop (t + x) tendsto_id)).abs
      simpa using this.mul_const ‖Ws ψ r t k‖
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_mul, ← h.Ws_shift r t k hs]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ _) (abs_nonneg _)
  have h5 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun s _ => hd s)
    (((hi (n + 1) n).add (hi n (n + 1))).const_mul _) hl
  rw [integral_const_mul, integral_add (hi (n + 1) n) (hi n (n + 1)), ← hI, ← hI] at h5
  simp only [add_zero] at h5
  linarith

private theorem kop_section (A0 A1 A2 : ℝ → ℝ) (c0 c1 α β t : ℝ) (r : EE) (x : ℝ) :
    (kop A0 A1 A2 c0 c1 α β t r + kve A0 A1 A2 c0 c1 α β t) x =
      c1 / 2 * (Hk A2 t (vec A1 t + Hk A1 t r) x + Hk A1 t (vec A2 t + Hk A2 t r) x) +
      (vec A0 t + Hk A0 t r) 0 * (α - c0 / 2 * Hk A1 t 1 x) +
      (vec A1 t + Hk A1 t r) 0 * (β - c1 / 2 * Hk A2 t 1 x) := by
  rw [map_add, map_add]
  change (c1 / 2 * (Hk A2 t (Hk A1 t r) x + Hk A1 t (Hk A2 t r) x) +
      Hk A0 t r 0 * (α * 1 - c0 / 2 * Hk A1 t 1 x) + Hk A1 t r 0 * (β * 1 - c1 / 2 * Hk A2 t 1 x)) +
    (c1 / 2 * (Hk A2 t (vec A1 t) x + Hk A1 t (vec A2 t) x) +
      vec A0 t 0 * (α * 1 - c0 / 2 * Hk A1 t 1 x) + vec A1 t 0 * (β * 1 - c1 / 2 * Hk A2 t 1 x)) =
    c1 / 2 * ((Hk A2 t (vec A1 t) x + Hk A2 t (Hk A1 t r) x) +
      (Hk A1 t (vec A2 t) x + Hk A1 t (Hk A2 t r) x)) +
      (vec A0 t 0 + Hk A0 t r 0) * (α - c0 / 2 * Hk A1 t 1 x) +
      (vec A1 t 0 + Hk A1 t r 0) * (β - c1 / 2 * Hk A2 t 1 x)
  ring

private theorem Hk_one {g : ℝ → ℝ} (hg : ExpB g) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Hk g t 1 x = Jt g (t + x) := by
  rw [Hk_apply hg, max_eq_left hx, ← Jt_shift]
  simp

/-- Solutions of the edge equation are combinations of the dual basis. -/
private theorem OSys.sect (h : OSys ψ v) (M : ℕ) {r : EE} {t : ℝ}
    (hr : r = kop (ψ (2 * M + 1)) (ψ (2 * M + 2)) (ψ (2 * M + 3)) (v (2 * M + 2)) (v (2 * M + 3))
        (v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4) (1 / ∫ x, ψ (2 * M + 2) x) t r +
      kve (ψ (2 * M + 1)) (ψ (2 * M + 2)) (ψ (2 * M + 3)) (v (2 * M + 2)) (v (2 * M + 3))
        (v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4) (1 / ∫ x, ψ (2 * M + 2) x) t)
    {x : ℝ} (hx : 0 ≤ x) :
    r x = ∑ k ∈ Finset.range (2 * M + 3), Fd ψ v M k (t + x) * Ws ψ r t k 0 := by
  have h1 := congrArg (fun f : EE => f x) hr
  rw [kop_section] at h1
  have h2 := h.cd r t (2 * M + 2) hx
  have h3 : ∑ k ∈ Finset.range (2 * M + 1), Fd ψ v M k (t + x) * Ws ψ r t k 0 =
      ∑ k ∈ Finset.range (2 * M + 1), ψ k (t + x) * Ws ψ r t k 0 :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_range] at hk
      rw [Fd, ite_eq_left (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h3]
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2
  rw [h1]
  simp only [Fd, ite_eq_right (show ¬ 2 * M + 1 ≤ 2 * M by omega),
      ite_eq_right (show ¬ 2 * M + 2 ≤ 2 * M by omega),
    ite_true, ite_eq_right (show ¬ 2 * M + 2 = 2 * M + 1 by omega)]
  rw [Hk_one (h.ex _) t hx, Hk_one (h.ex _) t hx]
  simp only [Ws] at h2 ⊢
  linear_combination (-1 : ℝ) * h2

/-- The matrix of tail integrals. -/
private noncomputable def Rm (ψ : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    Matrix (Fin (2 * M + 3)) (Fin (2 * M + 3)) ℝ :=
  Matrix.of fun i j => Jt (fun x => ψ i x * Fd ψ v M j x) t

/-- The finite determinant. -/
private noncomputable def Dd (ψ : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ := (1 - Rm ψ v M t).det

private theorem OSys.Dd_lim (h : OSys ψ v) (M : ℕ) : Tendsto (Dd ψ v M) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => 1 - Rm ψ v M t) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (Jt_lim (h.pdec M i j)).1
  have h2 := ((continuous_id : Continuous fun A : Matrix (Fin (2 * M + 3)) (Fin (2 * M + 3)) ℝ =>
    A).matrix_det.tendsto _).comp h1
  have h3 : Tendsto (fun t => (1 - Rm ψ v M t).det) atTop (𝓝 1) := by
    simpa [Function.comp_def] using h2
  exact h3

/-- **Logarithmic derivative of the finite determinant.** -/
private theorem OSys.Dd_der (h : OSys ψ v) (M : ℕ) {r : EE} {t : ℝ}
    (hr : r = kop (ψ (2 * M + 1)) (ψ (2 * M + 2)) (ψ (2 * M + 3)) (v (2 * M + 2)) (v (2 * M + 3))
        (v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4) (1 / ∫ x, ψ (2 * M + 2) x) t r +
      kve (ψ (2 * M + 1)) (ψ (2 * M + 2)) (ψ (2 * M + 3)) (v (2 * M + 2)) (v (2 * M + 3))
        (v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4) (1 / ∫ x, ψ (2 * M + 2) x) t) :
    HasDerivAt (Dd ψ v M) (r 0 * Dd ψ v M t) t := by
  set b : Fin (2 * M + 3) → ℝ := fun k => Ws ψ r t k 0 with hb
  set A : ℝ → Matrix (Fin (2 * M + 3)) (Fin (2 * M + 3)) ℝ := fun t => 1 - Rm ψ v M t with hA
  have hrs : ∀ x, 0 ≤ x → r x = ∑ k : Fin (2 * M + 3), Fd ψ v M k (t + x) * b k := fun x hx => by
    rw [h.sect M hr hx, Finset.sum_range]
  have h1 : (A t).mulVec b = fun i : Fin (2 * M + 3) => ψ i t := by
    funext i
    have h2 : b i = ψ i t + ∑ j, Rm ψ v M t i j * b j := by
      have h3 : b i = ψ i t + ∫ y in Set.Ioi 0, ψ i (t + y) * r y := by
        simp only [hb, Ws, FunLike.coe_add, Pi.add_apply]
        rw [vec_apply (h.ex _), Hk_apply (h.ex _), max_self, add_zero]
      have h4 : ∀ j : Fin (2 * M + 3), IntegrableOn
          (fun y => ψ i (t + y) * Fd ψ v M j (t + y) * b j) (Set.Ioi 0) := fun j =>
        (((h.pdec M i j).int.comp_add_left t).mul_const _).integrableOn
      rw [h3]
      congr 1
      rw [setIntegral_congr_fun (g := fun y => ∑ j : Fin (2 * M + 3),
        ψ i (t + y) * Fd ψ v M j (t + y) * b j) measurableSet_Ioi fun y hy => by
          simp only
          rw [hrs y (le_of_lt hy), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring]
      rw [integral_finsetSum _ fun j _ => h4 j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, Rm, Matrix.of_apply, ← Jt_shift]
    simp only [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct]
    linarith
  have h5 : ∀ i j, HasDerivAt (fun s => A s i j) (ψ i t * Fd ψ v M j t) t := fun i j => by
    have := (hasDerivAt_Jt (h.pdec M i j) t).const_sub ((1 : Matrix _ _ ℝ) i j)
    simpa [hA, Rm] using this
  have h6 : HasDerivAt (fun s => (A s).det) (Matrix.trace ((A t).adjugate *
      Matrix.of fun i j : Fin (2 * M + 3) => ψ i t * Fd ψ v M j t)) t := jacobi_entry h5
  refine h6.congr_deriv ?_
  have h7 : ∀ i, ∑ j, (A t).adjugate i j * ψ j t = (A t).det * b i := fun i => by
    have h8 : (A t).adjugate.mulVec ((A t).mulVec b) = (A t).det • b := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1] at h8
    exact congrFun h8 i
  have h9 := hrs 0 le_rfl
  rw [add_zero] at h9
  rw [h9, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have h10 : ∑ j, (A t).adjugate i j * (ψ j t * Fd ψ v M i t) =
      (∑ j, (A t).adjugate i j * ψ j t) * Fd ψ v M i t := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h10, h7]
  change (A t).det * b i * _ = _ * (A t).det
  ring

end OSysD

/-- Signed Laguerre polynomials, defined by their three-term recurrence. -/
private noncomputable def lgP (a : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C ((a : ℝ) + 1)
  | k + 2 => Polynomial.C (1 / ((k : ℝ) + 2)) *
      ((Polynomial.X - Polynomial.C (2 * (k : ℝ) + a + 3)) * lgP a (k + 1) -
        Polynomial.C ((k : ℝ) + 1 + a) * lgP a k)

/-- Values of the signed Laguerre polynomials. -/
private noncomputable def lg (a k : ℕ) (x : ℝ) : ℝ := (lgP a k).eval x

private theorem lg_zero (a : ℕ) (x : ℝ) : lg a 0 x = 1 := by
  simp [lg, lgP]

private theorem lg_one (a : ℕ) (x : ℝ) : lg a 1 x = x - (a + 1) := by
  simp [lg, lgP]

private theorem lg_rec (a k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * lg a (k + 2) x =
      (x - (2 * k + a + 3)) * lg a (k + 1) x - (k + 1 + a) * lg a k x := by
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [lg, lgP, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
  field_simp

private theorem lgP_deg (a k : ℕ) : (lgP a k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lgP]
  | one => rw [lgP, Polynomial.natDegree_X_sub_C]
  | more k h1 h2 =>
    rw [lgP]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_sub_C]; omega
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)

private theorem lg_der (a k : ℕ) (x : ℝ) :
    x * (Polynomial.derivative (lgP a (k + 1))).eval x =
      ((k : ℝ) + 1) * lg a (k + 1) x + (k + 1 + a) * lg a k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lg, lgP]; ring
  | one =>
    simp only [lg, lgP, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_zero, Polynomial.eval_one,
      Polynomial.derivative_one, Nat.cast_zero, Nat.cast_one]
    ring
  | more n h1 h2 =>
    have r1 := lg_rec a n x
    have r2 := lg_rec a (n + 1) x
    have h3 : ((n : ℝ) + 3) * (Polynomial.derivative (lgP a (n + 3))).eval x =
        lg a (n + 2) x + (x - (2 * (n + 1) + a + 3)) *
          (Polynomial.derivative (lgP a (n + 2))).eval x -
          (n + 2 + a) * (Polynomial.derivative (lgP a (n + 1))).eval x := by
      have : (n : ℝ) + 3 ≠ 0 := by positivity
      have h4 : ((n : ℝ) + 1 + 2) ≠ 0 := by positivity
      rw [show n + 3 = n + 1 + 2 by ring, lgP]
      simp only [lg, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_zero, Polynomial.eval_one]
      push_cast
      field_simp
      ring
    have h5 : (n : ℝ) + 3 ≠ 0 := by positivity
    push_cast at h1 h2 r1 r2 ⊢
    refine mul_left_cancel₀ h5 ?_
    rw [show n + 2 + 1 = n + 3 by ring]
    linear_combination x * h3 + (x - (2 * (n + 1) + a + 3)) * h2 - (n + 2 + a) * h1 -
      ((n : ℝ) + 3) * r2 - ((n : ℝ) + 2 + a) * r1

/-- Normalisation constants. -/
private noncomputable def lc (a k : ℕ) : ℝ := Real.sqrt ((k.factorial : ℝ) / (k + a).factorial)

private theorem lc_pos (a k : ℕ) : 0 < lc a k := by unfold lc; positivity

private theorem lc_sq (a k : ℕ) : lc a k ^ 2 = (k.factorial : ℝ) / (k + a).factorial :=
  Real.sq_sqrt (by positivity)

private theorem lc_succ (a k : ℕ) : Real.sqrt (((k : ℝ) + 1) * (k + 1 + a)) * lc a k =
      (k + 1 + a) * lc a (k + 1) ∧
    Real.sqrt (((k : ℝ) + 1) * (k + 1 + a)) * lc a (k + 1) = (k + 1) * lc a k := by
  have h1 : lc a (k + 1) = lc a k * Real.sqrt (((k : ℝ) + 1) / (k + 1 + a)) := by
    rw [lc, lc, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show k + 1 + a = k + a + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have h2 : Real.sqrt (((k : ℝ) + 1) * (k + 1 + a)) =
      Real.sqrt (((k : ℝ) + 1) / (k + 1 + a)) * (k + 1 + a) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), eq_comm]
    have := Real.mul_self_sqrt (show 0 ≤ ((k : ℝ) + 1) / (k + 1 + a) by positivity)
    calc _ = (Real.sqrt (((k : ℝ) + 1) / (k + 1 + a)) * Real.sqrt (((k : ℝ) + 1) / (k + 1 + a))) *
          (k + 1 + a) ^ 2 := by ring
      _ = _ := by rw [this]; field_simp
  have h3 := Real.mul_self_sqrt (show 0 ≤ ((k : ℝ) + 1) / (k + 1 + a) by positivity)
  constructor
  · rw [h1, h2]; ring
  · rw [h1, h2]
    calc _ = (Real.sqrt (((k : ℝ) + 1) / (k + 1 + a)) * Real.sqrt (((k : ℝ) + 1) / (k + 1 + a))) *
          (k + 1 + a) * lc a k := by ring
      _ = _ := by rw [h3]; field_simp

/-- The weight in the logarithmic variable. -/
private noncomputable def lW (a : ℕ) (θ : ℝ) : ℝ :=
    Real.exp (((a : ℝ) + 1) / 2 * θ - Real.exp θ / 2)

/-- Rescaled Laguerre functions in the logarithmic variable. -/
private noncomputable def lps (a : ℕ) (θ ε : ℝ) (k : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt ε * lc a k * (lW a (θ + ε * ξ) * lg a k (Real.exp (θ + ε * ξ)))

/-- The recurrence coefficients. -/
private noncomputable def lv (a : ℕ) (ε : ℝ) (k : ℕ) : ℝ := ε * Real.sqrt ((k : ℝ) * (k + a))

private theorem lps_three (a : ℕ) (θ ε : ℝ) (k : ℕ) (ξ : ℝ) :
    lv a ε (k + 1) * lps a θ ε (k + 1) ξ + lv a ε k * lps a θ ε (k - 1) ξ =
      ε * (Real.exp (θ + ε * ξ) - (2 * k + a + 1)) * lps a θ ε k ξ := by
  set x := Real.exp (θ + ε * ξ) with hx
  set W := lW a (θ + ε * ξ)
  cases k with
  | zero =>
    have h1 := (lc_succ a 0).2
    simp only [Nat.cast_zero, zero_add] at h1
    simp only [lv, lps, lg_zero, zero_add, lg_one, Nat.cast_zero, Nat.cast_one, zero_mul,
      Real.sqrt_zero, mul_zero, add_zero, ← hx]
    linear_combination ε * Real.sqrt ε * W * (x - (a + 1)) * h1
  | succ k =>
    have h1 := (lc_succ a (k + 1)).2
    have h2 := (lc_succ a k).1
    have h3 := lg_rec a k x
    simp only [lv, lps, Nat.add_sub_cancel, ← hx]
    push_cast at h1 h2 h3 ⊢
    linear_combination ε * Real.sqrt ε * W * lg a (k + 1 + 1) x * h1 +
      ε * Real.sqrt ε * W * lg a k x * h2 + ε * Real.sqrt ε * W * lc a (k + 1) * h3

private theorem hasDerivAt_lps (a : ℕ) (θ ε : ℝ) (k : ℕ) (ξ : ℝ) : HasDerivAt (lps a θ ε k)
    ((lv a ε k * lps a θ ε (k - 1) ξ - lv a ε (k + 1) * lps a θ ε (k + 1) ξ) / 2) ξ := by
  have h3 := lps_three a θ ε k ξ
  set x := Real.exp (θ + ε * ξ) with hx
  have d0 : HasDerivAt (fun ξ => θ + ε * ξ) ε ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ε).const_add θ
  have d1 : HasDerivAt (fun ξ => Real.exp (θ + ε * ξ)) (x * ε) ξ := d0.exp
  have d2 : HasDerivAt (fun ξ => lW a (θ + ε * ξ))
      (lW a (θ + ε * ξ) * (((a : ℝ) + 1) / 2 * ε - x * ε / 2)) ξ :=
    ((d0.const_mul _).sub (d1.div_const 2)).exp
  have d3 : HasDerivAt (fun ξ => lg a k (Real.exp (θ + ε * ξ)))
      ((Polynomial.derivative (lgP a k)).eval x * (x * ε)) ξ := by
    have e : HasDerivAt (lg a k) ((Polynomial.derivative (lgP a k)).eval x) x :=
      (lgP a k).hasDerivAt x
    exact e.comp ξ d1
  refine ((d2.mul d3).const_mul (Real.sqrt ε * lc a k)).congr_deriv ?_
  have h4 : lv a ε k * lps a θ ε (k - 1) ξ = Real.sqrt ε * lc a k * lW a (θ + ε * ξ) * ε *
      (x * (Polynomial.derivative (lgP a k)).eval x - k * lg a k x) := by
    cases k with
    | zero => simp [lv, lgP]
    | succ k =>
      have h5 := (lc_succ a k).1
      have h6 := lg_der a k x
      simp only [lv, lps, Nat.add_sub_cancel, ← hx]
      push_cast at h5 h6 ⊢
      rw [h6]
      linear_combination ε * Real.sqrt ε * lW a (θ + ε * ξ) * lg a k x * h5
  have h7 : lps a θ ε k ξ = Real.sqrt ε * lc a k * (lW a (θ + ε * ξ) * lg a k x) := rfl
  rw [h7] at h3
  linear_combination (-1 : ℝ) * h4 + (1 / 2 : ℝ) * h3

private theorem poly_le (P : Polynomial ℝ) : ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
    |P.eval x| ≤ C * Real.exp (x / 4) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, h⟩ := hp
    obtain ⟨C', hC', h'⟩ := hq
    refine ⟨C + C', by positivity, fun x hx => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx) (h' x hx))
  | monomial n c =>
    refine ⟨|c| * (4 ^ n * n.factorial), by positivity, fun x hx => ?_⟩
    rw [Polynomial.eval_monomial, abs_mul, mul_assoc, abs_of_nonneg (pow_nonneg hx n)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := Real.pow_div_factorial_le_exp (x / 4) (by positivity) n
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
    linarith

private theorem lW_le (a : ℕ) {L : ℝ} (hL : 0 ≤ ((a : ℝ) + 1) / 2 + L) : ∃ C, 0 ≤ C ∧ ∀ θ : ℝ,
    Real.exp (((a : ℝ) + 1) / 2 * θ - Real.exp θ / 4) ≤ C * Real.exp (-L * θ) := by
  set c := ((a : ℝ) + 1) / 2 + L with hc
  refine ⟨Real.exp (2 * c ^ 2), by positivity, fun θ => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : c * θ - Real.exp θ / 4 ≤ 2 * c ^ 2 := by
    rcases le_total 0 θ with h | h
    · have := Real.quadratic_le_exp_of_nonneg h
      nlinarith [sq_nonneg (θ - 4 * c)]
    · have := Real.exp_pos θ
      nlinarith [mul_nonneg hL (neg_nonneg.mpr h), sq_nonneg c]
  have h2 : ((a : ℝ) + 1) / 2 * θ = c * θ - L * θ := by rw [hc]; ring
  rw [h2]; linarith

private theorem lps_cont (a : ℕ) (θ ε : ℝ) (k : ℕ) : Continuous (lps a θ ε k) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_lps a θ ε k ξ).continuousAt

private theorem lps_le (a : ℕ) (θ ε : ℝ) (k : ℕ) {L : ℝ} (hL : 0 ≤ ((a : ℝ) + 1) / 2 + L) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |lps a θ ε k ξ| ≤ C * Real.exp (-L * (θ + ε * ξ)) := by
  obtain ⟨C, hC, h⟩ := poly_le (lgP a k)
  obtain ⟨C', hC', h'⟩ := lW_le a hL
  have hk := lc_pos a k
  refine ⟨Real.sqrt ε * lc a k * (C * C'), by positivity, fun ξ => ?_⟩
  have hx := Real.exp_pos (θ + ε * ξ)
  have hW : 0 < lW a (θ + ε * ξ) := Real.exp_pos _
  rw [lps, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε), abs_of_pos hk,
    abs_of_pos hW, mul_assoc (Real.sqrt ε * lc a k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc lW a (θ + ε * ξ) * |lg a k (Real.exp (θ + ε * ξ))|
      ≤ lW a (θ + ε * ξ) * (C * Real.exp (Real.exp (θ + ε * ξ) / 4)) :=
        mul_le_mul_of_nonneg_left (h _ hx.le) hW.le
    _ = C * Real.exp (((a : ℝ) + 1) / 2 * (θ + ε * ξ) - Real.exp (θ + ε * ξ) / 4) := by
        rw [lW, mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ C * (C' * Real.exp (-L * (θ + ε * ξ))) := mul_le_mul_of_nonneg_left (h' _) hC
    _ = _ := by ring

private theorem lps_ex (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ExpB (lps a θ ε k) := by
  obtain ⟨C, hC, h⟩ := lps_le a θ ε k (L := 1 / (2 * ε)) (by positivity)
  refine ⟨lps_cont a θ ε k, fun t => ⟨C * Real.exp (-(1 / (2 * ε)) * θ), by positivity,
    fun z _ => (h z).trans (le_of_eq ?_)⟩⟩
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem lps_dec (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) : Dec (lps a θ ε k) := by
  obtain ⟨C, hC, h⟩ := lps_le a θ ε k (L := 1 / 2) (by positivity)
  obtain ⟨C', hC', h'⟩ := lps_le a θ ε k (L := -(1 / 2)) (by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith)
  refine ⟨lps_cont a θ ε k, (C + C') * Real.exp (|θ| / 2), ε / 2, by positivity, by positivity,
    fun x => ?_⟩
  have h0 : ε * |x| ≤ |θ + ε * x| + |θ| := by
    have := abs_sub_abs_le_abs_sub (ε * x) (-θ)
    rw [abs_neg, abs_mul, abs_of_pos hε, sub_neg_eq_add, add_comm (ε * x)] at this
    linarith
  have h2 : |lps a θ ε k x| ≤ (C + C') * Real.exp (-(1 / 2) * |θ + ε * x|) := by
    rcases le_total 0 (θ + ε * x) with hs | hs
    · rw [abs_of_nonneg hs]
      refine (h x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · rw [abs_of_nonpos hs]
      refine (h' x).trans ?_
      rw [show -(-(1 / 2)) * (θ + ε * x) = -(1 / 2) * -(θ + ε * x) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine h2.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private theorem affine_int (h : ℝ → ℝ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ, h (θ + ε * ξ) = ε⁻¹ * ∫ x, h x := by
  have h1 := Measure.integral_comp_mul_left (fun y => h (θ + y)) ε
  rw [h1, integral_add_left_eq_self (fun y => h y) θ, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]

private theorem lps_zero_sq (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, lps a θ ε 0 x * lps a θ ε 0 x = 1 := by
  have h1 : ∀ x, lps a θ ε 0 x * lps a θ ε 0 x = (fun y => ε * lc a 0 ^ 2 *
      (Real.exp y • ((Real.exp y) ^ a * Real.exp (-Real.exp y)))) (θ + ε * x) := fun x => by
    have e1 : Real.exp (θ + ε * x) ^ a = Real.exp (a * (θ + ε * x)) := (Real.exp_nat_mul _ _).symm
    simp only [lps, lg_zero, mul_one, smul_eq_mul]
    rw [e1, ← Real.exp_add, ← Real.exp_add, lW]
    have e2 : Real.exp (((a : ℝ) + 1) / 2 * (θ + ε * x) - Real.exp (θ + ε * x) / 2) *
        Real.exp (((a : ℝ) + 1) / 2 * (θ + ε * x) - Real.exp (θ + ε * x) / 2) =
        Real.exp ((θ + ε * x) + (a * (θ + ε * x) + -Real.exp (θ + ε * x))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e2]
    have e3 := Real.mul_self_sqrt hε.le
    linear_combination lc a 0 ^ 2 * (Real.exp (((a : ℝ) + 1) / 2 * (θ + ε * x) -
      Real.exp (θ + ε * x) / 2) * Real.exp (((a : ℝ) + 1) / 2 * (θ + ε * x) -
      Real.exp (θ + ε * x) / 2)) * e3
  rw [integral_congr_ae (ae_of_all _ h1), affine_int (fun y => ε * lc a 0 ^ 2 *
      (Real.exp y • ((Real.exp y) ^ a * Real.exp (-Real.exp y)))) θ hε, integral_const_mul,
          integral_comp_exp fun y => y ^ a * Real.exp (-y),
    lc_sq]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ a * Real.exp (-y) = a.factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]; ring
  rw [h2, zero_add, Nat.factorial_zero]
  have := Nat.factorial_pos a
  have h3 : (a.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  simp

private theorem lps_ladder (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k j : ℕ) :
    lv a ε (k + 1) * ∫ x, lps a θ ε (k + 1) x * lps a θ ε j x =
      lv a ε j * (∫ x, lps a θ ε k x * lps a θ ε (j - 1) x) +
        ε * ((j : ℝ) - k) * ∫ x, lps a θ ε k x * lps a θ ε j x := by
  have hd := fun k => lps_dec a θ hε k
  have hm := fun k l => (hd k).mul (hd l).1 (hd l).bdd
  have h1 : ∀ x, HasDerivAt (fun x => lps a θ ε k x * lps a θ ε j x)
      (lv a ε j * (lps a θ ε k x * lps a θ ε (j - 1) x) +
        ε * ((j : ℝ) - k) * (lps a θ ε k x * lps a θ ε j x) -
        lv a ε (k + 1) * (lps a θ ε (k + 1) x * lps a θ ε j x)) x := fun x => by
    refine ((hasDerivAt_lps a θ ε k x).mul (hasDerivAt_lps a θ ε j x)).congr_deriv ?_
    have e1 := lps_three a θ ε k x
    have e2 := lps_three a θ ε j x
    linear_combination (1 / 2 : ℝ) * lps a θ ε j x * e1 - (1 / 2 : ℝ) * lps a θ ε k x * e2
  have i1 := (hm k (j - 1)).int.const_mul (lv a ε j)
  have i2 := (hm k j).int.const_mul (ε * ((j : ℝ) - k))
  have i3 := (hm (k + 1) j).int.const_mul (lv a ε (k + 1))
  have i4 : Integrable fun x => lv a ε j * (lps a θ ε k x * lps a θ ε (j - 1) x) +
        ε * ((j : ℝ) - k) * (lps a θ ε k x * lps a θ ε j x) := i1.add i2
  have h2 := integral_of_hasDerivAt_of_tendsto h1 (i4.sub i3) (hm k j).lim.2 (hm k j).lim.1
  rw [integral_sub i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at h2
  linarith

private theorem lv_pos (a : ℕ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 < lv a ε (k + 1) := by
  unfold lv; push_cast; positivity

private theorem lv_zero (a : ℕ) (ε : ℝ) : lv a ε 0 = 0 := by simp [lv]

private theorem lps_orth (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (i j : ℕ) :
    ∫ x, lps a θ ε i x * lps a θ ε j x = if i = j then 1 else 0 := by
  have h0 : ∀ i, ∫ x, lps a θ ε i x * lps a θ ε 0 x = if i = 0 then 1 else 0 := fun i => by
    induction i with
    | zero => simpa using lps_zero_sq a θ hε
    | succ k ih =>
      have h1 := lps_ladder a θ hε k 0
      rw [lv_zero, zero_mul, zero_add, ih] at h1
      have h2 := lv_pos a hε k
      rw [ite_eq_right (by omega)]
      refine (mul_eq_zero.mp (h1.trans ?_)).resolve_left h2.ne'
      split_ifs with h
      · subst h; simp
      · simp
  induction i generalizing j with
  | zero =>
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)) ((h0 j).trans ?_)
    simp only [eq_comm]
  | succ k ih =>
    cases j with
    | zero => exact h0 (k + 1)
    | succ j =>
      have h1 := lps_ladder a θ hε k (j + 1)
      rw [ih, ih, Nat.add_sub_cancel] at h1
      have h2 := lv_pos a hε k
      refine mul_left_cancel₀ h2.ne' (h1.trans ?_)
      by_cases h3 : k = j
      · subst h3; simp
      · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ k + 1 = j + 1)]
        split_ifs with h4
        · subst h4; simp
        · simp

/-- **The rescaled Laguerre functions form an orthonormal system.** -/
private theorem lps_sys (a : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : OSys (lps a θ ε) (lv a ε) where
  v0 := lv_zero a ε
  vpos := lv_pos a hε
  der := hasDerivAt_lps a θ ε
  dec := lps_dec a θ hε
  ex := lps_ex a θ hε
  orth := lps_orth a θ hε
  i0 := by
    have h1 : ∀ x, 0 < lps a θ ε 0 x := fun x => by
      rw [lps, lg_zero, lW]
      have := lc_pos a 0
      positivity
    refine (integral_pos_iff_support_of_nonneg (fun x => (h1 x).le) (lps_dec a θ hε 0).int).mpr ?_
    rw [show Function.support (lps a θ ε 0) = Set.univ from
      Set.eq_univ_of_forall fun x => (h1 x).ne']
    simp

/-- The generating function of the signed Laguerre polynomials. -/
private noncomputable def gz (a : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  ((1 + z) ^ (a + 1))⁻¹ * Complex.exp (x * z / (1 + z))

private theorem one_add_ne {z : ℂ} (h : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h0
  have h1 : z = -1 := by linear_combination h0
  rw [h1, norm_neg, norm_one] at h
  exact lt_irrefl _ h

private theorem hasDerivAt_gz (a : ℕ) (x : ℝ) {z : ℂ} (h : 1 + z ≠ 0) :
    HasDerivAt (gz a x) (gz a x z * (x / (1 + z) ^ 2 - (a + 1) / (1 + z))) z := by
  have d0 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := (hasDerivAt_id z).const_add 1
  have d1 := (d0.pow (a + 1)).inv (pow_ne_zero _ h)
  have d2 := (((hasDerivAt_id z).const_mul (x : ℂ)).div d0 h).cexp
  refine (d1.mul d2).congr_deriv ?_
  simp only [gz, id, Nat.add_sub_cancel, Pi.pow_apply, Pi.inv_apply, Pi.div_apply]
  push_cast
  field_simp
  ring

/-- Contour moments. -/
private noncomputable def cJ (a : ℕ) (x ρ : ℝ) (k : ℕ) : ℂ :=
  ∫ φ in (0 : ℝ)..2 * Real.pi, ((circleMap 0 ρ φ) ^ k)⁻¹ * gz a x (circleMap 0 ρ φ)

private theorem cm_norm {ρ : ℝ} (h0 : 0 < ρ) (φ : ℝ) : ‖circleMap 0 ρ φ‖ = ρ := by
  rw [norm_circleMap_zero, abs_of_pos h0]

private theorem cJ_cont (a : ℕ) (x : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    Continuous fun φ => ((circleMap 0 ρ φ) ^ k)⁻¹ * gz a x (circleMap 0 ρ φ) := by
  have hc : Continuous fun φ => circleMap 0 ρ φ := continuous_circleMap 0 ρ
  have hn : ∀ φ, 1 + circleMap 0 ρ φ ≠ 0 := fun φ => one_add_ne (by rw [cm_norm h0]; exact h1)
  have h2 : ∀ φ, circleMap 0 ρ φ ≠ 0 := fun φ => circleMap_ne_center h0.ne'
  unfold gz
  refine ((hc.pow k).inv₀ fun φ => pow_ne_zero _ (h2 φ)).mul
    ((((continuous_const.add hc).pow _).inv₀ fun φ => pow_ne_zero _ (hn φ)).mul ?_)
  exact Complex.continuous_exp.comp
    ((continuous_const.mul hc).div (continuous_const.add hc) hn)

private theorem cJ_rec (a : ℕ) (x : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (m : ℕ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, ((circleMap 0 ρ φ) ^ m)⁻¹ * gz a x (circleMap 0 ρ φ) *
      (-(m : ℂ) + circleMap 0 ρ φ * (2 - 2 * m + x - (a + 1)) +
        (circleMap 0 ρ φ) ^ 2 * (2 - m - (a + 1))) = 0 := by
  have hn : ∀ φ, 1 + circleMap 0 ρ φ ≠ 0 := fun φ => one_add_ne (by rw [cm_norm h0]; exact h1)
  have h2 : ∀ φ, circleMap 0 ρ φ ≠ 0 := fun φ => circleMap_ne_center h0.ne'
  have hc : Continuous fun φ => circleMap 0 ρ φ := continuous_circleMap 0 ρ
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => (1 + circleMap 0 ρ φ) ^ 2 *
      (((circleMap 0 ρ φ) ^ m)⁻¹ * gz a x (circleMap 0 ρ φ)))
      (Complex.I * (((circleMap 0 ρ φ) ^ m)⁻¹ * gz a x (circleMap 0 ρ φ) *
      (-(m : ℂ) + circleMap 0 ρ φ * (2 - 2 * m + x - (a + 1)) +
        (circleMap 0 ρ φ) ^ 2 * (2 - m - (a + 1))))) φ := fun φ => by
    have d0 := hasDerivAt_circleMap 0 ρ φ
    have d1 := (d0.const_add 1).pow 2
    have d2 := (d0.pow m).inv (pow_ne_zero m (h2 φ))
    have d3 := (hasDerivAt_gz a x (hn φ)).comp φ d0
    refine (d1.mul (d2.mul d3)).congr_deriv ?_
    have hz := h2 φ
    have hz' := hn φ
    simp only [Function.comp, Pi.pow_apply, Pi.inv_apply, Pi.mul_apply]
    set z := circleMap 0 ρ φ
    cases m with
    | zero => simp; field_simp; ring
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun φ _ => hd φ) (Continuous.intervalIntegrable (continuous_const.mul
      ((cJ_cont a x h0 h1 m).mul (by fun_prop))) _ _)
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    simpa using (periodic_circleMap 0 ρ) 0
  rw [h4, sub_self] at h3
  exact (mul_eq_zero.mp h3).resolve_left Complex.I_ne_zero

private theorem mean_val {f : ℂ → ℂ} {ρ : ℝ} (h0 : 0 < ρ)
    (hf : ∀ z, ‖z‖ ≤ ρ → DifferentiableAt ℂ f z) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 ρ φ) = 2 * Real.pi * f 0 := by
  have h1 : DiffContOnCl ℂ f (Metric.ball 0 |ρ|) := by
    refine DifferentiableOn.diffContOnCl fun z hz => (hf z ?_).differentiableWithinAt
    have := Metric.closure_ball_subset_closedBall hz
    rwa [mem_closedBall_zero_iff, abs_of_pos h0] at this
  have h2 := h1.circleAverage
  rw [Real.circleAverage] at h2
  rw [← h2, Complex.real_smul]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private theorem cJ_eq (a : ℕ) (x : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    cJ a x ρ k = 2 * Real.pi * lg a k x := by
  have hd : ∀ z : ℂ, ‖z‖ ≤ ρ → DifferentiableAt ℂ (gz a x) z := fun z hz =>
    (hasDerivAt_gz a x (one_add_ne (hz.trans_lt h1))).differentiableAt
  have hz : ∀ φ, circleMap 0 ρ φ ≠ 0 := fun φ => circleMap_ne_center h0.ne'
  have hi : ∀ (c : ℂ) (k : ℕ), IntervalIntegrable (fun φ => c * (((circleMap 0 ρ φ) ^ k)⁻¹ *
      gz a x (circleMap 0 ρ φ))) volume 0 (2 * Real.pi) := fun c k =>
    (continuous_const.mul (cJ_cont a x h0 h1 k)).intervalIntegrable _ _
  have j0 : cJ a x ρ 0 = 2 * Real.pi := by
    have := mean_val h0 hd
    simpa [cJ, gz] using this
  have jm : ∫ φ in (0 : ℝ)..2 * Real.pi, circleMap 0 ρ φ * gz a x (circleMap 0 ρ φ) = 0 := by
    have := mean_val (f := fun z => z * gz a x z) h0 fun z hz => differentiableAt_id.mul (hd z hz)
    simpa using this
  induction k using Nat.twoStepInduction with
  | zero => rw [j0, lg_zero]; simp
  | one =>
    have h2 := cJ_rec a x h0 h1 1
    have h3 : ∀ φ, ((circleMap 0 ρ φ) ^ 1)⁻¹ * gz a x (circleMap 0 ρ φ) *
        (-((1 : ℕ) : ℂ) + circleMap 0 ρ φ * (2 - 2 * (1 : ℕ) + x - (a + 1)) +
        (circleMap 0 ρ φ) ^ 2 * (2 - (1 : ℕ) - (a + 1))) =
        (-1 * (((circleMap 0 ρ φ) ^ 1)⁻¹ * gz a x (circleMap 0 ρ φ)) +
          (x - (a + 1)) * (((circleMap 0 ρ φ) ^ 0)⁻¹ * gz a x (circleMap 0 ρ φ))) +
          (-(a : ℂ)) * (circleMap 0 ρ φ * gz a x (circleMap 0 ρ φ)) := fun φ => by
      have := hz φ
      push_cast
      field_simp
      ring
    simp only [h3] at h2
    have hc : Continuous fun φ => circleMap 0 ρ φ * gz a x (circleMap 0 ρ φ) := by
      refine ((continuous_circleMap 0 ρ).mul (cJ_cont a x h0 h1 0)).congr fun φ => ?_
      simp
    have hj : IntervalIntegrable (fun φ => -(a : ℂ) * (circleMap 0 ρ φ * gz a x (circleMap 0 ρ φ)))
        volume 0 (2 * Real.pi) := (hc.const_smul (-(a : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hi _ 1).add (hi _ 0)) hj,
      intervalIntegral.integral_add (hi _ 1) (hi _ 0), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, jm] at h2
    change -1 * cJ a x ρ 1 + (x - (a + 1)) * cJ a x ρ 0 + _ = 0 at h2
    rw [j0] at h2
    rw [lg_one]
    push_cast
    linear_combination -h2
  | more k ih1 ih2 =>
    have h2 := cJ_rec a x h0 h1 (k + 2)
    have h3 : ∀ φ, ((circleMap 0 ρ φ) ^ (k + 2))⁻¹ * gz a x (circleMap 0 ρ φ) *
        (-((k + 2 : ℕ) : ℂ) + circleMap 0 ρ φ * (2 - 2 * (k + 2 : ℕ) + x - (a + 1)) +
        (circleMap 0 ρ φ) ^ 2 * (2 - (k + 2 : ℕ) - (a + 1))) =
        (-((k : ℂ) + 2) * (((circleMap 0 ρ φ) ^ (k + 2))⁻¹ * gz a x (circleMap 0 ρ φ)) +
          (x - (2 * k + a + 3)) * (((circleMap 0 ρ φ) ^ (k + 1))⁻¹ * gz a x (circleMap 0 ρ φ))) +
          (-((k : ℂ) + 1 + a)) * (((circleMap 0 ρ φ) ^ k)⁻¹ * gz a x (circleMap 0 ρ φ)) :=
      fun φ => by
        have := hz φ
        push_cast
        field_simp
        ring
    simp only [h3] at h2
    rw [intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
      intervalIntegral.integral_add (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
    change -((k : ℂ) + 2) * cJ a x ρ (k + 2) + (x - (2 * k + a + 3)) * cJ a x ρ (k + 1) +
      (-((k : ℂ) + 1 + a)) * cJ a x ρ k = 0 at h2
    rw [ih1, ih2] at h2
    have h4 := congrArg (fun y : ℝ => (y : ℂ)) (lg_rec a k x)
    push_cast at h4
    have h5 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    refine mul_left_cancel₀ h5 ?_
    linear_combination -h2 - 2 * Real.pi * h4

/-- **Contour formula for the signed Laguerre polynomials**, on a symmetric interval. -/
private theorem lg_contour (a : ℕ) (x : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    ∫ φ in (-Real.pi)..Real.pi, ((circleMap 0 ρ φ) ^ k)⁻¹ * gz a x (circleMap 0 ρ φ) =
      2 * Real.pi * lg a k x := by
  have hp : Function.Periodic (fun φ => ((circleMap 0 ρ φ) ^ k)⁻¹ * gz a x (circleMap 0 ρ φ))
      (2 * Real.pi) := fun φ => by simp only [(periodic_circleMap 0 ρ) φ]
  have h2 := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
  rw [h2]
  exact cJ_eq a x h0 h1 k

/-- The exponent identity along the contour. -/
private theorem gz_split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a k : ℕ) (X : ℝ) (s : ℂ)
    (h : 1 + (q / (p + q) : ℂ) * (Complex.exp s - 1) ≠ 0) :
    (((q / p : ℝ) * Complex.exp s) ^ k)⁻¹ * gz a ((p + q) ^ 2 * X) ((q / p : ℝ) * Complex.exp s) =
      ((p / q : ℝ) : ℂ) ^ k * ((p / (p + q) : ℝ) : ℂ) ^ (a + 1) *
          Complex.exp (((p + q) * q * X : ℝ)) *
        (Complex.exp (-(k * s)) * ((1 + (q / (p + q) : ℂ) * (Complex.exp s - 1)) ^ (a + 1))⁻¹ *
          Complex.exp ((p * q * X : ℝ) * ((Complex.exp s - 1) /
            (1 + (q / (p + q) : ℂ) * (Complex.exp s - 1))))) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpq : (p : ℂ) + q ≠ 0 := by exact_mod_cast (add_pos hp hq).ne'
  set e := Complex.exp s with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero s
  have h1 : 1 + ((q / p : ℝ) : ℂ) * e = ((p + q) / p) * (1 + (q / (p + q) : ℂ) * (e - 1)) := by
    push_cast; field_simp; ring
  have h2 : Complex.exp (-(k * s)) = (e ^ k)⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_nat_mul]
  have h3 : p + q * e ≠ 0 := by
    intro h0
    apply h
    field_simp
    linear_combination h0
  rw [gz, h1, h2]
  have h4 : ((((p + q) ^ 2 * X : ℝ) : ℂ) * (((q / p : ℝ) : ℂ) * e) /
      (((p + q) / p) * (1 + (q / (p + q) : ℂ) * (e - 1)))) = (((p + q) * q * X : ℝ) : ℂ) +
        (p * q * X : ℝ) * ((e - 1) / (1 + (q / (p + q) : ℂ) * (e - 1))) := by
    have h5 : (p : ℂ) + q + q * (e - 1) ≠ 0 := by
      intro h0; exact h3 (by linear_combination h0)
    push_cast
    field_simp
    ring
  have i1 : (((q / p : ℝ) : ℂ) ^ k)⁻¹ = ((p / q : ℝ) : ℂ) ^ k := by
    rw [← inv_pow]; congr 1; push_cast; rw [inv_div]
  have i2 : ((((p : ℂ) + q) / p) ^ (a + 1))⁻¹ = ((p / (p + q) : ℝ) : ℂ) ^ (a + 1) := by
    rw [← inv_pow]; congr 1; push_cast; rw [inv_div]
  rw [h4, Complex.exp_add, mul_pow, mul_pow, mul_inv, mul_inv, i1, i2]
  ring

/-- The modulus of the contour integrand depends on the angle through `y` only. -/
private theorem mod_y {b σ : ℝ} (hb : 0 < b) (hb1 : b < 1) (c y : ℝ)
    (hy : y = (1 - b) ^ 2 + b ^ 2 * σ ^ 2 + 2 * b * (1 - b) * σ * c) (hy0 : 0 < y) :
    ((σ * c - 1) * (1 - b + b * σ * c) + b * σ ^ 2 * (1 - c ^ 2)) / y =
      (1 / b) * (1 - 1 / (2 * (1 - b)) - ((1 - b) ^ 2 - b ^ 2 * σ ^ 2) / (2 * (1 - b) * y)) := by
  have h1 : 1 - b ≠ 0 := by linarith
  field_simp
  rw [hy]
  ring

/-- The exponent at the saddle, divided by its scale. -/
private noncomputable def sF (b e : ℝ) : ℝ := b ^ 2 * e + (1 - 2 * b) / 2 -
  (1 - 2 * b) * Real.log (1 - b * (1 - Real.exp (-e))) -
    (1 - 2 * b + b * (1 - Real.exp (-e))) / (2 * (1 - b * (1 - Real.exp (-e))))

private theorem sF_m {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 ≤ e) :
    1 / 2 ≤ 1 - b * (1 - Real.exp (-e)) ∧ 0 ≤ 1 - Real.exp (-e) ∧ 1 - Real.exp (-e) ≤ e := by
  have h1 := Real.exp_pos (-e)
  have h2 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 := Real.add_one_le_exp (-e)
  refine ⟨by nlinarith, by linarith, by linarith⟩

private theorem sF_der {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 ≤ e) : HasDerivAt (sF b)
    ((b * (1 - b) * (1 - Real.exp (-e)) / (1 - b * (1 - Real.exp (-e)))) ^ 2) e := by
  obtain ⟨h1, h2, h3⟩ := sF_m hb hb1 he
  have hm : 1 - b * (1 - Real.exp (-e)) ≠ 0 := by linarith
  have d0 : HasDerivAt (fun e : ℝ => Real.exp (-e)) (-Real.exp (-e)) e := by
    simpa using (hasDerivAt_neg e).exp
  have d1 : HasDerivAt (fun e : ℝ => 1 - b * (1 - Real.exp (-e))) (-(b * Real.exp (-e))) e :=
    (((d0.const_sub 1).const_mul b).const_sub 1).congr_deriv (by ring)
  have d2 : HasDerivAt (fun e : ℝ => 1 - 2 * b + b * (1 - Real.exp (-e))) (b * Real.exp (-e)) e :=
    (((d0.const_sub 1).const_mul b).const_add (1 - 2 * b)).congr_deriv (by ring)
  have d3 := (((((hasDerivAt_id e).const_mul (b ^ 2)).add_const ((1 - 2 * b) / 2)).sub
    ((d1.log hm).const_mul (1 - 2 * b))).sub (d2.fun_div (d1.const_mul 2) (by positivity)))
  refine d3.congr_deriv ?_
  set σ := Real.exp (-e)
  field_simp
  ring

/-- The saddle value is of the order of the cube of the scale. -/
private theorem sF_le {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 ≤ e) :
    sF b e ≤ 4 / 3 * (b * (1 - b)) ^ 2 * e ^ 3 := by
  set G : ℝ → ℝ := fun e => 4 / 3 * (b * (1 - b)) ^ 2 * e ^ 3 - sF b e
  have hd : ∀ x, 0 ≤ x → HasDerivAt G (4 * (b * (1 - b)) ^ 2 * x ^ 2 -
      (b * (1 - b) * (1 - Real.exp (-x)) / (1 - b * (1 - Real.exp (-x)))) ^ 2) x := fun x hx =>
    (((hasDerivAt_pow 3 x).const_mul _).sub (sF_der hb hb1 hx)).congr_deriv (by push_cast; ring)
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hd x hx').deriv, sub_nonneg]
    obtain ⟨h1, h2, h3⟩ := sF_m hb hb1 hx'
    have h4 : b * (1 - b) * (1 - Real.exp (-x)) / (1 - b * (1 - Real.exp (-x))) ≤
        2 * (b * (1 - b)) * x := by
      rw [div_le_iff₀ (by linarith)]
      have h5 : 0 ≤ b * (1 - b) := mul_nonneg hb.le (by linarith)
      nlinarith [mul_nonneg h5 hx', mul_le_mul_of_nonneg_left h3 h5,
        mul_nonneg (mul_nonneg h5 hx') (sub_nonneg.mpr h1)]
    have h6 : 0 ≤ b * (1 - b) * (1 - Real.exp (-x)) / (1 - b * (1 - Real.exp (-x))) :=
      div_nonneg (mul_nonneg (mul_nonneg hb.le (by linarith)) h2) (by linarith)
    calc _ ≤ (2 * (b * (1 - b)) * x) ^ 2 := pow_le_pow_left₀ h6 h4 2
      _ = _ := by ring
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr he) he
  have h1 : G 0 = 0 := by simp [G, sF]
  rw [h1] at h0
  simp only [G] at h0
  linarith

private theorem del_low {e σ : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 2) (hσ : σ = Real.exp (-e)) :
    3 / 4 * e ≤ 1 - σ := by
  have hσ0 : 0 < σ := hσ ▸ Real.exp_pos _
  have h1 := Real.quadratic_le_exp_of_nonneg he.le
  have h2 : σ * Real.exp e = 1 := by rw [hσ, ← Real.exp_add]; simp
  have h4 : σ * (1 + e + e ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 hσ0.le).trans_eq h2
  by_contra! h5
  have h6 : 1 - 3 / 4 * e < σ := by linarith
  have h7 : (1 - 3 / 4 * e) * (1 + e + e ^ 2 / 2) < 1 :=
    (mul_lt_mul_of_pos_right h6 (by positivity)).trans_le h4
  nlinarith [mul_pos he he, mul_nonneg he.le (sub_nonneg.mpr he1),
    mul_nonneg (mul_pos he he).le (sub_nonneg.mpr he1)]

private theorem lin_bd {e w ε a ξ τ X K m δ : ℝ} (he : 0 < e) (hm0 : 0 < m) (hm : 1 / 2 ≤ m) (hm1 :
    m ≤ 1)
    (hδ1 : δ ≤ e) (hδ2 : 3 / 4 * e ≤ δ) (hε : ε * w * e = 1) (hX1 : 1 + ε * ξ ≤ X) (hK0 : 0 ≤ K)
    (hKa : K - a = 2 * w * δ / m) (hξ : -τ ≤ ξ) (hτ : 0 ≤ τ) :
    a / 2 * (ε * ξ) - (X - 1) * K / 2 ≤ 2 * τ - 3 / 4 * ξ := by
  have h1 : ε * ξ * K ≤ (X - 1) * K := mul_le_mul_of_nonneg_right (by linarith) hK0
  have h2 : a / 2 * (ε * ξ) - ε * ξ * K / 2 = -(ξ * (δ / (e * m))) := by
    have : a / 2 * (ε * ξ) - ε * ξ * K / 2 = -(ε * ξ * (K - a) / 2) := by ring
    rw [this, hKa]
    have h4 : ε * w = 1 / e := (eq_div_iff he.ne').mpr hε
    have : ε * ξ * (2 * w * δ / m) / 2 = (ε * w) * (ξ * δ / m) := by ring
    rw [this, h4]; field_simp
  have h5 : 3 / 4 ≤ δ / (e * m) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_of_le_one_right he.le hm1
    linarith
  have h6 : δ / (e * m) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hm he.le
    linarith
  have h7 : (3 / 4 - δ / (e * m)) * (ξ + τ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h8 : (δ / (e * m) - 3 / 4) * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right (by linarith) hτ
  linarith

private theorem gau_bd {b e σ μ δ u c d : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 < e)
    (hσ2 : 1 / 2 ≤ σ) (hμ : 0 < μ) (hδ2 : 3 / 4 * e ≤ δ)
    (hc : c ≤ 1 - 2 / Real.pi ^ 2 * (e * u) ^ 2) (hd : d = 2 * b * (1 - b) * σ * (1 - c))
    (h7 : μ * (b * (1 - b)) ^ 2 * e ^ 3 = 1) : 0 ≤ d ∧ u ^ 2 / 40 ≤ d * (μ * b * δ / 2) / 2 := by
  have hb2 : 0 < 1 - b := by linarith
  have hπ : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : 1 / 5 * (e * u) ^ 2 ≤ 1 - c := by
    have : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (e * u))
    linarith
  have hbb : 0 < b * (1 - b) := mul_pos hb hb2
  have h4 : b * (1 - b) * (1 / 5 * (e * u) ^ 2) ≤ d := by
    have h5 : b * (1 - b) * 1 ≤ b * (1 - b) * (2 * σ) :=
      mul_le_mul_of_nonneg_left (by linarith) hbb.le
    calc b * (1 - b) * (1 / 5 * (e * u) ^ 2) = b * (1 - b) * 1 * (1 / 5 * (e * u) ^ 2) := by ring
      _ ≤ b * (1 - b) * (2 * σ) * (1 - c) := mul_le_mul h5 h2 (by positivity) (by positivity)
      _ = _ := by rw [hd]; ring
  have hd0 : 0 ≤ d := le_trans (by positivity) h4
  have hμb : 0 < μ * b := mul_pos hμ hb
  have h5 : μ * b * (3 / 4 * e) ≤ μ * b * δ := mul_le_mul_of_nonneg_left hδ2 hμb.le
  have h6 : b * (1 - b) * (1 / 5 * (e * u) ^ 2) * (μ * b * (3 / 4 * e) / 2) ≤ d * (μ * b * δ / 2) :=
    mul_le_mul h4 (by linarith) (by positivity) hd0
  have h8 : 1 ≤ μ * b ^ 2 * (1 - b) * e ^ 3 := by
    have h1 : μ * b ^ 2 * (1 - b) * e ^ 3 * (1 - b) = 1 := by linear_combination h7
    have h9 : 0 < μ * b ^ 2 * (1 - b) * e ^ 3 := by positivity
    have := mul_le_of_le_one_right h9.le (by linarith : 1 - b ≤ 1)
    linarith
  have h10 : b * (1 - b) * (1 / 5 * (e * u) ^ 2) * (μ * b * (3 / 4 * e) / 2) =
      3 / 40 * u ^ 2 * (μ * b ^ 2 * (1 - b) * e ^ 3) := by ring
  have h11 : 3 / 40 * u ^ 2 * 1 ≤ 3 / 40 * u ^ 2 * (μ * b ^ 2 * (1 - b) * e ^ 3) :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  have := sq_nonneg u
  exact ⟨hd0, by linarith⟩

private theorem xk_bd {b e μ ε a ξ τ X K m δ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 < e)
    (he1 : e ≤ 1 / 2) (hμ : 0 < μ) (ha : a = μ * (1 - 2 * b)) (hm1 : m ≤ 1)
    (hδ1 : δ ≤ e) (hδ2 : 3 / 4 * e ≤ δ) (hε0 : 0 < ε) (hX1 : 1 + ε * ξ ≤ X) (hK0 : 0 ≤ K)
    (hKm : K * m = a + μ * b * δ) (hξ : -τ ≤ ξ) (hτ : 0 ≤ τ)
    (hH : 2 * ε * τ * μ + 1 ≤ 3 / 8 * μ * b * e) : a + 1 + μ * b * δ / 2 ≤ X * K := by
  have hbμ : 0 < μ * b := mul_pos hμ hb
  have hbe : b * e ≤ 1 := by nlinarith
  have hbδ : b * δ ≤ 1 := (mul_le_mul_of_nonneg_left hδ1 hb.le).trans hbe
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ2
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hμ.le (by linarith)
  have hετ0 : 0 ≤ ε * τ := mul_nonneg hε0.le hτ
  have hετ : ε * τ ≤ 1 := by
    have h1 : μ * (b * e) ≤ μ * 1 := mul_le_mul_of_nonneg_left hbe hμ.le
    have h0 := mul_nonneg hετ0 hμ.le
    have h2 : (ε * τ) * μ ≤ 1 * μ := by linarith
    exact le_of_mul_le_mul_right h2 hμ
  have h1 : a + μ * b * δ ≤ K := by
    rw [← hKm]; exact mul_le_of_le_one_right hK0 hm1
  have h2 : 1 - ε * τ ≤ X := by linarith [mul_le_mul_of_nonneg_left hξ hε0.le]
  have h4 : (1 - ε * τ) * (a + μ * b * δ) ≤ X * K :=
    mul_le_mul h2 h1 (by positivity) (by linarith)
  have h5 : a + μ * b * δ ≤ 2 * μ := by
    have : μ * (b * δ) ≤ μ * 1 := mul_le_mul_of_nonneg_left hbδ hμ.le
    rw [ha]; linarith
  have h6 : ε * τ * (a + μ * b * δ) ≤ ε * τ * (2 * μ) := mul_le_mul_of_nonneg_left h5 hετ0
  have h7 : μ * b * (3 / 4 * e) ≤ μ * b * δ := mul_le_mul_of_nonneg_left hδ2 hbμ.le
  linarith

/-- **Modulus bound for the contour integrand**, in real form. -/
private theorem core_bd {b e σ y μ w ε a ξ τ X u c N : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he :
    0 < e)
    (he1 : e ≤ 1 / 2) (hσ : σ = Real.exp (-e)) (hc : c ≤ 1 - 2 / Real.pi ^ 2 * (e * u) ^ 2)
    (hy : y = (1 - b) ^ 2 + b ^ 2 * σ ^ 2 + 2 * b * (1 - b) * σ * c) (hy0 : 0 < y) (hμ : 0 < μ)
    (hN : N = μ * b ^ 2) (ha : a = μ * (1 - 2 * b)) (hw : w = μ * (b * (1 - b)))
    (h3 : w ^ 2 * e ^ 3 = μ) (hε : ε * w * e = 1) (hε0 : 0 < ε) (hX : X = Real.exp (ε * ξ))
    (hξ : -τ ≤ ξ) (hτ : 0 ≤ τ) (hH : 2 * ε * τ * μ + 1 ≤ 3 / 8 * μ * b * e) :
    N * e - (a + 1) / 2 * Real.log y +
      w * X * ((1 / b) * (1 - (y + ((1 - b) ^ 2 - b ^ 2 * σ ^ 2)) / (2 * (1 - b) * y))) -
      a / 2 * (X - 1 - ε * ξ) ≤ 4 / 3 + Real.log 2 + 2 * τ - 3 / 4 * ξ - u ^ 2 / 40 := by
  obtain ⟨hm, hδ0, hδ1⟩ := sF_m hb hb1 he.le
  have hsF := sF_le hb hb1 he.le
  rw [sF] at hsF
  rw [← hσ] at hm hδ0 hδ1 hsF
  have hσ0 : 0 < σ := hσ ▸ Real.exp_pos _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - σ := ⟨_, rfl⟩
  rw [← hδ] at hm hδ0 hδ1 hsF
  have hσδ : σ = 1 - δ := by rw [hδ]; ring
  obtain ⟨m, hmd⟩ : ∃ m, m = 1 - b * δ := ⟨_, rfl⟩
  rw [← hmd] at hm hsF
  have hm0 : 0 < m := by linarith
  have hm1 : m ≤ 1 := by rw [hmd]; nlinarith
  have hb2 : 0 < 1 - b := by linarith
  have hδ2 : 3 / 4 * e ≤ δ := hδ ▸ del_low he he1 hσ
  -- the ratio of squares
  have hcm : c ≤ 1 := hc.trans (by have : 0 ≤ 2 / Real.pi ^ 2 * (e * u) ^ 2 := by positivity
                                   linarith)
  have hmy : m ^ 2 - y = 2 * b * (1 - b) * σ * (1 - c) := by rw [hmd, hy, hσδ]; ring
  have hmy0 : 0 ≤ m ^ 2 - y := by rw [hmy]; have := sub_nonneg.mpr hcm; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = m ^ 2 / y := ⟨_, rfl⟩
  have hyR : y = m ^ 2 / R := by rw [hR]; field_simp
  have hR1 : m ^ 2 - y ≤ R - 1 := by
    have : R - 1 = (m ^ 2 - y) / y := by rw [hR]; field_simp
    rw [this, le_div_iff₀ hy0]
    have h1 : m ^ 2 ≤ 1 := pow_le_one₀ hm0.le hm1
    exact mul_le_of_le_one_right hmy0 (by linarith)
  have hR0 : 0 < R := by linarith
  have hlogy : Real.log y = 2 * Real.log m - Real.log R := by
    rw [hyR, Real.log_div (by positivity) hR0.ne', Real.log_pow]; push_cast; ring
  have hlogR := Real.log_le_sub_one_of_pos hR0
  obtain ⟨K, hK⟩ : ∃ K, K = (a + μ * b * δ) / m := ⟨_, rfl⟩
  have hKm : K * m = a + μ * b * δ := by rw [hK]; field_simp
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hμ.le (by linarith)
  have hμb : 0 < μ * b := by positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hmain : w * X * ((1 / b) * (1 - (y + ((1 - b) ^ 2 - b ^ 2 * σ ^ 2)) / (2 * (1 - b) * y))) =
      X * (a / 2 - K * R / 2) := by
    have hD : (1 - b) ^ 2 - b ^ 2 * σ ^ 2 = (1 - 2 * b + b * δ) * m := by rw [hσδ, hmd]; ring
    have h1 : ((1 - 2 * b + b * δ) * m) / y = K * R / μ := by
      rw [hK, hR, ha]; field_simp
    rw [hD]
    have h2 : (y + (1 - 2 * b + b * δ) * m) / (2 * (1 - b) * y) =
        (1 + ((1 - 2 * b + b * δ) * m) / y) / (2 * (1 - b)) := by field_simp
    rw [h2, h1, hw, ha]
    field_simp
    ring
  -- the saddle value
  have hsad : N * e + a / 2 - a * Real.log m - K / 2 ≤ 4 / 3 := by
    have h1 : N * e + a / 2 - a * Real.log m - K / 2 = μ * (b ^ 2 * e + (1 - 2 * b) / 2 -
        (1 - 2 * b) * Real.log m - (1 - 2 * b + b * δ) / (2 * m)) := by
      rw [hK, hN, ha]; field_simp
    have h2 : μ * (4 / 3 * (b * (1 - b)) ^ 2 * e ^ 3) = 4 / 3 := by
      have : μ * (μ * ((b * (1 - b)) ^ 2 * e ^ 3)) = μ * 1 := by
        rw [mul_one]; nth_rewrite 3 [← h3]; rw [hw]; ring
      linear_combination 4 / 3 * mul_left_cancel₀ hμ.ne' this
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_left hsF hμ.le
  -- the linear term
  have hX1 : 1 + ε * ξ ≤ X := by rw [hX]; linarith [Real.add_one_le_exp (ε * ξ)]
  have hKa : K - a = 2 * w * δ / m := by
    rw [eq_div_iff hm0.ne', sub_mul, hKm, hmd, hw, ha]; ring
  have h7 : μ * (b * (1 - b)) ^ 2 * e ^ 3 = 1 := by
    have : μ * (μ * (b * (1 - b)) ^ 2 * e ^ 3) = μ * 1 := by
      rw [mul_one]; nth_rewrite 3 [← h3]; rw [hw]; ring
    exact mul_left_cancel₀ hμ.ne' this
  have hlin := lin_bd he hm0 hm hm1 hδ1 hδ2 hε hX1 hK0 hKa hξ hτ
  have hXK := xk_bd hb hb1 he he1 hμ ha hm1 hδ1 hδ2 hε0 hX1 hK0 hKm hξ hτ hH
  have hgau : u ^ 2 / 40 ≤ (R - 1) * (X * K - (a + 1)) / 2 := by
    have hg := (gau_bd hb hb1 he (by linarith) hμ hδ2 hc hmy h7).2
    have h1 : (m ^ 2 - y) * (μ * b * δ / 2) ≤ (R - 1) * (X * K - (a + 1)) :=
      mul_le_mul hR1 (by linarith) (by positivity) (by linarith)
    linarith
  have hlogm : -Real.log m ≤ Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) ((inv_le_comm₀ hm0 (by norm_num)).mpr (by linarith))
  have hlast : (a + 1) / 2 * Real.log R ≤ (a + 1) / 2 * (R - 1) :=
    mul_le_mul_of_nonneg_left hlogR (by linarith)
  rw [hmain, hlogy]
  linarith

/-- The contour integrand in the edge scale. -/
private noncomputable def hI (a k : ℕ) (b v e u : ℝ) : ℂ :=
  Complex.exp (-(k * -(e * (1 + u * Complex.I)))) *
    ((1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)) ^ (a + 1))⁻¹ *
    Complex.exp ((v : ℂ) * ((Complex.exp (-(e * (1 + u * Complex.I))) - 1) /
      (1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1))))

private theorem Es_re (e u : ℝ) : (Complex.exp (-((e : ℂ) * (1 + u * Complex.I)))).re =
    Real.exp (-e) * Real.cos (e * u) ∧
    (Complex.exp (-((e : ℂ) * (1 + u * Complex.I)))).im = -(Real.exp (-e) * Real.sin (e * u)) := by
  have h1 : (-((e : ℂ) * (1 + u * Complex.I))).re = -e := by simp
  have h2 : (-((e : ℂ) * (1 + u * Complex.I))).im = -(e * u) := by simp
  constructor
  · rw [Complex.exp_re, h1, h2, Real.cos_neg]
  · rw [Complex.exp_im, h1, h2, Real.sin_neg]; ring

/-- The squared modulus of the denominator. -/
private theorem Zs_sq (b e u : ℝ) :
    ‖1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)‖ ^ 2 =
      (1 - b) ^ 2 + b ^ 2 * Real.exp (-e) ^ 2 +
        2 * b * (1 - b) * Real.exp (-e) * Real.cos (e * u) := by
  obtain ⟨h1, h2⟩ := Es_re e u
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.sub_im, add_zero, zero_add, h1, h2]
  linear_combination b ^ 2 * Real.exp (-e) ^ 2 * Real.sin_sq_add_cos_sq (e * u)

private theorem Zs_ne {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 < e) (u : ℝ) :
    1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1) ≠ 0 := by
  intro h
  have h1 := Zs_sq b e u
  rw [h, norm_zero] at h1
  have h2 : Real.exp (-e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 := Real.exp_pos (-e)
  have h4 := Real.neg_one_le_cos (e * u)
  have h5 : 0 < 1 - b - b * Real.exp (-e) := by nlinarith
  have h6 : 0 ≤ 2 * b * (1 - b) * Real.exp (-e) * (Real.cos (e * u) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h3.le) (by linarith)
  nlinarith [mul_pos h5 h5]

/-- The real part of the quotient in the exponent. -/
private theorem Qs_re {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he : 0 < e) (u : ℝ) {y : ℝ}
    (hy : y = (1 - b) ^ 2 + b ^ 2 * Real.exp (-e) ^ 2 +
        2 * b * (1 - b) * Real.exp (-e) * Real.cos (e * u)) :
    ((Complex.exp (-(e * (1 + u * Complex.I))) - 1) /
      (1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1))).re =
    (1 / b) * (1 - (y + ((1 - b) ^ 2 - b ^ 2 * Real.exp (-e) ^ 2)) / (2 * (1 - b) * y)) := by
  have hz := Zs_ne hb hb1 he u
  have h0 := Zs_sq b e u
  rw [← hy] at h0
  obtain ⟨h1, h2⟩ := Es_re e u
  have hy0 : y ≠ 0 := by rw [← h0]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  set E := Complex.exp (-(e * (1 + u * Complex.I))) with hE
  have h3 : (E - 1) / (1 + (b : ℂ) * (E - 1)) =
      ((1 / b : ℝ) : ℂ) * (1 - (1 + (b : ℂ) * (E - 1))⁻¹) := by
    have h5 : 1 - (1 + (b : ℂ) * (E - 1))⁻¹ = (b * (E - 1)) / (1 + (b : ℂ) * (E - 1)) := by
      rw [eq_div_iff hz, sub_mul, inv_mul_cancel₀ hz]; ring
    rw [h5]; push_cast; field_simp
  rw [h3, Complex.re_ofReal_mul, Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq, h0,
    Complex.one_re]
  congr 2
  have h4 : (1 + (b : ℂ) * (E - 1)).re = 1 + b * (Real.exp (-e) * Real.cos (e * u) - 1) := by
    simp [h1]
  have hb2 : 1 - b ≠ 0 := by linarith
  rw [h4]
  field_simp
  rw [hy]; ring

private theorem hI_meas (a k : ℕ) (b v e : ℝ) : Measurable (hI a k b v e) := by
  unfold hI; fun_prop

/-- **Domination of the contour integrand.** -/
private theorem hI_le {b e μ w ε ξ τ X u : ℝ} {N a k : ℕ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (he :
    0 < e)
    (he1 : e ≤ 1 / 2) (hu : |e * u| ≤ Real.pi) (hμ : 0 < μ)
    (hN : (N : ℝ) = μ * b ^ 2) (ha : (a : ℝ) = μ * (1 - 2 * b)) (hw : w = μ * (b * (1 - b)))
    (h3 : w ^ 2 * e ^ 3 = μ) (hε : ε * w * e = 1) (hε0 : 0 < ε) (hX : X = Real.exp (ε * ξ))
    (hξ : -τ ≤ ξ) (hτ : 0 ≤ τ) (hH : 2 * ε * τ * μ + 1 ≤ 3 / 8 * μ * b * e) (hk : k ≤ N + 1) :
    ‖hI a k b (w * X) e u‖ * Real.exp (-(a / 2 * (X - 1 - ε * ξ))) ≤
      Real.exp (4 + 2 * τ) * Real.exp (-(3 / 4) * ξ) * Real.exp (-(1 / 40) * u ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - b) ^ 2 + b ^ 2 * Real.exp (-e) ^ 2 +
        2 * b * (1 - b) * Real.exp (-e) * Real.cos (e * u) := ⟨_, rfl⟩
  have hz := Zs_ne hb hb1 he u
  have h0 := Zs_sq b e u
  rw [← hy] at h0
  have hy0 : 0 < y := by rw [← h0]; exact pow_pos (norm_pos_iff.mpr hz) 2
  have hq := Qs_re hb hb1 he u hy
  have hr := norm_pos_iff.mpr hz
  have hlog :
      Real.log y = 2 * Real.log ‖1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)‖ := by
    rw [← h0, Real.log_pow]; push_cast; ring
  have hcore := core_bd (u := u) hb hb1 he he1 rfl (Real.cos_le_one_sub_mul_cos_sq hu) hy hy0 hμ hN
    ha hw h3 hε hε0 hX hξ hτ hH
  have hn1 : ‖Complex.exp (-(k * -((e : ℂ) * (1 + u * Complex.I))))‖ = Real.exp (k * e) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hn2 : ‖((1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)) ^ (a + 1))⁻¹‖ =
      Real.exp (-((a + 1) / 2 * Real.log y)) := by
    rw [norm_inv, norm_pow, hlog, Real.exp_neg]
    congr 1
    rw [show ((a : ℝ) + 1) / 2 *
        (2 * Real.log ‖1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)‖)
      = ((a + 1 : ℕ) : ℝ) * Real.log ‖1 + (b :
          ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1)‖ by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log hr]
  have hn3 : ‖Complex.exp (((w * X : ℝ) : ℂ) * ((Complex.exp (-(e * (1 + u * Complex.I))) - 1) /
      (1 + (b : ℂ) * (Complex.exp (-(e * (1 + u * Complex.I))) - 1))))‖ = Real.exp (w * X *
        ((1 / b) * (1 - (y + ((1 - b) ^ 2 - b ^ 2 * Real.exp (-e) ^ 2)) / (2 * (1 - b) * y)))) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, hq]
  rw [hI, norm_mul, norm_mul, hn1, hn2, hn3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hk' : (k : ℝ) * e ≤ N * e + 1 := by
    have : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
    nlinarith
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- **Cubic expansion of the exponent at the double saddle.** -/
private theorem saddle_cubic {b μ e : ℝ} {ζ : ℂ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) (hμ : 0 < μ) (he :
    0 < e)
    (hs : e * ‖ζ‖ ≤ 1 / 2) (hc : μ * (b * (1 - b)) ^ 2 * e ^ 3 = 1) :
    ‖((μ * b ^ 2 : ℝ) : ℂ) * (e * ζ) - ((μ * (1 - 2 * b) : ℝ) : ℂ) *
        Complex.log (1 + (b : ℂ) * (Complex.exp (-(e * ζ)) - 1)) +
      ((μ * (b * (1 - b)) : ℝ) : ℂ) * ((Complex.exp (-(e * ζ)) - 1) /
        (1 + (b : ℂ) * (Complex.exp (-(e * ζ)) - 1))) - ζ ^ 3 / 3‖ ≤ 20 * e * ‖ζ‖ ^ 4 := by
  set c : ℝ := μ * (b * (1 - b)) ^ 2 with hcd
  have hc0 : 0 < c := by have : 0 < 1 - b := by linarith
                         positivity
  -- estimates at a point of the segment
  have est : ∀ x ∈ Set.Icc 0 e, ‖(Complex.exp (-(x * ζ)) - 1)‖ ≤ 2 * (x * ‖ζ‖) ∧
      1 / 2 ≤ (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1)).re ∧
      ‖((Complex.exp (-(x * ζ)) - 1) / (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1))) ^ 2 -
        (x * ζ) ^ 2‖ ≤ 20 * (x * ‖ζ‖) ^ 3 := by
    intro x hx
    have hxn : ‖-((x : ℂ) * ζ)‖ = x * ‖ζ‖ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hx2 : x * ‖ζ‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)).trans hs
    have hx0 : 0 ≤ x * ‖ζ‖ := mul_nonneg hx.1 (norm_nonneg _)
    set r := x * ‖ζ‖ with hr
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -((x : ℂ) * ζ)) (by rw [hxn]; linarith)
    have h2 := Complex.norm_exp_sub_one_le (x := -((x : ℂ) * ζ)) (by rw [hxn]; linarith)
    rw [hxn] at h1 h2
    set E := Complex.exp (-((x : ℂ) * ζ)) - 1 with hE
    have h1' : ‖E + x * ζ‖ ≤ r ^ 2 := by simpa [sub_neg_eq_add] using h1
    have hbn : ‖(b : ℂ) * E‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      nlinarith [norm_nonneg E]
    have hre : 1 / 2 ≤ (1 + (b : ℂ) * E).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm ((b : ℂ) * E)).trans hbn)).1
      rw [Complex.add_re, Complex.one_re]; linarith
    have hZ : 1 / 2 ≤ ‖1 + (b : ℂ) * E‖ := hre.trans (Complex.re_le_norm _)
    have hZ0 : 1 + (b : ℂ) * E ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨h2, hre, ?_⟩
    have h3 : E / (1 + (b : ℂ) * E) + x * ζ = ((E + x * ζ) + x * ζ * (b * E)) / (1 + (b : ℂ) * E) :=
        by
      rw [eq_div_iff hZ0, add_mul, div_mul_cancel₀ _ hZ0]; ring
    have hxz : ‖(x : ℂ) * ζ‖ = r := by rw [← hxn, norm_neg]
    have h4 : ‖E / (1 + (b : ℂ) * E) + x * ζ‖ ≤ 4 * r ^ 2 := by
      rw [h3, norm_div, div_le_iff₀ (by linarith)]
      have h5 : ‖(E + x * ζ) + x * ζ * (b * E)‖ ≤ r ^ 2 + r * r := by
        refine (norm_add_le _ _).trans (add_le_add h1' ?_)
        rw [norm_mul, hxz]
        exact mul_le_mul_of_nonneg_left hbn hx0
      nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hZ)]
    have h5 : ‖E / (1 + (b : ℂ) * E) - x * ζ‖ ≤ 5 * r := by
      rw [show E / (1 + (b : ℂ) * E) - x * ζ = (E / (1 + (b : ℂ) * E)) + -(x * ζ) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, hxz, norm_div]
      have : ‖E‖ / ‖1 + (b : ℂ) * E‖ ≤ 4 * r := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    rw [show (E / (1 + (b : ℂ) * E)) ^ 2 - (x * ζ) ^ 2 =
      (E / (1 + (b : ℂ) * E) + x * ζ) * (E / (1 + (b : ℂ) * E) - x * ζ) by ring, norm_mul]
    calc _ ≤ 4 * r ^ 2 * (5 * r) := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set G : ℝ → ℂ := fun x => ((μ * b ^ 2 : ℝ) : ℂ) * (x * ζ) - ((μ * (1 - 2 * b) : ℝ) : ℂ) *
        Complex.log (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1)) +
      ((μ * (b * (1 - b)) : ℝ) : ℂ) * ((Complex.exp (-(x * ζ)) - 1) /
        (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1))) - (c : ℂ) * (x : ℂ) ^ 3 * ζ ^ 3 / 3 with hG
  have hd : ∀ x ∈ Set.Icc 0 e, HasDerivWithinAt G ((c : ℂ) * ζ *
      (((Complex.exp (-(x * ζ)) - 1) / (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1))) ^ 2 -
        (x * ζ) ^ 2)) (Set.Icc 0 e) x := fun x hx => by
    obtain ⟨-, h2, -⟩ := est x hx
    have hZ0 : 1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1) ≠ 0 := by
      intro h; rw [h] at h2; norm_num at h2
    have d0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have d1 : HasDerivAt (fun x : ℝ => (x : ℂ) * ζ) (1 * ζ) x := d0.mul_const ζ
    have d2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x * ζ)) - 1)
        (Complex.exp (-(x * ζ)) * -(1 * ζ)) x := (d1.fun_neg.cexp).sub_const 1
    have d3 : HasDerivAt (fun x : ℝ => 1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1))
        ((b : ℂ) * (Complex.exp (-(x * ζ)) * -(1 * ζ))) x := (d2.const_mul _).const_add 1
    have d4 := d3.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
    have d5 := d2.fun_div d3 hZ0
    have d6 :=
        (((d1.const_mul ((μ * b ^ 2 : ℝ) : ℂ)).sub (d4.const_mul ((μ * (1 - 2 * b) : ℝ) : ℂ))).add
      (d5.const_mul ((μ * (b * (1 - b)) : ℝ) : ℂ))).sub
        ((((d0.pow 3).const_mul (c : ℂ)).mul_const (ζ ^ 3)).div_const 3)
    refine (d6.congr_deriv ?_).hasDerivWithinAt
    simp only [hcd]
    push_cast
    set E := Complex.exp (-(x * ζ)) with hE
    field_simp
    ring
  have hB : ∀ x ∈ Set.Ico 0 e, ‖(c : ℂ) * ζ *
      (((Complex.exp (-(x * ζ)) - 1) / (1 + (b : ℂ) * (Complex.exp (-(x * ζ)) - 1))) ^ 2 -
        (x * ζ) ^ 2)‖ ≤ c * ‖ζ‖ * (20 * (e * ‖ζ‖) ^ 3) := fun x hx => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    refine mul_le_mul_of_nonneg_left (((est x ⟨hx.1, hx.2.le⟩).2.2).trans ?_) (by positivity)
    have := hx.1
    have := hx.2.le
    gcongr
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hB e ⟨he.le, le_rfl⟩
  have h0 : G 0 = 0 := by simp [hG]
  have h1 : (c : ℂ) * (e : ℂ) ^ 3 = 1 := by exact_mod_cast hc
  rw [h0, sub_zero] at h
  have h2 : G e = ((μ * b ^ 2 : ℝ) : ℂ) * (e * ζ) - ((μ * (1 - 2 * b) : ℝ) : ℂ) *
        Complex.log (1 + (b : ℂ) * (Complex.exp (-(e * ζ)) - 1)) +
      ((μ * (b * (1 - b)) : ℝ) : ℂ) * ((Complex.exp (-(e * ζ)) - 1) /
        (1 + (b : ℂ) * (Complex.exp (-(e * ζ)) - 1))) - ζ ^ 3 / 3 := by
    simp only [hG]; rw [h1, one_mul]
  rw [h2] at h
  refine h.trans (le_of_eq ?_)
  have : c * ‖ζ‖ * (20 * (e * ‖ζ‖) ^ 3) * (e - 0) = c * e ^ 3 * (20 * e * ‖ζ‖ ^ 4) := by ring
  rw [this, hc, one_mul]

/-- **Pointwise limit of the contour integrand.** -/
private theorem hI_lim {ι : Type*} {l : Filter ι} {b e μ w ε ξ : ι → ℝ} {N a k : ι → ℕ} (u z0 : ℝ)
    (hb : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1 / 2) (he : ∀ i, 0 < e i) (he0 : Tendsto e l (𝓝 0))
    (hμ : ∀ i, 0 < μ i) (hN : ∀ i, (N i : ℝ) = μ i * b i ^ 2)
    (ha : ∀ i, (a i : ℝ) = μ i * (1 - 2 * b i)) (hw : ∀ i, w i = μ i * (b i * (1 - b i)))
    (h3 : ∀ i, w i ^ 2 * e i ^ 3 = μ i) (hε : ∀ i, ε i * w i * e i = 1) (hε0 : ∀ i, 0 < ε i)
    (hεl : Tendsto ε l (𝓝 0)) (hξ : Tendsto ξ l (𝓝 z0)) (hk : ∀ i, k i ≤ N i + 1)
    (hk' : ∀ i, N i ≤ k i + 1) :
    Tendsto (fun i => hI (a i) (k i) (b i) (w i * Real.exp (ε i * ξ i)) (e i) u *
      (Real.exp (-(a i / 2 * (Real.exp (ε i * ξ i) - 1 - ε i * ξ i))) : ℂ)) l (𝓝 (aker 1 z0 u)) :=
          by
  set ζ : ℂ := 1 + u * Complex.I with hζ
  set E : ι → ℂ := fun i => Complex.exp (-(e i * ζ)) - 1 with hE
  set Z : ι → ℂ := fun i => 1 + (b i : ℂ) * E i with hZ
  have hZ0 : ∀ i, Z i ≠ 0 := fun i => Zs_ne (hb i) (hb1 i) (he i) u
  have hec : Tendsto (fun i => (e i : ℂ) * ζ) l (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp he0).mul_const ζ
    simpa [Function.comp_def] using this
  have hEl : Tendsto E l (𝓝 0) := by
    have := (Complex.continuous_exp.tendsto _).comp hec.neg
    simpa [Function.comp_def] using this.sub_const 1
  have hbE : Tendsto (fun i => (b i : ℂ) * E i) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (tendsto_norm_zero.comp hEl)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb i).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb1 i])
  have hZl : Tendsto Z l (𝓝 1) := by simpa using hbE.const_add 1
  have hlogl : Tendsto (fun i => Complex.log (Z i)) l (𝓝 0) := by
    have := (continuousAt_clog (Complex.one_mem_slitPlane)).tendsto.comp hZl
    simpa [Function.comp_def] using this
  -- first order behaviour of `E`
  have hEe : Tendsto (fun i => E i / (e i : ℂ)) l (𝓝 (-ζ)) := by
    have h1 : Tendsto (fun i => E i / (e i : ℂ) - -ζ) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i =>
          e i * ‖ζ‖ ^ 2) ?_ (by simpa using he0.mul_const (‖ζ‖ ^ 2))
      have h2 : ∀ᶠ i in l, e i * ‖ζ‖ < 1 := by
        have : Tendsto (fun i => e i * ‖ζ‖) l (𝓝 0) := by simpa using he0.mul_const ‖ζ‖
        exact this.eventually_lt_const one_pos
      filter_upwards [h2] with i hi
      have hei : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
      have hn : ‖-((e i : ℂ) * ζ)‖ = e i * ‖ζ‖ := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he i).le]
      have h4 :=
          Complex.norm_exp_sub_one_sub_id_le (x := -((e i : ℂ) * ζ)) (by rw [hn]; exact hi.le)
      rw [hn] at h4
      have h5 : E i / (e i : ℂ) - -ζ = (Complex.exp (-(e i * ζ)) - 1 - -(e i * ζ)) / e i := by
        simp only [hE]; field_simp
      rw [h5, norm_div, Complex.norm_real, Real.norm_of_nonneg (he i).le, div_le_iff₀ (he i)]
      refine h4.trans (le_of_eq (by ring))
    simpa using h1.add_const (-ζ)
  have hQe : Tendsto (fun i => E i / Z i / (e i : ℂ)) l (𝓝 (-ζ)) := by
    have := hEe.div hZl one_ne_zero
    rw [div_one] at this
    refine this.congr fun i => ?_
    simp only [Pi.div_apply]; rw [div_right_comm]
  -- first order behaviour of the exponential in `ξ`
  have hεξ : Tendsto (fun i => ε i * ξ i) l (𝓝 0) := by simpa using hεl.mul hξ
  have hsm : ∀ᶠ i in l, |ε i * ξ i| ≤ 1 :=
    (hεξ.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)).mono fun _ h => h.le
  have hXb : ∀ᶠ i in l, |Real.exp (ε i * ξ i) - 1 - ε i * ξ i| ≤ (ε i * ξ i) ^ 2 := by
    filter_upwards [hsm] with i hi
    have := Real.abs_exp_sub_one_sub_id_le hi
    exact this
  have hXe : Tendsto (fun i => (Real.exp (ε i * ξ i) - 1) / ε i) l (𝓝 z0) := by
    have h1 : Tendsto (fun i => (Real.exp (ε i * ξ i) - 1) / ε i - ξ i) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i => ε i * ξ i ^ 2) ?_ (by simpa using hεl.mul (hξ.pow 2))
      filter_upwards [hXb] with i hi
      have hi0 := hε0 i
      have : (Real.exp (ε i * ξ i) - 1) / ε i - ξ i = (Real.exp (ε i * ξ i) - 1 - ε i * ξ i) /
          ε i := by
        field_simp
      rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hi0, div_le_iff₀ hi0]
      exact hi.trans (le_of_eq (by ring))
    simpa using h1.add hξ
  have hlast : Tendsto (fun i => -(a i / 2 * (Real.exp (ε i * ξ i) - 1 - ε i * ξ i))) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => e i * ξ i ^ 2) ?_ (by simpa using he0.mul (hξ.pow 2))
    filter_upwards [hXb] with i hi
    have ha0 : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a i / 2)]
    have h1 : (a i : ℝ) ≤ μ i := by rw [ha i]; nlinarith [hμ i, hb i]
    have h2 : μ i * ε i ^ 2 = e i := by
      have := hε i
      have h4 := h3 i
      have h5 := (he i).ne'
      rw [← h4]
      calc w i ^ 2 * e i ^ 3 * ε i ^ 2 = (ε i * w i * e i) ^ 2 * e i := by ring
        _ = e i := by rw [this]; ring
    calc _ ≤ μ i / 2 * (ε i * ξ i) ^ 2 :=
        mul_le_mul (by linarith) hi (abs_nonneg _) (by linarith [hμ i])
      _ = μ i * ε i ^ 2 * ξ i ^ 2 / 2 := by ring
      _ ≤ _ := by rw [h2]; nlinarith [mul_nonneg (he i).le (sq_nonneg (ξ i))]
  -- the cubic part
  have hcub : Tendsto (fun i => ((μ i * b i ^ 2 : ℝ) : ℂ) * (e i * ζ) -
      ((μ i * (1 - 2 * b i) : ℝ) : ℂ) * Complex.log (Z i) +
      ((μ i * (b i * (1 - b i)) : ℝ) : ℂ) * (E i / Z i)) l (𝓝 (ζ ^ 3 / 3)) := by
    have h1 : Tendsto (fun i => ((μ i * b i ^ 2 : ℝ) : ℂ) * (e i * ζ) -
      ((μ i * (1 - 2 * b i) : ℝ) : ℂ) * Complex.log (Z i) +
      ((μ i * (b i * (1 - b i)) : ℝ) : ℂ) * (E i / Z i) - ζ ^ 3 / 3) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i => 20 * e i * ‖ζ‖ ^ 4) ?_
        (by simpa using (he0.const_mul 20).mul_const (‖ζ‖ ^ 4))
      have h2 : ∀ᶠ i in l, e i * ‖ζ‖ < 1 / 2 := by
        have : Tendsto (fun i => e i * ‖ζ‖) l (𝓝 0) := by simpa using he0.mul_const ‖ζ‖
        exact this.eventually_lt_const (by norm_num)
      filter_upwards [h2] with i hi
      refine saddle_cubic (hb i) (hb1 i) (hμ i) (he i) hi.le ?_
      have h4 := h3 i
      have : μ i * (μ i * (b i * (1 - b i)) ^ 2 * e i ^ 3) = μ i * 1 := by
        rw [mul_one]; nth_rewrite 3 [← h4]; rw [hw i]; ring
      exact mul_left_cancel₀ (hμ i).ne' this
    have h2 := h1.add_const (ζ ^ 3 / 3)
    rw [zero_add] at h2
    exact h2.congr fun i => by ring
  have hkl : Tendsto (fun i => ((k i : ℂ) - N i) * (e i * ζ)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (tendsto_norm_zero.comp hec)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h1 : (k i : ℂ) - N i = (((k i : ℝ) - N i : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h4 : (k i : ℝ) ≤ N i + 1 := by exact_mod_cast hk i
    have h5 : (N i : ℝ) ≤ k i + 1 := by exact_mod_cast hk' i
    constructor <;> linarith
  have hlin : Tendsto (fun i => ((w i * (Real.exp (ε i * ξ i) - 1) : ℝ) : ℂ) * (E i / Z i)) l
      (𝓝 (z0 * -ζ)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto z0).comp hXe).mul hQe
    refine h1.congr fun i => ?_
    have hei : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
    have hεi : (ε i : ℂ) ≠ 0 := by exact_mod_cast (hε0 i).ne'
    have h4 : (ε i : ℂ) * w i * e i = 1 := by exact_mod_cast hε i
    have h5 : (w i : ℂ) = 1 / (ε i * e i) := by field_simp; linear_combination h4
    simp only [Function.comp]
    push_cast
    rw [h5]
    field_simp
  have htot := ((((hcub.add hkl).sub hlogl).add hlin).add
    ((Complex.continuous_ofReal.tendsto 0).comp hlast))
  have hexp := (Complex.continuous_exp.tendsto _).comp htot
  have hval : aker 1 z0 u = Complex.exp (ζ ^ 3 / 3 + 0 - 0 + z0 * -ζ + ((0 : ℝ) : ℂ)) := by
    rw [aker]; congr 1; simp only [hζ]; push_cast; ring
  rw [hval]
  refine hexp.congr fun i => ?_
  have hZp : ((Z i) ^ (a i + 1))⁻¹ = Complex.exp (-((a i + 1 : ℕ) * Complex.log (Z i))) := by
    rw [Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log (hZ0 i)]
  change Complex.exp _ = Complex.exp (-(k i * -(e i * ζ))) * ((Z i) ^ (a i + 1))⁻¹ *
    Complex.exp (((w i * Real.exp (ε i * ξ i) : ℝ) : ℂ) * (E i / Z i)) * _
  rw [hZp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e1 : ((μ i * b i ^ 2 : ℝ) : ℂ) = (N i : ℂ) := by rw [← hN i]; push_cast; rfl
  have e2 : ((μ i * (1 - 2 * b i) : ℝ) : ℂ) = (a i : ℂ) := by rw [← ha i]; push_cast; rfl
  simp only [Function.comp]
  rw [e1, e2, ← hw i]
  push_cast
  ring

/-- The leading constant of the contour representation. -/
private noncomputable def Ck (a k : ℕ) (p q : ℝ) : ℝ :=
  (Real.sqrt (p * q))⁻¹ * lc a k * (p / q) ^ k * p ^ (a + 1) * Real.exp (-(a / 2))

private theorem b_half {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    0 < q / (p + q) ∧ q / (p + q) ≤ 1 / 2 := by
  have : 0 < p := hq.trans_le hqp
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- The Laguerre polynomials as an integral over the scaled contour. -/
private theorem lg_hI (a k : ℕ) {p q e X : ℝ} (hq : 0 < q) (hqp : q ≤ p) (he : 0 < e) :
    ((lg a k ((p + q) ^ 2 * X) : ℝ) : ℂ) = ((e / (2 * Real.pi) * ((p / q) ^ k *
      (p / (p + q)) ^ (a + 1) * Real.exp ((p + q) * q * X)) : ℝ) : ℂ) *
        ∫ u in (-(Real.pi / e))..(Real.pi / e), hI a k (q / (p + q)) (p * q * X) e u := by
  have hp : 0 < p := hq.trans_le hqp
  have hπ := Real.pi_pos
  have hσ : Real.exp (-e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqp1 : q / p ≤ 1 := (div_le_one hp).mpr hqp
  have h0 : 0 < q / p * Real.exp (-e) := by positivity
  have h1 : q / p * Real.exp (-e) < 1 := by
    have := Real.exp_pos (-e)
    nlinarith
  obtain ⟨hb, hb1⟩ := b_half hq hqp
  have h := lg_contour a ((p + q) ^ 2 * X) h0 h1 k
  have hs := intervalIntegral.integral_comp_mul_left (a := -(Real.pi / e)) (b := Real.pi / e)
    (fun φ => ((circleMap 0 (q / p * Real.exp (-e)) φ) ^ k)⁻¹ *
      gz a ((p + q) ^ 2 * X) (circleMap 0 (q / p * Real.exp (-e)) φ)) (neg_ne_zero.mpr he.ne')
  have h' : ∫ φ in Real.pi..(-Real.pi), ((circleMap 0 (q / p * Real.exp (-e)) φ) ^ k)⁻¹ *
      gz a ((p + q) ^ 2 * X) (circleMap 0 (q / p * Real.exp (-e)) φ) =
      -(2 * Real.pi * lg a k ((p + q) ^ 2 * X)) := by rw [intervalIntegral.integral_symm, h]
  rw [show -e * -(Real.pi / e) = Real.pi by field_simp,
      show -e * (Real.pi / e) = -Real.pi by field_simp,
    h'] at hs
  have hc : ∀ u : ℝ, circleMap 0 (q / p * Real.exp (-e)) (-e * u) =
      ((q / p : ℝ) : ℂ) * Complex.exp (-(e * (1 + u * Complex.I))) := fun u => by
    rw [circleMap, zero_add, show (-((e : ℂ) * (1 + u * Complex.I))) = ((-e : ℝ) : ℂ) +
      ((-e * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_exp]
    ring
  have hr : ∀ u : ℝ, ((circleMap 0 (q / p * Real.exp (-e)) (-e * u)) ^ k)⁻¹ *
      gz a ((p + q) ^ 2 * X) (circleMap 0 (q / p * Real.exp (-e)) (-e * u)) =
      (((p / q) ^ k * (p / (p + q)) ^ (a + 1) * Real.exp ((p + q) * q * X) : ℝ) : ℂ) *
        hI a k (q / (p + q)) (p * q * X) e u := fun u => by
    have hz := Zs_ne hb hb1 he u
    push_cast at hz
    rw [hc, gz_split hp hq a k X _ hz, hI]
    push_cast
    ring
  simp only [hr] at hs
  rw [intervalIntegral.integral_const_mul] at hs
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have h5 : ((lg a k ((p + q) ^ 2 * X) : ℝ) : ℂ) = (e / (2 * Real.pi) : ℂ) *
      (((-e)⁻¹ : ℝ) • -(2 * Real.pi * (lg a k ((p + q) ^ 2 * X) : ℂ))) := by
    rw [Complex.real_smul]; push_cast; field_simp
  rw [h5, ← hs]
  push_cast
  ring

/-- **Contour representation of the rescaled Laguerre functions.** -/
private theorem lps_hI (a k : ℕ) {p q e ε ξ : ℝ} (hq : 0 < q) (hqp : q ≤ p) (he : 0 < e) (hε0 :
    0 < ε)
    (ha : (a : ℝ) = p ^ 2 - q ^ 2) (hε : ε * (p * q) * e = 1) :
    ((Real.sqrt (ε * (p * q)) * lps a (Real.log ((p + q) ^ 2)) ε k ξ : ℝ) : ℂ) =
      ((Ck a k p q * Real.exp (ε * ξ / 2) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u in (-(Real.pi / e))..(Real.pi / e), hI a k (q / (p + q))
          (p * q * Real.exp (ε * ξ)) e u *
          (Real.exp (-(a / 2 * (Real.exp (ε * ξ) - 1 - ε * ξ))) : ℂ) := by
  have hp : 0 < p := hq.trans_le hqp
  have hpq : 0 < p + q := by positivity
  have hx : Real.exp (Real.log ((p + q) ^ 2) + ε * ξ) = (p + q) ^ 2 * Real.exp (ε * ξ) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  rw [intervalIntegral.integral_mul_const, lps, hx]
  have h1 := lg_hI a k (X := Real.exp (ε * ξ)) hq hqp he
  have h2 :
      ((Real.sqrt (ε * (p * q)) * (Real.sqrt ε * lc a k * (lW a (Real.log ((p + q) ^ 2) + ε * ξ) *
      lg a k ((p + q) ^ 2 * Real.exp (ε * ξ)))) : ℝ) : ℂ) =
      ((Real.sqrt (ε * (p * q)) * (Real.sqrt ε * lc a k * lW a (Real.log ((p + q) ^ 2) + ε * ξ)) :
          ℝ) : ℂ) *
        ((lg a k ((p + q) ^ 2 * Real.exp (ε * ξ)) : ℝ) : ℂ) := by push_cast; ring
  rw [h2, h1]
  have h3 :
      Real.sqrt (ε * (p * q)) * (Real.sqrt ε * lc a k * lW a (Real.log ((p + q) ^ 2) + ε * ξ)) *
      (e / (2 * Real.pi) * ((p / q) ^ k * (p / (p + q)) ^ (a + 1) *
        Real.exp ((p + q) * q * Real.exp (ε * ξ)))) =
      Ck a k p q * Real.exp (ε * ξ / 2) / (2 * Real.pi) *
        Real.exp (-(a / 2 * (Real.exp (ε * ξ) - 1 - ε * ξ))) := by
    have e1 : Real.sqrt (ε * (p * q)) * Real.sqrt ε * e = (Real.sqrt (p * q))⁻¹ := by
      rw [Real.sqrt_mul hε0.le]
      have h4 := Real.mul_self_sqrt hε0.le
      have h5 := Real.mul_self_sqrt (by positivity : 0 ≤ p * q)
      have h6 : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (by positivity)
      refine eq_inv_of_mul_eq_one_left ?_
      calc _ = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt (p * q) * Real.sqrt (p * q)) * e := by ring
        _ = 1 := by rw [h4, h5, hε]
    have e2 : lW a (Real.log ((p + q) ^ 2) + ε * ξ) = (p + q) ^ (a + 1) *
        Real.exp ((a + 1) / 2 * (ε * ξ) - (p + q) ^ 2 * Real.exp (ε * ξ) / 2) := by
      rw [lW, hx, show ((a : ℝ) + 1) / 2 * (Real.log ((p + q) ^ 2) + ε * ξ) -
        (p + q) ^ 2 * Real.exp (ε * ξ) / 2 = ((a + 1 : ℕ) : ℝ) * Real.log (p + q) +
          ((a + 1) / 2 * (ε * ξ) - (p + q) ^ 2 * Real.exp (ε * ξ) / 2) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hpq]
    have e3 : Real.exp ((a + 1) / 2 * (ε * ξ) - (p + q) ^ 2 * Real.exp (ε * ξ) / 2) *
        Real.exp ((p + q) * q * Real.exp (ε * ξ)) = Real.exp (-(a / 2 : ℝ)) * Real.exp (ε * ξ / 2) *
          Real.exp (-(a / 2 * (Real.exp (ε * ξ) - 1 - ε * ξ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [ha]; ring
    have e4 : (p + q) ^ (a + 1) * (p / (p + q)) ^ (a + 1) = p ^ (a + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e2, Ck, ← e1, ← e4]
    linear_combination (Real.sqrt (ε * (p * q)) * Real.sqrt ε * e * lc a k * (p + q) ^ (a + 1) *
      (p / q) ^ k * (p / (p + q)) ^ (a + 1) / (2 * Real.pi)) * e3
  have h4 := congrArg (fun x : ℝ => (x : ℂ)) h3
  push_cast at h4 ⊢
  linear_combination h4 *
    ∫ u in (-(Real.pi / e))..(Real.pi / e), hI a k (q / (p + q)) (p * q * Real.exp (ε * ξ)) e u

private theorem lc_ratio (a k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq2 : q ^ 2 = (k + 1 : ℕ))
    (hp2 : p ^ 2 = (k + 1 + a : ℕ)) : q * lc a k = p * lc a (k + 1) := by
  have h := (lc_succ a k).1
  push_cast at hq2 hp2
  have e1 : ((k : ℝ) + 1) * (k + 1 + a) = (q * p) ^ 2 := by rw [mul_pow, hq2, hp2]
  rw [e1, Real.sqrt_sq (by positivity), ← hp2] at h
  refine mul_left_cancel₀ hp.ne' ?_
  linear_combination h

/-- The leading constant one step below the edge. -/
private theorem Ck_pred (a k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq2 : q ^ 2 = (k + 1 : ℕ))
    (hp2 : p ^ 2 = (k + 1 + a : ℕ)) : Ck a k p q = Ck a (k + 1) p q := by
  have h := lc_ratio a k hp hq hq2 hp2
  have h1 : lc a k = p / q * lc a (k + 1) := by field_simp; linear_combination h
  rw [Ck, Ck, h1]; ring

/-- The leading constant at the edge through Stirling's sequence. -/
private theorem Ck_sq (a N : ℕ) {p q : ℝ} (_hN : 0 < N) (hp : 0 < p) (hq : 0 < q)
    (hq2 : q ^ 2 = (N : ℕ)) (hp2 : p ^ 2 = (N + a : ℕ)) :
    Ck a N p q ^ 2 = Stirling.stirlingSeq N / Stirling.stirlingSeq (N + a) := by
  have h2 : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * q := by
    rw [Real.sqrt_mul (by norm_num), ← hq2, Real.sqrt_sq hq.le]
  have h3 : Real.sqrt (2 * ((N + a : ℕ) : ℝ)) = Real.sqrt 2 * p := by
    rw [Real.sqrt_mul (by norm_num), ← hp2, Real.sqrt_sq hp.le]
  have h4 : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt (by positivity)
  have h5 : Real.exp (-(a / 2 : ℝ)) ^ 2 * Real.exp 1 ^ (N + a) = Real.exp 1 ^ N := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have h6 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h7 : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (by positivity)
  have hf1 : (0 : ℝ) < N.factorial := by positivity
  have hf2 : (0 : ℝ) < (N + a).factorial := by positivity
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, h2, h3, ← hq2, ← hp2, Ck]
  simp only [mul_pow, inv_pow, h4, lc_sq, div_pow]
  have he := Real.exp_pos 1
  have h8 : Real.exp (-(a / 2 : ℝ)) ^ 2 = Real.exp 1 ^ N / Real.exp 1 ^ (N + a) := by
    rw [eq_div_iff (by positivity)]; exact h5
  rw [h8]
  generalize Real.exp 1 = E at he
  field_simp
  ring

private theorem Ck_pos (a k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Ck a k p q := by
  have h1 := lc_pos a k
  have h2 : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (by positivity)
  unfold Ck; positivity

private theorem Ck_succ (a N : ℕ) {p q : ℝ} (hN : 0 < N) (hp : 0 < p) (hq : 0 < q)
    (hq2 : q ^ 2 = (N : ℕ)) (hp2 : p ^ 2 = (N + a : ℕ)) : Ck a (N + 1) p q ^ 2 =
      Ck a N p q ^ 2 * ((1 + 1 / (N : ℝ)) * (1 - 1 / ((N + a : ℕ) + 1 : ℝ))) := by
  have h1 := (lc_succ a N).2
  have hs : 0 < Real.sqrt (((N : ℝ) + 1) * (N + 1 + a)) := Real.sqrt_pos.mpr (by positivity)
  have h2 : lc a (N + 1) = (N + 1) * lc a N / Real.sqrt (((N : ℝ) + 1) * (N + 1 + a)) := by
    rw [eq_div_iff hs.ne']; linear_combination h1
  have h3 : lc a (N + 1) ^ 2 = lc a N ^ 2 * ((N + 1) / (N + 1 + a)) := by
    rw [h2, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 : (p / q) ^ 2 = (N + a) / N := by rw [div_pow, hq2, hp2]; push_cast; rfl
  have h5 : Ck a (N + 1) p q ^ 2 = ((Real.sqrt (p * q))⁻¹ * (p / q) ^ N * p ^ (a + 1) *
      Real.exp (-(a / 2))) ^ 2 * (lc a (N + 1) ^ 2 * (p / q) ^ 2) := by rw [Ck]; ring
  have h6 : Ck a N p q ^ 2 = ((Real.sqrt (p * q))⁻¹ * (p / q) ^ N * p ^ (a + 1) *
      Real.exp (-(a / 2))) ^ 2 * lc a N ^ 2 := by rw [Ck]; ring
  rw [h5, h6, h3, h4]
  push_cast
  field_simp
  ring

/-- The leading constants tend to one. -/
private theorem Ck_lim {N a : ℕ → ℕ} {p q : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hN0 : ∀ n, 1 < N n)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (hq2 : ∀ n, q n ^ 2 = (N n : ℕ))
    (hp2 : ∀ n, p n ^ 2 = (N n + a n : ℕ)) :
    Tendsto (fun n => Ck (a n) (N n - 1) (p n) (q n)) atTop (𝓝 1) ∧
      Tendsto (fun n => Ck (a n) (N n) (p n) (q n)) atTop (𝓝 1) ∧
      Tendsto (fun n => Ck (a n) (N n + 1) (p n) (q n)) atTop (𝓝 1) := by
  have hNa : Tendsto (fun n => N n + a n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hN
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : Tendsto (fun n => Ck (a n) (N n) (p n) (q n) ^ 2) atTop (𝓝 1) := by
    have := (hS.comp hN).div (hS.comp hNa) hπ
    rw [div_self hπ] at this
    refine this.congr fun n => ?_
    exact (Ck_sq (a n) (N n) (by have := hN0 n; omega) (hp n) (hq n) (hq2 n) (hp2 n)).symm
  have hsq : ∀ k : ℕ → ℕ, Tendsto (fun n => Ck (a n) (k n) (p n) (q n) ^ 2) atTop (𝓝 1) →
      Tendsto (fun n => Ck (a n) (k n) (p n) (q n)) atTop (𝓝 1) := fun k h => by
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this
    exact this.congr fun n => Real.sqrt_sq (Ck_pos _ _ (hp n) (hq n)).le
  have h2 := hsq N h1
  refine ⟨h2.congr fun n => ?_, h2, hsq (fun n => N n + 1) ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, N n = k + 1 := ⟨N n - 1, by have := hN0 n; omega⟩
    have e1 := hq2 n
    have e2 := hp2 n
    rw [hk] at e1 e2 ⊢
    exact (Ck_pred (a n) k (hp n) (hq n) e1 e2).symm
  · have c1 : Tendsto (fun n => 1 + 1 / (N n : ℝ)) atTop (𝓝 (1 + 0)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN).const_add 1
    have c2 : Tendsto (fun n => 1 - 1 / (((N n + a n : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hNa).const_sub 1
    have := h1.mul (c1.mul c2)
    norm_num only [add_zero, sub_zero, mul_one] at this
    refine this.congr fun n => ?_
    exact (Ck_succ (a n) (N n) (by have := hN0 n; omega) (hp n) (hq n) (hq2 n) (hp2 n)).symm

/-- Normalised central binomial coefficients. -/
private noncomputable def cbn (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

private theorem cbn_pos (n : ℕ) : 0 < cbn n := by
  have : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  unfold cbn; positivity

private theorem cbn_succ (n : ℕ) : (2 * n + 2) * cbn (n + 1) = (2 * n + 1) * cbn n := by
  have h : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [cbn, cbn, pow_succ]
  field_simp
  linear_combination 2 * h

private theorem cbn_lim : Tendsto (fun n : ℕ =>
    cbn n * Real.sqrt n) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 :=
      (hS.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).div (hS.pow 2) (by positivity)
  have e : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by field_simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) ^ 2 = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [Nat.centralBinom, sq, ← mul_assoc]; exact_mod_cast this
  have h3 : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt n := by
    rw [show 2 * ((2 * n : ℕ) : ℝ) = 2 ^ 2 * n by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have h5 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hf : (0 : ℝ) < n.factorial := by positivity
  have he := Real.exp_pos 1
  simp only [Function.comp, id, Pi.div_apply]
  have h7 : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h8 : ((n : ℝ) ^ n) ^ 2 = n ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
  have h9 : (Real.exp 1 ^ n) ^ 2 = Real.exp 1 ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, h3, ← h2, cbn, h7]
  push_cast
  simp only [div_pow, mul_pow, h4, h8, h9]
  set s := Real.sqrt n with hs'
  have h10 : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  rw [div_div_div_eq, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination -h5

private theorem lW_int (b : ℕ) : ∫ y, lW (2 * b + 1) y = 2 ^ (b + 1) * b.factorial := by
  have h1 :
      ∀ y, lW (2 * b + 1) y = Real.exp y • ((Real.exp y) ^ b * Real.exp (-(1 / 2 * Real.exp y))) :=
    fun y => by
      rw [smul_eq_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, lW]
      congr 1; push_cast; ring
  rw [integral_congr_ae (ae_of_all _ h1),
    integral_comp_exp fun y => y ^ b * Real.exp (-(1 / 2 * y))]
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (b : ℝ) + 1) (r := 1 / 2)
    (by positivity) (by norm_num)
  rw [Real.Gamma_nat_eq_factorial] at h2
  rw [show (2 : ℝ) ^ (b + 1) = (1 / (1 / 2)) ^ ((b : ℝ) + 1) by
    rw [one_div_one_div]; exact_mod_cast (Real.rpow_natCast 2 (b + 1)).symm, ← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- The square of the integral of an even member of the system. -/
private theorem lps_int_sq (b : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ε * (∫ x, lps (2 * b + 1) θ ε (2 * m) x) ^ 2 * ((2 * (m + b) + 1) * cbn (m + b)) = 4 * cbn m :=
        by
  have h := lps_sys (2 * b + 1) θ hε
  induction m with
  | zero =>
    have h1 : ∫ x, lps (2 * b + 1) θ ε 0 x = Real.sqrt ε * lc (2 * b + 1) 0 * ε⁻¹ *
        (2 ^ (b + 1) * b.factorial) := by
      have e0 : ∀ x, lps (2 * b + 1) θ ε 0 x = (fun y => Real.sqrt ε * lc (2 * b + 1) 0 *
          lW (2 * b + 1) y) (θ + ε * x) := fun x => by simp only [lps, lg_zero, mul_one]
      rw [integral_congr_ae (ae_of_all _ e0), affine_int (fun y => Real.sqrt ε * lc (2 * b + 1) 0 *
        lW (2 * b + 1) y) θ hε, integral_const_mul]
      rw [lW_int]; ring
    have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have h3 : (Nat.centralBinom b : ℝ) * (b.factorial : ℝ) ^ 2 = (2 * b).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show b ≤ 2 * b by omega)
      rw [show 2 * b - b = b by omega] at this
      rw [Nat.centralBinom, sq, ← mul_assoc]; exact_mod_cast this
    have h4 : lc (2 * b + 1) 0 ^ 2 = 1 / ((2 * b + 1) * (2 * b).factorial) := by
      rw [lc_sq, zero_add, Nat.factorial_succ]; push_cast; simp
    have h5 : (0 : ℝ) < (2 * b).factorial := by positivity
    have h6 : cbn 0 = 1 := by simp [cbn]
    rw [mul_zero, h1, h6, zero_add]
    simp only [Nat.cast_zero, zero_add]
    have e2 : ε * (Real.sqrt ε * lc (2 * b + 1) 0 * ε⁻¹ * (2 ^ (b + 1) * b.factorial)) ^ 2 *
        ((2 * b + 1) * cbn b) = ε * Real.sqrt ε ^ 2 * lc (2 * b + 1) 0 ^ 2 * ε⁻¹ ^ 2 *
          ((2 : ℝ) ^ (b + 1)) ^ 2 *
              ((2 * b + 1) * (Nat.centralBinom b * (b.factorial : ℝ) ^ 2 / 4 ^ b)) := by
      rw [cbn]; ring
    rw [e2, h2, h3, h4, show ((2 : ℝ) ^ (b + 1)) ^ 2 = 4 * 4 ^ b by
      rw [← pow_mul, mul_comm (b + 1) 2, pow_mul]; norm_num [pow_succ]; ring]
    field_simp
  | succ m ih =>
    have h1 := h.recI (2 * m + 1)
    rw [Nat.add_sub_cancel] at h1
    have h2 : ∀ k : ℕ, lv (2 * b + 1) ε k ^ 2 = ε ^ 2 * (k * (k + (2 * b + 1))) := fun k => by
      rw [lv, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have h3 := congrArg (fun x => x ^ 2) h1
    simp only [mul_pow] at h3
    rw [h2, h2] at h3
    set I0 := ∫ x, lps (2 * b + 1) θ ε (2 * m) x
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h3
    set I1 := ∫ x, lps (2 * b + 1) θ ε (2 * (m + 1)) x
    have c1 := cbn_succ m
    have c2 := cbn_succ (m + b)
    push_cast at h3 c2 ih ⊢
    have h4 : ((2 : ℝ) * m + 1) * (2 * m + 1 + (2 * b + 1)) * I0 ^ 2 =
        2 * (m + 1) * (2 * (m + 1) + (2 * b + 1)) * I1 ^ 2 := by
      have : ε ^ 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ this ?_
      linear_combination h3
    have h5 : (0 : ℝ) < 2 * (m + b) + 1 := by positivity
    have h6 : (0 : ℝ) < 2 * (m + b) + 2 := by positivity
    have h7 : (0 : ℝ) < 2 * m + 2 := by positivity
    have c3 : cbn (m + 1) = (2 * m + 1) * cbn m / (2 * m + 2) := by
      rw [eq_div_iff h7.ne']; linear_combination c1
    have c4 : cbn (m + 1 + b) = (2 * (m + b) + 1) * cbn (m + b) / (2 * (m + b) + 2) := by
      rw [eq_div_iff h6.ne', show m + 1 + b = m + b + 1 by ring]; linear_combination c2
    rw [c3, c4]
    have h8 : I1 ^ 2 = ((2 : ℝ) * m + 1) * (2 * m + 1 + (2 * b + 1)) * I0 ^ 2 /
        (2 * (m + 1) * (2 * (m + 1) + (2 * b + 1))) := by
      rw [eq_div_iff (by positivity)]; linear_combination -h4
    rw [h8]
    have h9 : ε * I0 ^ 2 * ((2 * (m + b) + 1) * cbn (m + b)) * (2 * m + 1) / (2 * m + 2) =
        4 * ((2 * m + 1) * cbn m / (2 * m + 2)) := by rw [ih]; ring
    rw [← h9]
    field_simp
    ring

/-- **Limit of the edge constant.** -/
private theorem kap_lim {N a b M : ℕ → ℕ} {p q ε θ : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hN : ∀ n, N n = 2 * M n) (ha : ∀ n, a n = 2 * b n + 1) (hM0 : ∀ n, 0 < M n)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (hq2 : ∀ n, q n ^ 2 = (N n : ℕ))
    (hp2 : ∀ n, p n ^ 2 = (N n + a n : ℕ)) (hε : ∀ n, 0 < ε n) :
    Tendsto (fun n => Real.sqrt (ε n * (p n * q n)) * ∫ x, lps (a n) (θ n) (ε n) (N n) x)
      atTop (𝓝 2) := by
  have hMb : Tendsto (fun n => M n + b n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hM
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hJ : ∀ n, 0 < ∫ x, lps (a n) (θ n) (ε n) (N n) x := fun n => by
    rw [hN n]; exact (lps_sys (a n) (θ n) (hε n)).even (M n)
  have h1 : Tendsto (fun n => (ε n * (p n * q n)) * (∫ x, lps (a n) (θ n) (ε n) (N n) x) ^ 2)
      atTop (𝓝 4) := by
    have c1 := (cbn_lim.comp hM).div (cbn_lim.comp hMb) (by positivity)
    rw [div_self (by positivity)] at c1
    have c2 : Tendsto (fun n => 1 - 1 / ((((2 * (M n + b n) : ℕ) : ℝ)) + 1)) atTop (𝓝 (1 - 0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (hMb.const_mul_atTop' (by norm_num : 0 < 2))).const_sub 1
    have c3 := (Real.continuous_sqrt.tendsto _).comp c2
    have c4 := (c1.mul c3).const_mul 4
    norm_num only [sub_zero, Real.sqrt_one, mul_one] at c4
    refine c4.congr fun n => ?_
    have hMn : (0 : ℝ) < M n := by exact_mod_cast hM0 n
    have hk := lps_int_sq (b n) (θ n) (hε n) (M n)
    rw [← ha n, ← hN n] at hk
    have h5 := cbn_pos (M n + b n)
    have h6 : (0 : ℝ) < 2 * (M n + b n) + 1 := by positivity
    have h7 : ε n * (∫ x, lps (a n) (θ n) (ε n) (N n) x) ^ 2 =
        4 * cbn (M n) / ((2 * (M n + b n) + 1) * cbn (M n + b n)) := by
      rw [eq_div_iff (by positivity)]; exact hk
    have hsum : (0 : ℝ) < M n + b n := by positivity
    have q1 : q n = Real.sqrt 2 * Real.sqrt (M n) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (hq n).le, hq2 n, hN n]; push_cast; rfl
    have p1 : p n = Real.sqrt (2 * (M n + b n) + 1) := by
      rw [← Real.sqrt_sq (hp n).le, hp2 n, hN n, ha n]; congr 1; push_cast; ring
    have s1 : Real.sqrt (1 - 1 / ((((2 * (M n + b n) : ℕ) : ℝ)) + 1)) =
        Real.sqrt 2 * Real.sqrt (M n + b n) / p n := by
      rw [p1, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]
      congr 1; push_cast; field_simp; ring
    have p2 : p n * p n = 2 * (M n + b n) + 1 := by rw [p1]; exact Real.mul_self_sqrt h6.le
    have hs : 0 < Real.sqrt (M n + b n) := Real.sqrt_pos.mpr hsum
    have hpn := hp n
    simp only [Function.comp, Pi.div_apply]
    rw [s1, show ε n * (p n * q n) * (∫ x, lps (a n) (θ n) (ε n) (N n) x) ^ 2 =
      (ε n * (∫ x, lps (a n) (θ n) (ε n) (N n) x) ^ 2) * (p n * q n) by ring, h7, ← p2, q1]
    push_cast
    field_simp
  have h2 := (Real.continuous_sqrt.tendsto 4).comp h1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  refine h2.congr fun n => ?_
  have h3 : 0 ≤ ε n * (p n * q n) := (mul_pos (hε n) (mul_pos (hp n) (hq n))).le
  simp only [Function.comp]
  rw [Real.sqrt_mul h3, Real.sqrt_sq (hJ n).le]

private theorem cube_lim {ι : Type*} {l : Filter ι} {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i)
    (h : Tendsto (fun i => x i ^ 3) l (𝓝 0)) : Tendsto x l (𝓝 0) := by
  have h1 := h.rpow_const (p := (((3 : ℕ) : ℝ))⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h1
  exact h1.congr fun i => Real.pow_rpow_inv_natCast (h0 i) (by norm_num)

/-- The scaling parameters of the edge regime. -/
private structure EPar (N a : ℕ → ℕ) (p q e ε : ℕ → ℝ) : Prop where
  hN : Tendsto N atTop atTop
  hq : ∀ n, 0 < q n
  hqp : ∀ n, q n ≤ p n
  hq2 : ∀ n, q n ^ 2 = (N n : ℕ)
  hp2 : ∀ n, p n ^ 2 = (N n + a n : ℕ)
  he : ∀ n, 0 < e n
  h3 : ∀ n, (p n * q n) ^ 2 * e n ^ 3 = (p n + q n) ^ 2
  hε : ∀ n, ε n * (p n * q n) * e n = 1
  hR : ∃ C, 0 < C ∧ ∀ n, p n ≤ C * q n

namespace EPar

variable {N a : ℕ → ℕ} {p q e ε : ℕ → ℝ} (h : EPar N a p q e ε)

include h

private theorem hp (n : ℕ) : 0 < p n := (h.hq n).trans_le (h.hqp n)

private theorem w0 (n : ℕ) : 0 < p n * q n := mul_pos (h.hp n) (h.hq n)

private theorem hε0 (n : ℕ) : 0 < ε n := by
  have h1 : 0 < p n * q n * e n := mul_pos (h.w0 n) (h.he n)
  have h2 : ε n * (p n * q n * e n) = 1 := by rw [← mul_assoc]; exact h.hε n
  exact pos_of_mul_pos_left (h2 ▸ one_pos) h1.le

private theorem qlim : Tendsto (fun n => q n ^ 2) atTop atTop := by
  simp only [h.hq2]; exact tendsto_natCast_atTop_atTop.comp h.hN

private theorem qinv : Tendsto (fun n => 4 / q n ^ 2) atTop (𝓝 0) := h.qlim.const_div_atTop 4

private theorem e_lim : Tendsto e atTop (𝓝 0) := by
  refine cube_lim (fun n =>
      (h.he n).le) (squeeze_zero (fun n => pow_nonneg (h.he n).le 3) (fun n => ?_)
    h.qinv)
  have h1 := h.h3 n
  have hq := h.hq n
  have hp := h.hp n
  have hqp := h.hqp n
  rw [le_div_iff₀ (by positivity)]
  have h2 : p n ^ 2 * (e n ^ 3 * q n ^ 2) ≤ p n ^ 2 * 4 := by
    have : (p n + q n) ^ 2 ≤ (2 * p n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

private theorem mu_ge (n : ℕ) : q n ^ 2 ≤ (p n + q n) ^ 2 :=
  pow_le_pow_left₀ (h.hq n).le (by linarith [h.hp n]) 2

private theorem w_le (n : ℕ) : p n * q n ≤ (p n + q n) ^ 2 := by nlinarith [h.hp n, h.hq n]

private theorem ratio_lim : Tendsto (fun n => ε n / e n) atTop (𝓝 0) := by
  refine cube_lim (fun n => (div_pos (h.hε0 n) (h.he n)).le) (squeeze_zero
    (fun n => pow_nonneg (div_pos (h.hε0 n) (h.he n)).le 3) (fun n => ?_) h.qinv)
  have h1 := h.h3 n
  have h2 := h.hε n
  have hq := h.hq n
  have hw := h.w0 n
  have he := h.he n
  have hμ : 0 < (p n + q n) ^ 2 := lt_of_lt_of_le (by positivity) (h.mu_ge n)
  have e1 : (ε n / e n) ^ 3 = (p n * q n) / ((p n + q n) ^ 2) ^ 2 := by
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity), ← h1]
    have : ε n ^ 3 * ((p n * q n) ^ 2 * e n ^ 3) ^ 2 =
        (ε n * (p n * q n) * e n) ^ 3 * ((p n * q n) * e n ^ 3) := by ring
    rw [this, h2]; ring
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := h.w_le n
  have h5 := h.mu_ge n
  have : p n * q n * q n ^ 2 ≤ (p n + q n) ^ 2 * (p n + q n) ^ 2 :=
    mul_le_mul h4 h5 (by positivity) hμ.le
  nlinarith [sq_nonneg ((p n + q n) ^ 2)]

private theorem eps_lim : Tendsto ε atTop (𝓝 0) := by
  have h1 := h.ratio_lim.mul h.e_lim
  rw [mul_zero] at h1
  exact h1.congr fun n => div_mul_cancel₀ _ (h.he n).ne'

private theorem inv_lim : Tendsto (fun n => 1 / ((p n + q n) ^ 2 * e n)) atTop (𝓝 0) := by
  have h0 : ∀ n, 0 < (p n + q n) ^ 2 := fun n =>
    lt_of_lt_of_le (pow_pos (h.hq n) 2) (h.mu_ge n)
  have h1 : Tendsto (fun n => ε n) atTop (𝓝 0) := h.eps_lim
  refine squeeze_zero (fun n => (one_div_pos.mpr (mul_pos (h0 n) (h.he n))).le) (fun n => ?_) h1
  have h2 := h.hε n
  have h4 : ε n = 1 / (p n * q n * e n) := by
    rw [eq_div_iff (mul_pos (h.w0 n) (h.he n)).ne']; linarith
  rw [h4]
  exact one_div_le_one_div_of_le (mul_pos (h.w0 n) (h.he n))
    (mul_le_mul_of_nonneg_right (h.w_le n) (h.he n).le)

/-- The threshold condition of the modulus bound holds eventually. -/
private theorem thr (τ : ℝ) : ∀ᶠ n in atTop, 2 * ε n * τ * (p n + q n) ^ 2 + 1 ≤
    3 / 8 * (p n + q n) ^ 2 * (q n / (p n + q n)) * e n := by
  obtain ⟨C, hC, hR⟩ := h.hR
  have h1 := (h.ratio_lim.const_mul (2 * τ)).add h.inv_lim
  rw [mul_zero, add_zero] at h1
  filter_upwards
      [h1.eventually_lt_const (show (0 : ℝ) < 3 / 8 * (1 / (C + 1)) by positivity)] with n hn
  have h0 : 0 < (p n + q n) ^ 2 := lt_of_lt_of_le (pow_pos (h.hq n) 2) (h.mu_ge n)
  have he := h.he n
  have hq := h.hq n
  have hp := h.hp n
  have h2 : 1 / (C + 1) ≤ q n / (p n + q n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hR n
    linarith
  have h4 : 2 * τ * (ε n / e n) + 1 / ((p n + q n) ^ 2 * e n) ≤ 3 / 8 * (q n / (p n + q n)) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos h0 he).le
  have e1 : (2 * τ * (ε n / e n) + 1 / ((p n + q n) ^ 2 * e n)) * ((p n + q n) ^ 2 * e n) =
      2 * ε n * τ * (p n + q n) ^ 2 + 1 := by field_simp
  rw [e1] at h5
  linarith

private theorem bN (n : ℕ) : (N n : ℝ) = (p n + q n) ^ 2 * (q n / (p n + q n)) ^ 2 := by
  have := h.hq n
  have := h.hp n
  rw [← h.hq2 n]; field_simp

private theorem aE (n : ℕ) : (a n : ℝ) = p n ^ 2 - q n ^ 2 := by
  rw [h.hq2 n, h.hp2 n]; push_cast; ring

private theorem ba (n : ℕ) : (a n : ℝ) = (p n + q n) ^ 2 * (1 - 2 * (q n / (p n + q n))) := by
  have := h.hq n
  have := h.hp n
  rw [h.aE n]; field_simp; ring

private theorem bw (n : ℕ) : p n * q n =
    (p n + q n) ^ 2 * ((q n / (p n + q n)) * (1 - q n / (p n + q n))) := by
  have := h.hq n
  have := h.hp n
  field_simp; ring

private theorem mu0 (n : ℕ) : 0 < (p n + q n) ^ 2 := lt_of_lt_of_le (pow_pos (h.hq n) 2) (h.mu_ge n)

omit h in
/-- The full contour integrand, cut off outside the period. -/
private noncomputable def ci (a k : ℕ → ℕ) (p q e ε : ℕ → ℝ) (n : ℕ) (ξ u : ℝ) : ℂ :=
  (Set.Ioc (-(Real.pi / e n)) (Real.pi / e n)).indicator (fun u =>
    hI (a n) (k n) (q n / (p n + q n)) (p n * q n * Real.exp (ε n * ξ)) (e n) u *
      (Real.exp (-(a n / 2 * (Real.exp (ε n * ξ) - 1 - ε n * ξ))) : ℂ)) u

private theorem ci_int (k : ℕ → ℕ) (n : ℕ) (ξ : ℝ) :
    ∫ u in (-(Real.pi / e n))..(Real.pi / e n),
      hI (a n) (k n) (q n / (p n + q n)) (p n * q n * Real.exp (ε n * ξ)) (e n) u *
        (Real.exp (-(a n / 2 * (Real.exp (ε n * ξ) - 1 - ε n * ξ))) : ℂ) = ∫ u,
            ci a k p q e ε n ξ u := by
  have h1 : 0 < Real.pi / e n := div_pos Real.pi_pos (h.he n)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  rfl

private theorem ci_le {k : ℕ → ℕ} (hk : ∀ n, k n ≤ N n + 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᶠ n in atTop, ∀ ξ, -τ ≤ ξ → ∀ u, ‖ci a k p q e ε n ξ u‖ ≤
      Real.exp (4 + 2 * τ) * Real.exp (-(3 / 4) * ξ) * Real.exp (-(1 / 40) * u ^ 2) := by
  filter_upwards [h.thr τ, h.e_lim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with n h1 h2 ξ hξ u
  obtain ⟨hb, hb1⟩ := b_half (h.hq n) (h.hqp n)
  unfold ci
  by_cases hu : u ∈ Set.Ioc (-(Real.pi / e n)) (Real.pi / e n)
  · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hu' : |e n * u| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (h.he n), mul_comm, ← le_div_iff₀ (h.he n)]
      exact abs_le.mpr ⟨hu.1.le, hu.2⟩
    exact hI_le hb hb1 (h.he n) h2.le hu' (h.mu0 n) (h.bN n) (h.ba n) (h.bw n) (h.h3 n) (h.hε n)
      (h.hε0 n) rfl hξ hτ h1 (hk n)
  · rw [Set.indicator_of_notMem hu, norm_zero]; positivity

omit h in
private theorem ci_meas (k : ℕ → ℕ) (n : ℕ) (ξ : ℝ) : Measurable (ci a k p q e ε n ξ) :=
  ((hI_meas _ _ _ _ _).mul_const _).indicator measurableSet_Ioc

omit h in
private theorem gint : Integrable fun u : ℝ => Real.exp (-(1 / 40) * u ^ 2) :=
  integrable_exp_neg_mul_sq (by norm_num)

private theorem ci_lim {k : ℕ → ℕ} (hk : ∀ n, k n ≤ N n + 1) (hk' : ∀ n, N n ≤ k n + 1) (z0 : ℝ) :
    Tendsto (fun r : ℕ × ℝ => ∫ u, ci a k p q e ε r.1 r.2 u) (atTop ×ˢ 𝓝 z0) (𝓝 (amom 0 1 z0)) := by
  have hf : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 z0) atTop := tendsto_fst
  have hs : Tendsto (Prod.snd : ℕ × ℝ → ℝ) (atTop ×ˢ 𝓝 z0) (𝓝 z0) := tendsto_snd
  set τ := |z0| + 1 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have e0 : amom 0 1 z0 = ∫ u, aker 1 z0 u := by
    rw [amom]; exact integral_congr_ae (ae_of_all _ fun u => by simp)
  rw [e0]
  have hz : ∀ᶠ r : ℕ × ℝ in atTop ×ˢ 𝓝 z0, -τ ≤ r.2 := by
    refine (hs.eventually_const_lt (show -τ < z0 from ?_)).mono fun _ h => h.le
    have := neg_abs_le z0; linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (4 + 2 * τ) * Real.exp (3 / 4 * τ) * Real.exp (-(1 / 40) * u ^ 2))
    (Eventually.of_forall fun r => (ci_meas k r.1 r.2).aestronglyMeasurable) ?_
    (gint.const_mul _) (ae_of_all _ fun u => ?_)
  · filter_upwards [hf.eventually (h.ci_le hk hτ0), hz] with r h1 h2
    refine ae_of_all _ fun u => (h1 r.2 h2 u).trans ?_
    have : Real.exp (-(3 / 4) * r.2) ≤ Real.exp (3 / 4 * τ) := Real.exp_le_exp.mpr (by linarith)
    gcongr
  · have h1 := hI_lim (l := atTop ×ˢ 𝓝 z0) (b := fun r : ℕ × ℝ => q r.1 / (p r.1 + q r.1))
      (e := fun r => e r.1) (μ := fun r => (p r.1 + q r.1) ^ 2) (w := fun r => p r.1 * q r.1)
      (ε := fun r => ε r.1) (ξ := fun r => r.2) (N := fun r => N r.1) (a := fun r => a r.1)
      (k := fun r => k r.1) u z0 (fun r => (b_half (h.hq r.1) (h.hqp r.1)).1)
      (fun r => (b_half (h.hq r.1) (h.hqp r.1)).2) (fun r => h.he r.1) (h.e_lim.comp hf)
      (fun r => h.mu0 r.1) (fun r => h.bN r.1) (fun r => h.ba r.1) (fun r => h.bw r.1)
      (fun r => h.h3 r.1) (fun r => h.hε r.1) (fun r => h.hε0 r.1) (h.eps_lim.comp hf) hs
      (fun r => hk r.1) (fun r => hk' r.1)
    refine h1.congr' ?_
    have h2 : Tendsto (fun r : ℕ × ℝ => e r.1 * (|u| + 1)) (atTop ×ˢ 𝓝 z0) (𝓝 0) := by
      simpa using (h.e_lim.comp hf).mul_const (|u| + 1)
    filter_upwards [h2.eventually_lt_const Real.pi_pos] with r hr
    have h4 : |u| + 1 < Real.pi / e r.1 := by
      rw [lt_div_iff₀ (h.he r.1), mul_comm]; exact hr
    have h5 : u ∈ Set.Ioc (-(Real.pi / e r.1)) (Real.pi / e r.1) :=
      ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    unfold ci
    rw [Set.indicator_of_mem h5]

/-- **Uniform Airy asymptotics at the edge.** -/
private theorem airy_edge {k : ℕ → ℕ} (hk : ∀ n, k n ≤ N n + 1) (hk' : ∀ n, N n ≤ k n + 1)
    (hC : Tendsto (fun n => Ck (a n) (k n) (p n) (q n)) atTop (𝓝 1)) (t0 : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ≥ t0, |Real.sqrt (ε n * (p n * q n)) *
      lps (a n) (Real.log ((p n + q n) ^ 2)) (ε n) (k n) z - airy z| ≤ η *
          Real.exp (-(1 / 2) * z) := by
  set A : ℕ → ℝ → ℝ := fun n z => Real.sqrt (ε n * (p n * q n)) *
      lps (a n) (Real.log ((p n + q n) ^ 2)) (ε n) (k n) z with hA
  have hrep : ∀ n z, ((A n z : ℝ) : ℂ) = ((Ck (a n) (k n) (p n) (q n) * Real.exp (ε n * z / 2) /
      (2 * Real.pi) : ℝ) : ℂ) * ∫ u, ci a k p q e ε n z u := fun n z => by
    rw [← h.ci_int]
    exact lps_hI (a n) (k n) (h.hq n) (h.hqp n) (h.he n) (h.hε0 n) (h.aE n) (h.hε n)
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- the tail
  obtain ⟨C, hC0, hCa⟩ := airy_le
  set G := ∫ u : ℝ, Real.exp (-(1 / 40) * u ^ 2)
  have hG : 0 ≤ G := integral_nonneg fun u => (Real.exp_pos _).le
  set K := 2 * (Real.exp 4 * G) with hK
  have hK0 : 0 ≤ K := by positivity
  have htail : ∀ᶠ n in atTop, ∀ z ≥ 0, |A n z| ≤ K * Real.exp (-(5 / 8) * z) := by
    filter_upwards [h.ci_le hk le_rfl, hC.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      h.eps_lim.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n h1 h2 h4 z hz
    have h5 : ‖∫ u, ci a k p q e ε n z u‖ ≤ Real.exp 4 * Real.exp (-(3 / 4) * z) * G := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (gint.const_mul _) (ae_of_all _ fun u => ?_)
      simpa using h1 z (by simpa using hz) u
    have hCk := Ck_pos (a n) (k n) (h.hp n) (h.hq n)
    have h6 : |A n z| = Ck (a n) (k n) (p n) (q n) * Real.exp (ε n * z / 2) / (2 * Real.pi) *
        ‖∫ u, ci a k p q e ε n z u‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hrep, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h7 : Ck (a n) (k n) (p n) (q n) * Real.exp (ε n * z / 2) / (2 * Real.pi) ≤
        2 * Real.exp (1 / 8 * z) := by
      refine (div_le_self (by positivity) hπ).trans ?_
      have : Real.exp (ε n * z / 2) ≤ Real.exp (1 / 8 * z) := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul h2.le this (Real.exp_pos _).le (by norm_num)
    rw [h6]
    refine (mul_le_mul h7 h5 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hK, show -(5 / 8) * z = 1 / 8 * z + -(3 / 4) * z by ring, Real.exp_add]
    ring
  -- the threshold of the tail
  have hexp : Tendsto (fun Z : ℝ => (K + C) * Real.exp (-(1 / 8) * Z)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Z : ℝ => -(1 / 8) * Z) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (K + C)
  obtain ⟨Z, hZ, hZ0⟩ := ((hexp.eventually_lt_const hη).and (eventually_ge_atTop (0 : ℝ))).exists
  -- the compact part
  have hloc : ∀ z0 : ℝ, Tendsto (fun r : ℕ × ℝ => A r.1 r.2) (atTop ×ˢ 𝓝 z0) (𝓝 (airy z0)) := by
    intro z0
    have hf : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 z0) atTop := tendsto_fst
    have hs : Tendsto (Prod.snd : ℕ × ℝ → ℝ) (atTop ×ˢ 𝓝 z0) (𝓝 z0) := tendsto_snd
    have h1 : Tendsto (fun r : ℕ × ℝ =>
        Ck (a r.1) (k r.1) (p r.1) (q r.1) * Real.exp (ε r.1 * r.2 / 2) /
        (2 * Real.pi)) (atTop ×ˢ 𝓝 z0) (𝓝 (1 * Real.exp (0 * z0 / 2) / (2 * Real.pi))) :=
      ((hC.comp hf).mul ((Real.continuous_exp.tendsto _).comp
        ((((h.eps_lim.comp hf).mul hs)).div_const 2))).div_const _
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul (h.ci_lim hk hk' z0)
    have h4 := (Complex.continuous_re.tendsto _).comp h2
    have e1 :
        ((((1 * Real.exp (0 * z0 / 2) / (2 * Real.pi) : ℝ)) : ℂ) * amom 0 1 z0).re = airy z0 := by
      rw [Complex.re_ofReal_mul, airy]; simp; ring
    rw [e1] at h4
    refine h4.congr fun r => ?_
    simp only [Function.comp]
    rw [← hrep, Complex.ofReal_re]
  have hcont : Continuous airy := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_airy x).continuousAt
  have hcomp : ∀ᶠ n in atTop, ∀ z ∈ Set.Icc t0 Z, |A n z - airy z| ≤ η * Real.exp (-(1 / 2) * Z) :=
      by
    refine isCompact_Icc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ z ∈ s,
      |A n z - airy z| ≤ η * Real.exp (-(1 / 2) * Z)) (by simp)
      (fun s t hst ht => ht.mono fun n hn z hz => hn z (hst hz))
      (fun s t hs ht => (hs.and ht).mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z)) fun z0 _ => ?_
    have h1 : Tendsto (fun r : ℕ × ℝ => |A r.1 r.2 - airy r.2|) (atTop ×ˢ 𝓝 z0) (𝓝 0) := by
      have := ((hloc z0).sub ((hcont.tendsto z0).comp tendsto_snd)).abs
      simpa using this
    have h2 := h1.eventually_lt_const (show 0 < η * Real.exp (-(1 / 2) * Z) by positivity)
    obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.mp h2
    exact ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hb, ha.mono fun n hn z hz => (hab hn hz).le⟩
  filter_upwards [htail, hcomp] with n h1 h2 z hz
  rcases le_total z Z with h4 | h4
  · refine (h2 z ⟨hz, h4⟩).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hη.le)
  · have hz0 : 0 ≤ z := hZ0.trans h4
    have h5 : |airy z| ≤ C * Real.exp (-(5 / 8) * z) := (hCa z).1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC0)
    have h6 : |A n z - airy z| ≤ (K + C) * Real.exp (-(5 / 8) * z) := by
      have := abs_sub (A n z) (airy z)
      have := h1 z hz0
      linarith
    refine h6.trans ?_
    have e1 : Real.exp (-(5 / 8) * z) = Real.exp (-(1 / 8) * z) * Real.exp (-(1 / 2) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hZ.le) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end EPar

/-- **Andréief-type identity** (one half): a determinant of integrals is an integral of a
determinant. -/
private theorem det_integral {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (f F : Fin n → ℝ → ℝ)
    (hi : ∀ i j, Integrable (fun x => f i x * F j x) μ) :
    (Matrix.of fun i j => ∫ x, f i x * F j x ∂μ).det =
      ∫ x : Fin n → ℝ, (∏ i, f i (x i)) * (Matrix.of fun i j => F j (x i)).det
        ∂(Measure.pi fun _ => μ) := by
  have h1 : ∀ x : Fin n → ℝ, (∏ i, f i (x i)) * (Matrix.of fun i j => F j (x i)).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, (f i (x i) * F (σ i) (x i)) := fun x => by
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod (f := fun i x => f i x * F (σ i) x) fun i => hi i (σ i)).const_mul _]
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun i x => f i x * F (σ i) x)]
  rfl

/-- The sign of the Vandermonde product. -/
private noncomputable def sv {n : ℕ} (z : Fin n → ℝ) : ℝ :=
    (SignType.sign (Matrix.vandermonde z).det : ℝ)

private theorem sv_mul_det {n : ℕ} (z : Fin n → ℝ) :
    sv z * (Matrix.vandermonde z).det = |(Matrix.vandermonde z).det| :=
  sign_mul_self _

private theorem vand_perm {n : ℕ} (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (z ∘ σ)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.vandermonde z).det := by
  rw [← Matrix.det_permute]
  rfl

private theorem sv_perm {n : ℕ} (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sv (z ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * sv z := by
  rw [sv, vand_perm, sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, sv]

private theorem abs_sv_le {n : ℕ} (z : Fin n → ℝ) : |sv z| ≤ 1 := by
  unfold sv
  rcases SignType.trichotomy (SignType.sign (Matrix.vandermonde z).det) with h | h | h <;> simp [h]

private theorem measurable_sv {n : ℕ} : Measurable (sv (n := n)) := by
  have h1 : Continuous fun z : Fin n → ℝ => (Matrix.vandermonde z).det := by
    simp only [Matrix.det_vandermonde]; fun_prop
  have h2 : sv (n := n) = fun z => if 0 < (Matrix.vandermonde z).det then 1 else
      if (Matrix.vandermonde z).det < 0 then -1 else 0 := by
    funext z
    rw [sv, sign_apply]
    split_ifs <;> simp
  rw [h2]
  exact Measurable.ite (measurableSet_lt measurable_const h1.measurable) measurable_const
    (Measurable.ite (measurableSet_lt h1.measurable measurable_const) measurable_const
      measurable_const)

private theorem mp_perm {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℝ => z ∘ σ) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
  convert h using 1
  ext z i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- Antisymmetrisation against the sign of the Vandermonde product. -/
private theorem anti_int {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun _ => μ)) :
    ∫ z : Fin n → ℝ, sv z * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (z ∘ σ)
        ∂(Measure.pi fun _ => μ) =
      n.factorial * ∫ z, sv z * g z ∂(Measure.pi fun _ => μ) := by
  have h0 : ∀ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hs : Integrable (fun z => sv z * g z) (Measure.pi fun _ : Fin n => μ) :=
    hg.bdd_mul (c := 1) measurable_sv.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using abs_sv_le z)
  have h1 : ∀ z : Fin n → ℝ, sv z * ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (z ∘ σ) =
        ∑ σ : Equiv.Perm (Fin n), sv (z ∘ σ) * g (z ∘ σ) := fun z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [sv_perm]; ring
  have h4 : ∀ σ : Equiv.Perm (Fin n), Integrable (fun z : Fin n → ℝ => sv (z ∘ σ) * g (z ∘ σ))
      (Measure.pi fun _ => μ) := fun σ => (mp_perm μ σ).integrable_comp_of_integrable hs
  rw [integral_congr_ae (ae_of_all _ h1), integral_finsetSum _ fun σ _ => h4 σ]
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∫ z : Fin n → ℝ, sv (z ∘ σ) * g (z ∘ σ)
      ∂(Measure.pi fun _ => μ) = ∫ z, sv z * g z ∂(Measure.pi fun _ => μ) := fun σ => by
    have h3 := (mp_perm μ σ)
    have h5 := integral_map (μ := Measure.pi fun _ : Fin n => μ) h3.measurable.aemeasurable
      (f := fun w => sv w * g w) (by rw [h3.map_eq]; exact hs.aestronglyMeasurable)
    rw [h3.map_eq] at h5
    exact h5.symm
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- The de Bruijn form of the `β = 1` partition function. -/
private theorem abs_vand_int {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) :
    ∫ z : Fin n → ℝ, |(Matrix.vandermonde z).det| ∂(Measure.pi fun _ => μ) =
      n.factorial * ∫ z : Fin n → ℝ, sv z * ∏ i, z i ^ (i : ℕ) ∂(Measure.pi fun _ => μ) := by
  rw [← anti_int μ (g := fun z => ∏ i, z i ^ (i : ℕ))
    (Integrable.fintype_prod (f := fun (i : Fin n) x => x ^ (i : ℕ)) fun i => hi i)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← sv_mul_det, Matrix.det_apply']
  rfl

/-- Loop equations for a family of mixed moments of power sums. -/
private def IsLoop (n : ℝ) (E : ∀ d : ℕ, (Fin d → ℕ) → ℝ) : Prop :=
  ∀ (j d : ℕ) (κ : Fin d → ℕ), E (d + 1) (Fin.cons (j + 1) κ) =
    (n + j) * E (d + 1) (Fin.cons j κ) +
      ∑ l ∈ Finset.range j, E (d + 2) (Fin.cons l (Fin.cons (j - l) κ)) +
      ∑ i, 2 * (κ i : ℝ) * E d (Function.update κ i (κ i + j))

private theorem sum_upd {d : ℕ} (κ : Fin d → ℕ) (i : Fin d) (b : ℕ) :
    ∑ x, Function.update κ i b x + κ i = ∑ x, κ x + b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ κ (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
  ring

/-- Loop equations determine the moments up to the total mass. -/
private theorem loop_unique {n m c : ℝ} (hm : m ≠ 0) {E E' : ∀ d : ℕ, (Fin d → ℕ) → ℝ}
    (h : IsLoop n E) (h' : IsLoop n E')
    (z : ∀ d (κ : Fin d → ℕ), (∀ i, κ i = 0) → E d κ = c * E' d κ)
    (r : ∀ d (κ : Fin d → ℕ) i, m * E d κ = E (d + 1) (Fin.cons (κ i) (Function.update κ i 0)))
    (r' : ∀ d (κ : Fin d → ℕ) i, m * E' d κ = E' (d + 1) (Fin.cons (κ i) (Function.update κ i 0)))
    (N : ℕ) : ∀ d (κ : Fin d → ℕ), ∑ i, κ i = N → E d κ = c * E' d κ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d κ hκ
    by_cases h0 : ∀ i, κ i = 0
    · exact z d κ h0
    push Not at h0
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hs := sum_upd κ i 0
    set κ' := Function.update κ i 0 with hκ'
    refine mul_left_cancel₀ hm ?_
    rw [r d κ i, mul_left_comm, r' d κ i, ← hκ', hj, Nat.succ_eq_add_one, h j d κ', h' j d κ']
    rw [ih (j + ∑ x, κ' x) (by omega) _ (Fin.cons j κ') (by simp [Fin.sum_univ_succ])]
    rw [Finset.sum_congr rfl fun l hl => ih (j + ∑ x, κ' x) (by omega) _
      (Fin.cons l (Fin.cons (j - l) κ')) (by
        have := Finset.mem_range.mp hl
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        omega)]
    rw [Finset.sum_congr rfl fun x _ => congrArg (2 * (κ' x : ℝ) * ·)
      (ih (∑ x, κ' x + j) (by omega) _ (Function.update κ' x (κ' x + j)) (by
        have := sum_upd κ' x (κ' x + j)
        omega))]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      ring
    · exact Finset.sum_congr rfl fun x _ => by ring

/-- Leibniz rule for finite products. -/
private theorem dprod {R ι : Type*} [CommRing R] [Algebra ℝ R] [DecidableEq ι] (D :
    Derivation ℝ R R)
    (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Leibniz rule for products of power sums whose derivatives raise the index. -/
private theorem dQ {R : Type*} [CommRing R] [Algebra ℝ R] (D : Derivation ℝ R R) (p : ℕ → R) (j : ℕ)
    (hp : ∀ r, D (p r) = (r : R) * p (r + j)) {d : ℕ} (κ : Fin d → ℕ) :
    D (∏ i, p (κ i)) = ∑ i, (κ i : R) * ∏ x, p (Function.update κ i (κ i + j) x) := by
  rw [dprod]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∏ x ∈ Finset.univ.erase i, p (Function.update κ i (κ i + j) x) =
      ∏ x ∈ Finset.univ.erase i, p (κ x) := Finset.prod_congr rfl fun x hx => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, e]
  ring

open MvPolynomial in
/-- Polynomials are integrable against products of measures with all moments. -/
private theorem poly_int {ι : Type*} [Fintype ι] {ν : Measure ℝ} [SigmaFinite ν]
    (h : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν) (F : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => eval x F) (Measure.pi fun _ => ν) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    have e : (fun x : ι → ℝ => eval x (monomial u a)) = fun x => a * ∏ i, x i ^ u i := by
      funext x
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rw [e]
    exact (Integrable.fintype_prod fun i => h (u i)).const_mul a
  | add p q hp hq => simp only [map_add]; exact hp.add hq

private theorem gauss_pow_int (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow
    (p := k) h.ne'
  refine h1.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

private theorem gauss_pow_rec (k : ℕ) : ∫ x : ℝ, x ^ (k + 1) ∂gaussianReal 0 1 =
    k * ∫ x : ℝ, x ^ (k - 1) ∂gaussianReal 0 1 := by
  have h := (integrable_and_integral_sub_mul_gaussianReal 0 1 (g := fun x => x ^ k)
    (g' := fun x => k * x ^ (k - 1)) (fun x => hasDerivAt_pow k x)
    ((gauss_pow_int _).const_mul _)).2
  rw [integral_const_mul] at h
  simp only [sub_zero, NNReal.coe_one, one_mul] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

section Gauss
open MvPolynomial

/-- Gaussian expectation of a polynomial. -/
private noncomputable def gE {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℝ) : ℝ :=
  ∫ x, eval x F ∂(Measure.pi fun _ : ι => gaussianReal 0 1)

variable {ι : Type*} [Fintype ι]

private theorem gE_add (F G : MvPolynomial ι ℝ) : gE (F + G) = gE F + gE G := by
  simp only [gE, map_add]
  exact integral_add (poly_int gauss_pow_int F) (poly_int gauss_pow_int G)

private theorem gE_smul (c : ℝ) (F : MvPolynomial ι ℝ) : gE (C c * F) = c * gE F := by
  simp only [gE, map_mul, eval_C, integral_const_mul]

private theorem gE_sum {α : Type*} (s : Finset α) (F : α → MvPolynomial ι ℝ) :
    gE (∑ a ∈ s, F a) = ∑ a ∈ s, gE (F a) := by
  simp only [gE, map_sum]
  exact integral_finsetSum _ fun a _ => poly_int gauss_pow_int (F a)

private theorem gE_mono (u : ι →₀ ℕ) (a : ℝ) :
    gE (monomial u a) = a * ∏ i, ∫ t : ℝ, t ^ u i ∂gaussianReal 0 1 := by
  simp only [gE, eval_monomial]
  rw [integral_const_mul]
  simp_rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ u i)]

/-- Gaussian integration by parts for polynomials. -/
private theorem gE_stein (e : ι) (F : MvPolynomial ι ℝ) : gE (X e * F) = gE (pderiv e F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    have p1 : ∀ w : ι →₀ ℕ, ∏ i, ∫ t : ℝ, t ^ w i ∂gaussianReal 0 1 =
        (∫ t : ℝ, t ^ w e ∂gaussianReal 0 1) *
          ∏ i ∈ Finset.univ.erase e, ∫ t : ℝ, t ^ w i ∂gaussianReal 0 1 := fun w =>
      (Finset.mul_prod_erase _ _ (Finset.mem_univ e)).symm
    rw [X, monomial_mul_monomial, pderiv_monomial, gE_mono, gE_mono, one_mul,
        p1 (Finsupp.single e 1 + u),
      p1 (u - Finsupp.single e 1)]
    have h1 : ∀ i ∈ Finset.univ.erase e,
        (∫ t : ℝ, t ^ (Finsupp.single e 1 + u : ι →₀ ℕ) i ∂gaussianReal 0 1) =
        ∫ t : ℝ, t ^ (u - Finsupp.single e 1 : ι →₀ ℕ) i ∂gaussianReal 0 1 := fun i hi => by
      have := Finset.ne_of_mem_erase hi
      simp [this.symm]
    rw [Finset.prod_congr rfl h1]
    have h2 : (Finsupp.single e 1 + u : ι →₀ ℕ) e = u e + 1 := by simp [add_comm]
    have h3 : (u - Finsupp.single e 1 : ι →₀ ℕ) e = u e - 1 := by simp
    rw [h2, h3, gauss_pow_rec]
    ring
  | add p q hp hq => rw [mul_add, gE_add, hp, hq, map_add, gE_add]

end Gauss

section GMat
open MvPolynomial Matrix
variable {m n : ℕ}

/-- The generic matrix. -/
private noncomputable def XM (m n : ℕ) : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) ℝ) :=
  Matrix.of fun i j => X (i, j)

/-- The generic Gram matrix. -/
private noncomputable def SM (m n : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin n) ℝ) :=
  XM m n * (XM m n)ᵀ

private theorem DX (i a : Fin m) (j b : Fin n) : pderiv (i, j) (XM m n a b) =
    if a = i then (if b = j then 1 else 0) else 0 := by
  rw [XM, Matrix.of_apply, pderiv_X, Pi.single_apply, ← ite_and]
  simp only [Prod.mk.injEq]

private theorem DS (i a b : Fin m) (j : Fin n) : pderiv (i, j) (SM m n a b) =
    (if a = i then XM m n b j else 0) + if b = i then XM m n a j else 0 := by
  rw [SM, Matrix.mul_apply, map_sum]
  simp only [Matrix.transpose_apply, Derivation.leibniz, DX, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem DSk (k : ℕ) (i a b : Fin m) (j : Fin n) : pderiv (i, j) ((SM m n ^ k) a b) =
    ∑ l ∈ Finset.range k, ((SM m n ^ l) a i * ((XM m n)ᵀ * SM m n ^ (k - 1 - l)) j b +
      (SM m n ^ l * XM m n) a j * (SM m n ^ (k - 1 - l)) i b) := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    have h0 : pderiv (i, j) ((SM m n ^ (k + 1)) a b) = ∑ c,
        SM m n c b * pderiv (i, j) ((SM m n ^ k) a c) +
        ∑ c, (SM m n ^ k) a c * pderiv (i, j) (SM m n c b) := by
      rw [pow_succ, Matrix.mul_apply, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
    rw [h0, Finset.sum_range_succ]
    have e : ∀ l ∈ Finset.range k, SM m n ^ (k + 1 - 1 - l) = SM m n ^ (k - 1 - l) * SM m n := by
      intro l hl
      have := Finset.mem_range.mp hl
      rw [← pow_succ]; congr 1; omega
    congr 1
    · have h1 :
          ∀ l ∈ Finset.range k, ((SM m n ^ l) a i * ((XM m n)ᵀ * SM m n ^ (k + 1 - 1 - l)) j b +
          (SM m n ^ l * XM m n) a j * (SM m n ^ (k + 1 - 1 - l)) i b) =
          ∑ c, SM m n c b * ((SM m n ^ l) a i * ((XM m n)ᵀ * SM m n ^ (k - 1 - l)) j c +
          (SM m n ^ l * XM m n) a j * (SM m n ^ (k - 1 - l)) i c) := fun l hl => by
        rw [e l hl, ← Matrix.mul_assoc, Matrix.mul_apply (M := (XM m n)ᵀ * SM m n ^ (k - 1 - l)),
          Matrix.mul_apply (M := SM m n ^ (k - 1 - l)), Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ih]
    · rw [show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.mul_one, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.mul_apply (M := SM m n ^ k)]
      simp only [DS, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp
      · by_cases h : b = i
        · subst h; simp
        · simp [h, Ne.symm h]

/-- Power sums of the generic Gram matrix. -/
private noncomputable def pM (m n r : ℕ) : MvPolynomial (Fin m × Fin n) ℝ :=
    Matrix.trace (SM m n ^ r)

private theorem SM_symm (k : ℕ) (a b : Fin m) : (SM m n ^ k) a b = (SM m n ^ k) b a := by
  have h : (SM m n ^ k)ᵀ = SM m n ^ k := by
    rw [Matrix.transpose_pow]; congr 1; simp [SM, Matrix.transpose_mul]
  exact congrFun (congrFun h b) a

private theorem SX_tr (a b : ℕ) : ∑ i, ∑ j, (SM m n ^ a * XM m n) i j * (SM m n ^ b * XM m n) i j =
    pM m n (a + b + 1) := by
  have h : SM m n ^ (a + b + 1) = (SM m n ^ a * XM m n) * (SM m n ^ b * XM m n)ᵀ := by
    have hb : (SM m n ^ b)ᵀ = SM m n ^ b := Matrix.ext fun x y => SM_symm b y x
    rw [Matrix.transpose_mul, hb, Matrix.mul_assoc, ← Matrix.mul_assoc (XM m n), ← SM,
      ← pow_succ', ← pow_add]; congr 1
  rw [pM, h, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply (N := (SM m n ^ b * XM m n)ᵀ),
      Matrix.transpose_apply]

private theorem DpM (r : ℕ) (i : Fin m) (j : Fin n) : pderiv (i, j) (pM m n r) =
    2 * r * (SM m n ^ (r - 1) * XM m n) i j := by
  rw [pM, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, DSk]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l hl => ?_, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_comm (2 : MvPolynomial (Fin m × Fin n) ℝ), mul_assoc]
  have hl' := Finset.mem_range.mp hl
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  · rw [Finset.sum_congr rfl fun x _ =>
        mul_comm _ _, ← Matrix.mul_apply, Matrix.mul_assoc, ← pow_add,
      show r - 1 - l + l = r - 1 by omega]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.transpose_apply, SM_symm, mul_comm]
  · rw [Finset.sum_congr rfl fun x _ =>
        mul_comm _ _, ← Matrix.mul_apply, ← Matrix.mul_assoc, ← pow_add,
      show r - 1 - l + l = r - 1 by omega]

private theorem DSX (k : ℕ) : ∑ i, ∑ j, pderiv (i, j) ((SM m n ^ k * XM m n) i j) =
    ((n : MvPolynomial (Fin m × Fin n) ℝ) + k) * pM m n k +
      ∑ l ∈ Finset.range k, pM m n l * pM m n (k - l) := by
  have h1 : ∀ i j, pderiv (i, j) ((SM m n ^ k * XM m n) i j) = (SM m n ^ k) i i +
      ∑ l ∈ Finset.range k, ((SM m n ^ l) i i * ((XM m n)ᵀ * SM m n ^ (k - 1 - l) * XM m n) j j +
        (SM m n ^ l * XM m n) i j * (SM m n ^ (k - 1 - l) * XM m n) i j) := fun i j => by
    rw [Matrix.mul_apply, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, DX, DSk]
    congr 1
    · simp
    · have h2 : ∀ c, XM m n c j * (∑ l ∈ Finset.range k, (SM m n ^ l) i i *
          ((XM m n)ᵀ * SM m n ^ (k - 1 - l)) j c + ∑ l ∈ Finset.range k, (SM m n ^ l * XM m n) i j *
          (SM m n ^ (k - 1 - l)) i c) = ∑ l ∈ Finset.range k, ((SM m n ^ l) i i *
          (((XM m n)ᵀ * SM m n ^ (k - 1 - l)) j c * XM m n c j) + (SM m n ^ l * XM m n) i j *
          ((SM m n ^ (k - 1 - l)) i c * XM m n c j)) := fun c => by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.mul_apply,
        ← Matrix.mul_apply]
  simp only [h1, Finset.sum_add_distrib]
  have h3 : ∀ l ∈ Finset.range k, ∑ i, ∑ j, ((SM m n ^ l) i i *
      ((XM m n)ᵀ * SM m n ^ (k - 1 - l) * XM m n) j j) = pM m n l * pM m n (k - l) := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    rw [← Finset.sum_mul_sum]
    congr 1
    change Matrix.trace ((XM m n)ᵀ * SM m n ^ (k - 1 - l) * XM m n) = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SM, ← pow_succ', pM]
    congr 2; omega
  have h4 : ∀ l ∈ Finset.range k, ∑ i, ∑ j, (SM m n ^ l * XM m n) i j *
      (SM m n ^ (k - 1 - l) * XM m n) i j = pM m n k := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    rw [SX_tr]; congr 1; omega
  have sw : ∀ f : Fin m → Fin n → ℕ → MvPolynomial (Fin m × Fin n) ℝ,
      ∑ i, ∑ j, ∑ l ∈ Finset.range k, f i j l = ∑ l ∈ Finset.range k, ∑ i, ∑ j, f i j l := fun f =>
          by
    rw [Finset.sum_comm' (s := Finset.range k) (t := fun _ => Finset.univ)
      (t' := Finset.univ) (s' := fun _ => Finset.range k) (by simp)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [sw, sw, Finset.sum_congr rfl h3, Finset.sum_congr rfl h4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  change (n : MvPolynomial (Fin m × Fin n) ℝ) * pM m n k + _ = _
  ring

/-- **Loop equations for the Gaussian Gram matrix.** -/
private theorem gauss_loop (m n : ℕ) : IsLoop n fun d κ => gE (∏ i : Fin d, pM m n (κ i)) := by
  intro k d κ
  set Q := ∏ i, pM m n (κ i) with hQ
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hQ]
  have h1 : pM m n (k + 1) * Q = ∑ i, ∑ j, X (i, j) * ((SM m n ^ k * XM m n) i j * Q) := by
    have := SX_tr (m := m) (n := n) 0 k
    rw [zero_add, pow_zero, Matrix.one_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]; rfl
  have h2 : ∑ i, ∑ j, pderiv (i, j) ((SM m n ^ k * XM m n) i j * Q) =
      C ((n : ℝ) + k) * (pM m n k * Q) + ∑ l ∈ Finset.range k, pM m n l * (pM m n (k - l) * Q) +
      ∑ i, C (2 * (κ i : ℝ)) * ∏ x, pM m n (Function.update κ i (κ i + k) x) := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · simp only [← Finset.mul_sum]
      rw [DSX, mul_add, Finset.mul_sum]
      congr 1
      · simp only [map_add, map_natCast]; ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    · have h3 : ∀ i j, (SM m n ^ k * XM m n) i j * pderiv (i, j) Q = ∑ a, C (2 * (κ a : ℝ)) *
          ((∏ x ∈ Finset.univ.erase a, pM m n (κ x)) *
            ((SM m n ^ (κ a - 1) * XM m n) i j * (SM m n ^ k * XM m n) i j)) := fun i j => by
        rw [hQ, dprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [DpM]; simp only [map_mul, map_natCast, map_ofNat]; ring
      simp only [h3]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← Finset.mul_sum]
      rw [SX_tr]
      by_cases h0 : κ a = 0
      · simp [h0]
      congr 1
      have h5 : ∏ x ∈ Finset.univ.erase a, pM m n (Function.update κ a (κ a + k) x) =
          ∏ x ∈ Finset.univ.erase a, pM m n (κ x) := Finset.prod_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [← Finset.mul_prod_erase _ (fun x => pM m n (Function.update κ a (κ a + k) x))
        (Finset.mem_univ a), Function.update_self, h5, mul_comm]
      congr 2; omega
  rw [h1, gE_sum]
  simp only [gE_sum, gE_stein]
  simp only [← gE_sum]
  rw [h2, gE_add, gE_add, gE_smul, gE_sum, gE_sum]
  simp only [gE_smul]

end GMat

/-- The one-dimensional weight. -/
private noncomputable def we (b : ℕ) : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity
  fun x => ENNReal.ofReal (x ^ b * Real.exp (-x / 2))

private theorem we_int (b : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂we b = ∫ x in Set.Ioi 0, x ^ b * Real.exp (-x / 2) * f x := by
  rw [we, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private theorem poly_exp_int (P : Polynomial ℝ) (g : ℝ → ℝ) (hg : Measurable g) (h1 :
    ∀ x, |g x| ≤ 1) :
    IntegrableOn (fun x => Real.exp (-x / 2) * (g x * P.eval x)) (Set.Ioi 0) := by
  obtain ⟨C, hC, h⟩ := poly_le P
  have h2 : IntegrableOn (fun x => C * Real.exp (-(1 / 4) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C
  refine h2.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
      ?_))
  have hx' : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-x / 2) * (|g x| * |P.eval x|) ≤ Real.exp (-x / 2) *
      (1 * (C * Real.exp (x / 4))) := by
        have := h x hx'.le
        have := h1 x
        gcongr
    _ = _ := by rw [one_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem we_poly_int (b : ℕ) (P : Polynomial ℝ) : Integrable (fun x => P.eval x) (we b) := by
  rw [we, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  have h := poly_exp_int (Polynomial.X ^ b * P) (fun _ => 1) (by fun_prop) (by simp)
  refine h.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
  have hx' : (0 : ℝ) < x := hx
  beta_reduce
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem we_pow_int (b k : ℕ) : Integrable (fun x : ℝ => x ^ k) (we b) := by
  simpa using we_poly_int b (Polynomial.X ^ k)

private instance instFinWe (b : ℕ) : IsFiniteMeasure (we b) := by
  have h := we_pow_int b 0
  simp only [pow_zero] at h
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h

private instance instNullWe (b : ℕ) : NullSingletonClass (we b) := ⟨fun x =>
  withDensity_absolutelyContinuous _ _ (le_antisymm ((Measure.restrict_apply_le _ _).trans
    (by simp)) bot_le)⟩

private theorem poly_exp_lim (P : Polynomial ℝ) :
    Tendsto (fun x => Real.exp (-x / 2) * P.eval x) atTop (𝓝 0) := by
  have h := (P.comp (Polynomial.C 2 * Polynomial.X)).tendsto_div_exp_atTop.comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  refine h.congr fun x => ?_
  simp only [Function.comp, id, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [neg_div, Real.exp_neg, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  ring

/-- Integration by parts against the sign of a polynomial. -/
private theorem ibp_sgn (b : ℕ) (U V : Polynomial ℝ) :
    ∫ x, (SignType.sign (V.eval x) :
        ℝ) * (2 * (Polynomial.derivative (Polynomial.X * U * V)).eval x +
      2 * b * (U * V).eval x - (Polynomial.X * U * V).eval x) ∂we b = 0 := by
  by_cases hV : V = 0
  · simp [hV]
  set P : Polynomial ℝ := Polynomial.X ^ (b + 1) * U with hP
  set G : Polynomial ℝ := 2 * Polynomial.derivative (P * V) - P * V with hG
  set f : ℝ → ℝ := fun x => 2 * (Real.exp (-x / 2) * (P.eval x * |V.eval x|)) with hf
  set f' : ℝ → ℝ := fun x =>
      Real.exp (-x / 2) * ((SignType.sign (V.eval x) : ℝ) * G.eval x) with hf'
  have hs : Measurable fun x => (SignType.sign (V.eval x) : ℝ) := by
    have h0 : (fun x => (SignType.sign (V.eval x) : ℝ)) = fun x => if 0 < V.eval x then 1 else
        if V.eval x < 0 then -1 else 0 := by
      funext x
      rw [sign_apply]
      split_ifs <;> simp
    rw [h0]
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
        measurable_const)
  have hs1 : ∀ x, |(SignType.sign (V.eval x) : ℝ)| ≤ 1 := fun x => by
    rcases SignType.sign (V.eval x) with _ | _ | _ <;> simp
  have h1 := poly_exp_int G _ hs hs1
  have hd : ∀ x, V.eval x ≠ 0 → HasDerivAt f (f' x) x := fun x hx => by
    have e1 : HasDerivAt (fun y => Real.exp (-y / 2)) (Real.exp (-x / 2) * (-1 / 2)) x :=
      (((hasDerivAt_id x).neg).div_const 2).exp
    have e2 := (P * V).hasDerivAt x
    have e3 := ((e1.mul e2).const_mul (2 * (SignType.sign (V.eval x) : ℝ)))
    have e4 : f =ᶠ[𝓝 x] fun y => 2 * (SignType.sign (V.eval x) : ℝ) *
        (Real.exp (-y / 2) * (P * V).eval y) := by
      rcases lt_or_gt_of_ne hx with h | h
      · filter_upwards [(isOpen_lt V.continuous continuous_const).mem_nhds h] with y (hy :
            V.eval y < 0)
        rw [hf]; simp only [Polynomial.eval_mul]
        rw [abs_of_neg hy, sign_neg h]; simp
      · filter_upwards [(isOpen_lt continuous_const V.continuous).mem_nhds h] with y (hy :
            0 < V.eval y)
        rw [hf]; simp only [Polynomial.eval_mul]
        rw [abs_of_pos hy, sign_pos h]; simp
    refine (e3.congr_of_eventuallyEq e4).congr_deriv ?_
    simp only [hf', hG, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat]
    ring
  have h2 : ∀ T : ℝ, 0 ≤ T → ∫ x in (0 : ℝ)..T, f' x = f T - f 0 := fun T hT => by
    refine integral_eq_of_hasDerivAt_off_countable_of_le f f' hT (s := (V.roots.toFinset : Set ℝ))
      (Finset.countable_toSet _) (by fun_prop) (fun x hx => hd x fun h0 => hx.2 ?_) ?_
    · simpa [hV] using h0
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact h1.mono_set Set.Ioc_subset_Ioi_self
  have h3 := intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id
  have h4 : Tendsto f atTop (𝓝 0) := by
    have := ((poly_exp_lim (P * V)).abs.const_mul 2)
    rw [abs_zero, mul_zero] at this
    refine squeeze_zero_norm (fun x => ?_) this
    simp only [hf, Polynomial.eval_mul, Real.norm_eq_abs, abs_mul, abs_abs]
    rw [abs_two]
  have f0 : f 0 = 0 := by simp [hf, hP]
  have h5 : Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, f' x) atTop (𝓝 0) := by
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [h2 T hT, f0, sub_zero]
  have h6 := tendsto_nhds_unique h3 h5
  rw [we_int]
  refine Eq.trans ?_ h6
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [hG, hP, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
    Nat.add_sub_cancel, Polynomial.eval_natCast, map_natCast]
  push_cast
  ring

section Vand
open MvPolynomial

/-- The Vandermonde polynomial. -/
private noncomputable def VP (m : ℕ) : MvPolynomial (Fin m) ℝ :=
    ∏ i, ∏ j ∈ Finset.Ioi i, (X j - X i)

private theorem eval_VP {m : ℕ} (x : Fin m → ℝ) : eval x (VP m) = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, VP]
  simp only [map_prod, map_sub, eval_X]

/-- Expectation against the sign of the Vandermonde product. -/
private noncomputable def sE (b : ℕ) {m : ℕ} (F : MvPolynomial (Fin m) ℝ) : ℝ :=
  ∫ x, sv x * eval x F ∂(Measure.pi fun _ => we b)

private theorem sv_int (b : ℕ) {m : ℕ} (F : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x : Fin m → ℝ => sv x * eval x F) (Measure.pi fun _ => we b) :=
  (poly_int (we_pow_int b) F).bdd_mul (c := 1) measurable_sv.aestronglyMeasurable
    (ae_of_all _ fun x => abs_sv_le x)

private theorem sE_add (b : ℕ) {m : ℕ} (F G : MvPolynomial (Fin m) ℝ) :
    sE b (F + G) = sE b F + sE b G := by
  simp only [sE, map_add, mul_add]
  exact integral_add (sv_int b F) (sv_int b G)

private theorem sE_smul (b : ℕ) {m : ℕ} (c : ℝ) (F : MvPolynomial (Fin m) ℝ) :
    sE b (C c * F) = c * sE b F := by
  simp only [sE, map_mul, eval_C, mul_left_comm _ c, integral_const_mul]

private theorem sE_sum (b : ℕ) {m : ℕ} {α : Type*} (s : Finset α) (F : α → MvPolynomial (Fin m) ℝ) :
    sE b (∑ a ∈ s, F a) = ∑ a ∈ s, sE b (F a) := by
  simp only [sE, map_sum, Finset.mul_sum]
  exact integral_finsetSum _ fun a _ => sv_int b (F a)

/-- Specialisation of all variables but one. -/
private noncomputable def spz {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval (i.insertNth Polynomial.X fun j => Polynomial.C (y j))

private theorem spz_eval {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ)
    (F : MvPolynomial (Fin (m + 1)) ℝ) :
    (spz i y F).eval t = eval (i.insertNth t y : Fin (m + 1) → ℝ) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [spz]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    congr 1
    rw [spz, aeval_X]
    refine Fin.succAboveCases i ?_ (fun l => ?_) j <;> simp

private theorem spz_der {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) (F :
    MvPolynomial (Fin (m + 1)) ℝ) :
    spz i y (pderiv i F) = Polynomial.derivative (spz i y F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [spz]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, hp]
    congr 2
    rw [spz, aeval_X, pderiv_X]
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp
    · rw [Pi.single_eq_of_ne (Fin.succAbove_ne i l)]; simp

/-- Integration by parts in one coordinate. -/
private theorem sE_ibp (b : ℕ) {m : ℕ} (i : Fin m) (H : MvPolynomial (Fin m) ℝ) :
    sE b (2 * pderiv i (X i * H * VP m) + 2 * C (b : ℝ) * (H * VP m) - X i * H * VP m) = 0 := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => we b) i).symm
    have hi := sv_int b (2 * pderiv i (X i * H * VP (m + 1)) + 2 * C (b : ℝ) * (H * VP (m + 1)) -
      X i * H * VP (m + 1))
    have hi' : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        sv ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p) *
          eval ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p)
            (2 * pderiv i (X i * H * VP (m + 1)) + 2 * C (b : ℝ) * (H * VP (m + 1)) -
              X i * H * VP (m + 1))) ((we b).prod (Measure.pi fun _ => we b)) :=
      hmp.integrable_comp_of_integrable hi
    rw [sE, ← hmp.integral_comp', integral_prod_symm _ hi']
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (ibp_sgn b (spz i y H)
      (spz i y (VP (m + 1))))
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) =
      (i.insertNth t y : Fin (m + 1) → ℝ) := rfl
    simp only [e]
    rw [sv, ← eval_VP, spz_eval]
    congr 1
    have hX : (Polynomial.X : Polynomial ℝ) = spz i y (X i) := by simp [spz]
    rw [hX, ← map_mul, ← map_mul, ← spz_der, ← map_mul, spz_eval, spz_eval, spz_eval]
    simp only [map_sub, map_add, map_mul, eval_C, map_ofNat]

/-- The radial-type derivation. -/
private noncomputable def Dk (m k : ℕ) :
    Derivation ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial (Fin m) ℝ) :=
  ∑ i, (X i ^ (k + 1) : MvPolynomial (Fin m) ℝ) • pderiv i

private theorem der_sum {m : ℕ} (s : Finset (Fin m))
    (D : Fin m → Derivation ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial (Fin m) ℝ))
    (F : MvPolynomial (Fin m) ℝ) : (∑ i ∈ s, D i) F = ∑ i ∈ s, D i F := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private theorem Dk_apply {m : ℕ} (k : ℕ) (F : MvPolynomial (Fin m) ℝ) :
    Dk m k F = ∑ i, X i ^ (k + 1) * pderiv i F := by
  rw [Dk, der_sum]
  rfl

private theorem Dk_X {m : ℕ} (k : ℕ) (a : Fin m) : Dk m k (X a) = X a ^ (k + 1) := by
  rw [Dk_apply]
  simp [pderiv_X, Pi.single_apply]

/-- Power sums of the variables. -/
private noncomputable def pX (m r : ℕ) : MvPolynomial (Fin m) ℝ := ∑ a, X a ^ r

private theorem Dk_pX {m : ℕ} (k r : ℕ) :
    Dk m k (pX m r) = (r : MvPolynomial (Fin m) ℝ) * pX m (r + k) := by
  rw [pX, map_sum, pX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.leibniz_pow, Dk_X, nsmul_eq_mul, smul_eq_mul]
  cases r with
  | zero => simp
  | succ r => rw [Nat.add_sub_cancel, ← pow_add]; congr 2; ring

private theorem Dk_VP {m : ℕ} (k : ℕ) : 2 * Dk m k (VP m) =
    VP m * ∑ l ∈ Finset.range (k + 1), (pX m l * pX m (k - l) - pX m k) := by
  have h1 : ∀ i j : Fin m, Dk m k (X j - X i) = (X j - X i) *
      ∑ l ∈ Finset.range (k + 1), X j ^ l * X i ^ (k - l) := fun i j => by
    rw [map_sub, Dk_X, Dk_X, mul_comm,
        ← (Commute.all (X j) (X i : MvPolynomial (Fin m) ℝ)).geom_sum₂_mul]
    rfl
  have h2 : ∀ i :
      Fin m, Dk m k (∏ j ∈ Finset.Ioi i, (X j - X i)) = (∏ j ∈ Finset.Ioi i, (X j - X i)) *
      ∑ j ∈ Finset.Ioi i, ∑ l ∈ Finset.range (k + 1), X j ^ l * X i ^ (k - l) := fun i => by
    rw [dprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h1, ← mul_assoc, Finset.prod_erase_mul _ _ hj]
  have h3 : Dk m k (VP m) = VP m *
      ∑ i, ∑ j ∈ Finset.Ioi i, ∑ l ∈ Finset.range (k + 1), X j ^ l * X i ^ (k - l) := by
    rw [VP, dprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h2, ← mul_assoc, Finset.prod_erase_mul _ _ hi]
  rw [h3, mul_left_comm]
  congr 1
  have h4 : ∀ i j : Fin m, ∑ l ∈ Finset.range (k + 1),
      (X j ^ l * X i ^ (k - l) : MvPolynomial (Fin m) ℝ) =
      ∑ l ∈ Finset.range (k + 1), X i ^ l * X j ^ (k - l) := fun i j => by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega, mul_comm]
  have h5 := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun i j : Fin m =>
    ∑ l ∈ Finset.range (k + 1), (X j ^ l * X i ^ (k - l) : MvPolynomial (Fin m) ℝ))
  have h6 : (2 : MvPolynomial (Fin m) ℝ) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑ l ∈ Finset.range (k + 1),
      X j ^ l * X i ^ (k - l) = ∑ i : Fin m, ∑ j ∈ {i}ᶜ, ∑ l ∈ Finset.range (k + 1),
        (X i ^ l * X j ^ (k - l) : MvPolynomial (Fin m) ℝ) := by
    rw [← h5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [two_mul]
    congr 1
    exact h4 i j
  rw [h6]
  have h7 : ∀ i : Fin m, ∑ j ∈ {i}ᶜ, ∑ l ∈ Finset.range (k + 1),
        (X i ^ l * X j ^ (k - l) : MvPolynomial (Fin m) ℝ) = (∑ j, ∑ l ∈ Finset.range (k + 1),
        (X i ^ l * X j ^ (k - l) : MvPolynomial (Fin m) ℝ)) -
          ((k : MvPolynomial (Fin m) ℝ) + 1) * X i ^ k := fun i => by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_sum_compl {i} fun j => ∑ l ∈ Finset.range (k + 1),
      (X i ^ l * X j ^ (k - l) : MvPolynomial (Fin m) ℝ), Finset.sum_singleton, add_comm]
    congr 1
    have h8 : ∀ l ∈ Finset.range (k + 1), (X i ^ l * X i ^ (k - l) : MvPolynomial (Fin m) ℝ) =
        X i ^ k := fun l hl => by
      have := Finset.mem_range.mp hl
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl h8, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  simp only [h7]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · simp only [pX, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  · simp [pX]

/-- **Loop equations for the Vandermonde density.** -/
private theorem vand_loop (b m : ℕ) : IsLoop ((m : ℝ) + 2 * b + 1)
    fun d κ => sE b (VP m * ∏ i : Fin d, pX m (κ i)) := by
  intro k d κ
  set Q := ∏ i, pX m (κ i) with hQ
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hQ]
  have hDQ : Dk m k Q = ∑ i, (κ i : MvPolynomial (Fin m) ℝ) *
      ∏ x, pX m (Function.update κ i (κ i + k) x) := dQ (Dk m k) (pX m) k (Dk_pX k) κ
  have h0 : pX m 0 = C (m : ℝ) := by simp [pX]
  have h1 : ∑ i, (2 * pderiv i (X i * (X i ^ k * Q) * VP m) + 2 * C (b : ℝ) * (X i ^ k * Q * VP m) -
      X i * (X i ^ k * Q) * VP m) = C ((m : ℝ) + 2 * b + 1 + k) * (VP m * (pX m k * Q)) +
      ∑ l ∈ Finset.range k, VP m * (pX m l * (pX m (k - l) * Q)) +
      ∑ i, C (2 * (κ i : ℝ)) * (VP m * ∏ x, pX m (Function.update κ i (κ i + k) x)) -
      VP m * (pX m (k + 1) * Q) := by
    have e1 : ∀ i, pderiv i (X i * (X i ^ k * Q) * VP m) =
        ((k : MvPolynomial (Fin m) ℝ) + 1) * (X i ^ k * (Q * VP m)) + X i ^ (k + 1) *
            pderiv i (Q * VP m) := fun i => by
      rw [show X i * (X i ^ k * Q) * VP m = X i ^ (k + 1) * (Q * VP m) by ring, pderiv_mul,
        pderiv_pow, pderiv_X_self]
      rw [Nat.add_sub_cancel]; push_cast; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
    simp only [← Finset.mul_sum]
    rw [← Dk_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDQ]
    have e2 : ∑ i : Fin m, X i ^ k * (Q * VP m) = pX m k * (Q * VP m) := by rw [pX, Finset.sum_mul]
    have e3 : ∑ i : Fin m, X i ^ k * Q * VP m = pX m k * (Q * VP m) := by
      rw [← e2]; exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∑ i : Fin m, X i * (X i ^ k * Q) * VP m = pX m (k + 1) * (Q * VP m) := by
      rw [pX, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have e5 := Dk_VP (m := m) k
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Nat.sub_self, h0] at e5
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e5
    rw [e2, e3, e4]
    have e6 : VP m * ∑ l ∈ Finset.range k, pX m l * (pX m (k - l) * Q) =
        VP m * Q * ∑ l ∈ Finset.range k, pX m l * pX m (k - l) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e7 : ∑ i, C (2 * (κ i : ℝ)) * (VP m * ∏ x, pX m (Function.update κ i (κ i + k) x)) =
        2 * VP m * ∑ i, (κ i : MvPolynomial (Fin m) ℝ) * ∏ x,
            pX m (Function.update κ i (κ i + k) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_natCast, map_ofNat]; ring
    rw [e6, e7]
    push_cast at e5
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at e5 ⊢
    linear_combination Q * e5
  have h2 := congrArg (sE b) h1
  rw [sE_sum, Finset.sum_eq_zero fun i _ => sE_ibp b i (X i ^ k * Q)] at h2
  have h3 : ∀ F G : MvPolynomial (Fin m) ℝ, sE b (F - G) = sE b F - sE b G := fun F G => by
    have := sE_add b (F - G) G
    rw [sub_add_cancel] at this
    linarith
  rw [h3, sE_add, sE_add, sE_smul, sE_sum, sE_sum] at h2
  simp only [sE_smul] at h2
  linarith

end Vand

private theorem exp_set {μ : Measure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : Integrable (fun x => Real.exp (δ * |x|)) μ) : 0 ∈ interior (integrableExpSet id μ) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun t ht => ?_
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, id]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg _)

/-- A finite measure with exponential moments is determined by its moments. -/
private theorem mom_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ∈ interior (integrableExpSet id μ)) (hν : 0 ∈ interior (integrableExpSet id ν))
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν := by
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), mgf id μ y = mgf id ν y := by
    have a1 := (analyticAt_mgf hμ).hasFPowerSeriesAt
    have a2 := (analyticAt_mgf hν).hasFPowerSeriesAt
    have e : (fun n : ℕ => iteratedDeriv n (mgf id μ) 0 / n.factorial) =
        fun n : ℕ => iteratedDeriv n (mgf id ν) 0 / n.factorial := by
      funext n
      rw [iteratedDeriv_mgf_zero hμ, iteratedDeriv_mgf_zero hν]
      simpa using congrArg (· / (n.factorial : ℝ)) (h n)
    rw [e] at a1
    filter_upwards [a1.eventually_hasSum, a2.eventually_hasSum] with y h1 h2
    simpa using h1.unique h2
  set S : Set ℂ := {z | z.re ∈ interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν)}
  have hS : IsPreconnected S := ((convex_integrableExpSet.interior.inter
    convex_integrableExpSet.interior).linear_preimage Complex.reLm).isPreconnected
  have e1 : AnalyticOnNhd ℂ (complexMGF id μ) S := analyticOnNhd_complexMGF.mono fun z hz => hz.1
  have e2 : AnalyticOnNhd ℂ (complexMGF id ν) S := analyticOnNhd_complexMGF.mono fun z hz => hz.2
  have hfr : ∃ᶠ z in 𝓝[≠] ((0 : ℝ) : ℂ), complexMGF id μ z = complexMGF id ν z := by
    have t1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 0).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    refine t1.frequently ((h1.filter_mono nhdsWithin_le_nhds).mono fun y hy => ?_).frequently
    rw [complexMGF_ofReal, complexMGF_ofReal, hy]
  have h3 := e1.eqOn_of_preconnected_of_frequently_eq e2 hS (z₀ := ((0 : ℝ) : ℂ))
    (by simp [S, hμ, hν]) hfr
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h4 := h3 (x := (t : ℂ) * Complex.I) (by simp [S, hμ, hν])
  rwa [complexMGF_id_mul_I, complexMGF_id_mul_I] at h4

/-- Joint moments determine the law of the second variable. -/
private theorem two_mom {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {r s : Ω → ℝ} {r' s' : Ω' → ℝ}
    (hr : Measurable r) (hs : Measurable s) (hr' : Measurable r') (hs' : Measurable s') {k : ℕ}
    (hk : k ≠ 0) (h0 : ∀ᵐ ω ∂P, 0 ≤ r ω ∧ 0 ≤ s ω ∧ s ω ≤ r ω ^ k)
    (h0' : ∀ᵐ ω ∂P', 0 ≤ r' ω ∧ 0 ≤ s' ω ∧ s' ω ≤ r' ω ^ k) {δ : ℝ} (hδ : 0 < δ)
    (he : Integrable (fun ω => Real.exp (δ * r ω)) P)
    (he' : Integrable (fun ω => Real.exp (δ * r' ω)) P')
    (hm : ∀ i j : ℕ, ∫ ω, r ω ^ i * s ω ^ j ∂P = ∫ ω, r' ω ^ i * s' ω ^ j ∂P') (C : ℝ) :
    P {ω | s ω ≤ C} = P' {ω | s' ω ≤ C} := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {r s : Ω → ℝ}
      (_ : Measurable r) (_ : Measurable s) (_ : ∀ᵐ ω ∂P, 0 ≤ r ω ∧ 0 ≤ s ω ∧ s ω ≤ r ω ^ k)
      (_ : Integrable (fun ω => Real.exp (δ * r ω)) P) (j : ℕ),
      IsFiniteMeasure ((P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)).map r) ∧
      0 ∈ interior (integrableExpSet id ((P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)).map r)) ∧
      ∀ f : ℝ → ℝ, Measurable f →
          ∫ x, f x ∂((P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)).map r)
        = ∫ ω, f (r ω) * s ω ^ j ∂P := by
    intro Ω _ P _ r s hr hs h0 he j
    have hb : Integrable (fun ω => Real.exp (δ / 2 * r ω) * s ω ^ j) P := by
      refine (he.const_mul (((k * j).factorial : ℝ) * (2 / δ) ^ (k * j))).mono' (by fun_prop) ?_
      filter_upwards [h0] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h.2.1 _))]
      have h1 : s ω ^ j ≤ r ω ^ (k * j) := by
        rw [pow_mul]; exact pow_le_pow_left₀ h.2.1 h.2.2 j
      have h2 :=
          Real.pow_div_factorial_le_exp (δ / 2 * r ω) (mul_nonneg (by positivity) h.1) (k * j)
      rw [div_le_iff₀ (by positivity), mul_pow] at h2
      have h3 : r ω ^ (k * j) ≤ ((k * j).factorial : ℝ) * (2 / δ) ^ (k * j) *
          Real.exp (δ / 2 * r ω) := by
        have h4 : (2 / δ) ^ (k * j) * (δ / 2) ^ (k * j) = 1 := by
          rw [← mul_pow]; field_simp; simp
        calc r ω ^ (k * j) = (2 / δ) ^ (k * j) * ((δ / 2) ^ (k * j) * r ω ^ (k * j)) := by
              rw [← mul_assoc, h4, one_mul]
          _ ≤ (2 / δ) ^ (k * j) * (Real.exp (δ / 2 * r ω) * (k * j).factorial) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      calc Real.exp (δ / 2 * r ω) * s ω ^ j ≤ Real.exp (δ / 2 * r ω) *
            (((k * j).factorial : ℝ) * (2 / δ) ^ (k * j) * Real.exp (δ / 2 * r ω)) :=
            mul_le_mul_of_nonneg_left (h1.trans h3) (Real.exp_pos _).le
        _ = ((k * j).factorial : ℝ) * (2 / δ) ^ (k * j) *
            (Real.exp (δ / 2 * r ω) * Real.exp (δ / 2 * r ω)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hb0 : Integrable (fun ω => s ω ^ j) P := by
      refine hb.mono' (by fun_prop) ?_
      filter_upwards [h0] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.2.1 _)]
      exact le_mul_of_one_le_left (pow_nonneg h.2.1 _)
        (Real.one_le_exp (mul_nonneg (by positivity) h.1))
    have hf : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)) :=
      isFiniteMeasure_withDensity_ofReal hb0.2
    have hnn : ∀ᵐ ω ∂P, 0 ≤ s ω ^ j := h0.mono fun ω h => pow_nonneg h.2.1 _
    have hi : ∀ f : ℝ → ℝ, Measurable f →
        ∫ x, f x ∂((P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)).map r)
        = ∫ ω, f (r ω) * s ω ^ j ∂P := fun f hf => by
      rw [integral_map hr.aemeasurable hf.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
      refine integral_congr_ae ?_
      filter_upwards [hnn] with ω h
      rw [ENNReal.toReal_ofReal h, smul_eq_mul, mul_comm]
    refine ⟨inferInstance, exp_set (δ := δ / 2) (by positivity) ?_, hi⟩
    rw [integrable_map_measure (by fun_prop) hr.aemeasurable,
      integrable_withDensity_iff (by fun_prop) (by simp)]
    refine hb.congr ?_
    filter_upwards [h0] with ω h
    simp only [Function.comp]
    rw [ENNReal.toReal_ofReal (pow_nonneg h.2.1 _), abs_of_nonneg h.1]
  have st1 : ∀ j, (P.withDensity fun ω => ENNReal.ofReal (s ω ^ j)).map r =
      (P'.withDensity fun ω => ENNReal.ofReal (s' ω ^ j)).map r' := fun j => by
    obtain ⟨i1, a1, b1⟩ := key hr hs h0 he j
    obtain ⟨i2, a2, b2⟩ := key hr' hs' h0' he' j
    refine mom_ext a1 a2 fun n => ?_
    rw [b1 _ (by fun_prop), b2 _ (by fun_prop)]
    exact hm n j
  have st2 : ∀ (f : ℝ → ℝ) (_ : Measurable f) (j : ℕ),
      ∫ ω, f (r ω) * s ω ^ j ∂P = ∫ ω, f (r' ω) * s' ω ^ j ∂P' := fun f hf j => by
    rw [← (key hr hs h0 he j).2.2 f hf, ← (key hr' hs' h0' he' j).2.2 f hf, st1 j]
  have bd : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {r s : Ω → ℝ}
      (_ : Measurable r) (_ : Measurable s) (_ : ∀ᵐ ω ∂P, 0 ≤ r ω ∧ 0 ≤ s ω ∧ s ω ≤ r ω ^ k)
      {B : Set ℝ} (_ : MeasurableSet B),
      0 ∈ interior (integrableExpSet id ((P.restrict (r ⁻¹' B)).map fun ω => s ω / r ω ^ k)) := by
    intro Ω _ P _ r s hr hs h0 B hB
    refine exp_set one_pos ?_
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine (integrable_const (Real.exp 1)).mono' (((by fun_prop : Measurable fun x : ℝ =>
      Real.exp (1 * |x|))).comp (hs.div (hr.pow_const k))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae h0] with ω h
    simp only [Function.comp, one_mul]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp,
      abs_of_nonneg (div_nonneg h.2.1 (pow_nonneg h.1 _))]
    exact div_le_one_of_le₀ h.2.2 (pow_nonneg h.1 _)
  have st3 : ∀ B : Set ℝ, MeasurableSet B → (P.restrict (r ⁻¹' B)).map (fun ω => s ω / r ω ^ k) =
      (P'.restrict (r' ⁻¹' B)).map (fun ω => s' ω / r' ω ^ k) := fun B hB => by
    refine mom_ext (bd hr hs h0 hB) (bd hr' hs' h0' hB) fun j => ?_
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_indicator (hr hB), ← integral_indicator (hr' hB)]
    have h1 := st2 (B.indicator fun x => ((x ^ k) ^ j)⁻¹)
      (Measurable.indicator (by fun_prop) hB) j
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    · by_cases h : r ω ∈ B
      · simp only [Set.indicator, Set.mem_preimage, h, ite_true, div_pow]
        rw [div_eq_inv_mul]
      · simp [Set.indicator, h]
    · by_cases h : r' ω ∈ B
      · simp only [Set.indicator, Set.mem_preimage, h, ite_true, div_pow]
        rw [div_eq_inv_mul]
      · simp [Set.indicator, h]
  have st4 : P.map (fun ω => (r ω, s ω / r ω ^ k)) = P'.map (fun ω => (r' ω, s' ω / r' ω ^ k)) := by
    refine Measure.ext_prod fun {B A} hB hA => ?_
    rw [Measure.map_apply (by fun_prop) (hB.prod hA), Measure.map_apply (by fun_prop) (hB.prod hA)]
    have h1 := congrArg (fun m : Measure ℝ => m A) (st3 B hB)
    rw [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA,
      Measure.restrict_apply (measurableSet_preimage (by fun_prop) hA),
      Measure.restrict_apply (measurableSet_preimage (by fun_prop) hA)] at h1
    rw [show (fun ω => (r ω, s ω / r ω ^ k)) ⁻¹' B ×ˢ A =
      (fun ω => s ω / r ω ^ k) ⁻¹' A ∩ r ⁻¹' B by ext; simp [and_comm],
      show (fun ω => (r' ω, s' ω / r' ω ^ k)) ⁻¹' B ×ˢ A =
      (fun ω => s' ω / r' ω ^ k) ⁻¹' A ∩ r' ⁻¹' B by ext; simp [and_comm]]
    exact h1
  have hM : MeasurableSet {p : ℝ × ℝ | p.1 ^ k * p.2 ≤ C} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have fin : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r s : Ω → ℝ}
      (_ : Measurable r) (_ : Measurable s) (_ : ∀ᵐ ω ∂P, 0 ≤ r ω ∧ 0 ≤ s ω ∧ s ω ≤ r ω ^ k),
      P {ω | s ω ≤ C} = P.map (fun ω => (r ω, s ω / r ω ^ k)) {p : ℝ × ℝ | p.1 ^ k * p.2 ≤ C} := by
    intro Ω _ P r s hr hs h0
    rw [Measure.map_apply (by fun_prop) hM]
    refine measure_congr ?_
    filter_upwards [h0] with ω h
    have h2 : s ω = r ω ^ k * (s ω / r ω ^ k) := by
      by_cases h1 : r ω = 0
      · have : s ω = 0 := le_antisymm (by simpa [h1, hk] using h.2.2) h.2.1
        simp [h1, this]
      · have : r ω ^ k ≠ 0 := pow_ne_zero _ h1
        field_simp
    exact iff_of_eq (congrArg (· ≤ C) h2)
  rw [fin hr hs h0, fin hr' hs' h0', st4]

private theorem ae_inj_pi {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n => ν), Function.Injective z := by
  have h1 : ∀ i j : Fin n, i ≠ j → ∀ᵐ z ∂(Measure.pi fun _ : Fin n => ν), z i ≠ z j := by
    intro i j hij
    cases n with
    | zero => exact i.elim0
    | succ n =>
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
      have h2 : ∀ᵐ p ∂(ν.prod (Measure.pi fun _ : Fin n => ν)), p.1 ≠ p.2 l := by
        have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l} :=
          measurableSet_eq_fun (by fun_prop) (by fun_prop)
        rw [ae_iff]
        simp only [ne_eq, not_not]
        rw [Measure.prod_apply_symm hm]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
        have : (fun x => (x, y)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l} = {y l} := by
          ext x; simp
        change ν ((fun x => (x, y)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l}) = 0
        rw [this]; simp
      exact hmp.quasiMeasurePreserving.ae h2
  have h2 : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => ν), ∀ i j : Fin n, i ≠ j → z i ≠ z j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases h : i = j
      · exact ae_of_all _ fun z h' => absurd h h'
      · exact (h1 i j h).mono fun z hz _ => hz
  filter_upwards [h2] with z hz i j hij
  by_contra h
  exact hz i j h hij

/-- The chamber of increasing tuples. -/
private def Chm (n : ℕ) : Set (Fin n → ℝ) := {z | StrictMono z}

private theorem Chm_meas (n : ℕ) : MeasurableSet (Chm n) := by
  have : Chm n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {z | z i < z j} := by
    ext z; simp [Chm, StrictMono]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

private theorem Chm_unique {n : ℕ} {z : Fin n → ℝ} (hz : Function.Injective z) :
    ∑ σ : Equiv.Perm (Fin n), (Chm n).indicator (fun _ => (1 : ℝ)) (z ∘ σ) = 1 := by
  have h1 : StrictMono (z ∘ Tuple.sort z) :=
    (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)
  rw [Finset.sum_eq_single (Tuple.sort z)]
  · exact Set.indicator_of_mem h1 _
  · intro σ _ hσ
    refine Set.indicator_of_notMem (fun h2 => hσ ?_) _
    have h3 : z ∘ σ = z ∘ Tuple.sort z := by
      refine (StrictMono.range_inj_of_wellFoundedLT h2 h1).mp ?_
      rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, (Tuple.sort z).range_eq_univ]
    exact Equiv.ext fun i => hz (congrFun h3 i)
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem Chm_int {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] {h :
    (Fin n → ℝ) → ℝ}
    (hh : Integrable h (Measure.pi fun _ => ν)) :
    ∫ z, h z ∂(Measure.pi fun _ => ν) =
      ∫ z in Chm n, ∑ σ : Equiv.Perm (Fin n), h (z ∘ σ) ∂(Measure.pi fun _ => ν) := by
  have hc : ∀ σ : Equiv.Perm (Fin n), Integrable (fun z => h (z ∘ σ)) (Measure.pi fun _ => ν) :=
    fun σ => (mp_perm ν σ).integrable_comp_of_integrable hh
  have hm := Chm_meas n
  have hE : ∀ σ : Equiv.Perm (Fin n), MeasurableEmbedding (fun z : Fin n → ℝ => z ∘ σ) := fun σ =>
    (MeasurableEquiv.mk ⟨fun z => z ∘ σ, fun z => z ∘ σ.symm, fun z => by ext i; simp,
      fun z => by ext i; simp⟩
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i))
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ.symm i))).measurableEmbedding
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∫ z in Chm n, h (z ∘ σ) ∂(Measure.pi fun _ => ν) =
      ∫ z, (Chm n).indicator (fun _ => (1 : ℝ)) (z ∘ σ.symm) * h z ∂(Measure.pi fun _ => ν) :=
    fun σ => by
      have h0 := (mp_perm ν σ).integral_comp (hE σ)
        fun z => (Chm n).indicator (fun _ => (1 : ℝ)) (z ∘ σ.symm) * h z
      rw [← integral_indicator hm, ← h0]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have e : (z ∘ σ) ∘ σ.symm = z := by ext i; simp
      by_cases hz : z ∈ Chm n
      · simp only [e, Set.indicator_of_mem hz, one_mul]
      · simp only [e, Set.indicator_of_notMem hz, zero_mul]
  have hI : ∀ σ : Equiv.Perm (Fin n), Integrable (fun z => (Chm n).indicator (fun _ => (1 : ℝ))
      (z ∘ σ.symm) * h z) (Measure.pi fun _ => ν) := fun σ =>
    hh.bdd_mul (c := 1) (((measurable_const.indicator hm).comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        by_cases hz : z ∘ σ.symm ∈ Chm n
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz])
  rw [integral_finsetSum _ fun σ _ => (hc σ).integrableOn, Finset.sum_congr rfl fun σ _ => h1 σ,
    ← integral_finsetSum _ fun σ _ => hI σ]
  refine integral_congr_ae ?_
  filter_upwards [ae_inj_pi (n := n) ν] with z hz
  have h2 := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) => (Chm n).indicator (fun _ => (1 : ℝ)) (z ∘ σ))
  rw [Chm_unique hz] at h2
  rw [← Finset.sum_mul]
  refine Eq.symm (Eq.trans ?_ (one_mul _))
  exact congrArg (· * h z) h2

private theorem prod_Ioi_ite {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∏ j ∈ Finset.Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

/-- Splitting the Vandermonde product. -/
private theorem vand_split {a b : ℕ} (w : Fin (a + b) → ℝ) : (Matrix.vandermonde w).det =
    (Matrix.vandermonde (w ∘ Fin.castAdd b)).det * (Matrix.vandermonde (w ∘ Fin.natAdd a)).det *
      ∏ j : Fin b, ∏ i : Fin a, (w (Fin.natAdd a j) - w (Fin.castAdd b i)) := by
  simp only [Matrix.det_vandermonde, prod_Ioi_ite, Fin.prod_univ_add, Function.comp]
  have h1 : ∀ (i : Fin a) (j : Fin b), Fin.castAdd b i < Fin.natAdd a j := fun i j => by
    rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
  have h2 : ∀ (i : Fin a) (j : Fin b), ¬ Fin.natAdd a j < Fin.castAdd b i := fun i j =>
    not_lt.mpr (h1 i j).le
  have h3 : ∀ i j : Fin a, Fin.castAdd b i < Fin.castAdd b j ↔ i < j := fun i j => by
    rw [Fin.lt_def, Fin.lt_def]; rfl
  have h4 : ∀ i j : Fin b, Fin.natAdd a i < Fin.natAdd a j ↔ i < j := fun i j => by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; omega
  simp only [h1, h2, h3, h4, ite_true, ite_false, Finset.prod_const_one, one_mul,
    Finset.prod_mul_distrib]
  have h5 : ∏ i : Fin a, ∏ j : Fin b, (w (Fin.natAdd a j) - w (Fin.castAdd b i)) =
      ∏ j : Fin b, ∏ i : Fin a, (w (Fin.natAdd a j) - w (Fin.castAdd b i)) := Finset.prod_comm
  rw [h5]
  ring

/-- The real sign. -/
private noncomputable def sg (x : ℝ) : ℝ := (SignType.sign x : ℝ)

private theorem sg_mul (x y : ℝ) : sg (x * y) = sg x * sg y := by simp [sg, sign_mul]

private theorem sg_neg (x : ℝ) : sg (-x) = -sg x := by simp [sg, Left.sign_neg]

private theorem sg_sq {x : ℝ} (hx : x ≠ 0) : sg x * sg x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [sg, sign_neg h]
  · simp [sg, sign_pos h]

private theorem sg_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) : sg (∏ i ∈ s, f i) = ∏ i ∈ s,
    sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, sg_mul, ih]

private theorem sv_split {a b : ℕ} (w : Fin (a + b) → ℝ) : sv w = sv (w ∘ Fin.castAdd b) *
    sv (w ∘ Fin.natAdd a) * ∏ j : Fin b, ∏ i :
        Fin a, sg (w (Fin.natAdd a j) - w (Fin.castAdd b i)) := by
  change sg _ = sg _ * sg _ * _
  rw [vand_split, sg_mul, sg_mul, sg_prod]
  simp only [sg_prod]

private theorem sv_mono {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) : sv z = 1 := by
  rw [sv, sign_pos, SignType.coe_one]
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (hz (Finset.mem_Ioi.mp hj))

private theorem sv_ne {n : ℕ} {z : Fin n → ℝ} (hz : Function.Injective z) : sv z * sv z = 1 :=
  sg_sq (by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hj).ne'))

/-- The sign attached to a rank. -/
private theorem rank_sign {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (k : Fin n) :
    ∏ v ∈ {k}ᶜ, sg (z v - z k) = (-1) ^ (k : ℕ) := by
  have h1 : ∀ v ∈ ({k}ᶜ : Finset (Fin n)), sg (z v - z k) = if v < k then -1 else 1 := fun v hv =>
      by
    have hv' : v ≠ k := by simpa using hv
    rcases lt_or_gt_of_ne hv' with h | h
    · rw [ite_eq_left h, sg, sign_neg (sub_neg.mpr (hz h))]; simp
    · rw [ite_eq_right (not_lt.mpr h.le), sg, sign_pos (sub_pos.mpr (hz h))]; simp
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have : ({k}ᶜ : Finset (Fin n)).filter (· < k) = Finset.Iio k := by
    ext v; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [this, Fin.card_Iio]

/-- The product of all pairwise signs is a constant. -/
private theorem off_sign {b : ℕ} {y : Fin b → ℝ} (hy : Function.Injective y) :
    ∏ j, ∏ k ∈ {j}ᶜ, sg (y k - y j) = ∏ j : Fin b, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ) := by
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun k j => sg (y k - y j))]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k hk => ?_
  have h : y k - y j ≠ 0 := sub_ne_zero.mpr (hy.ne (Finset.mem_Ioi.mp hk).ne')
  rw [show y j - y k = -(y k - y j) by ring, sg_neg, mul_neg, sg_sq h]

/-- The sign identity behind the superposition formula. -/
private theorem sign_key {a b : ℕ} {z : Fin (a + b) → ℝ} (hz : StrictMono z) (σ :
    Equiv.Perm (Fin (a + b))) :
    sv (z ∘ σ ∘ Fin.castAdd b) * sv (z ∘ σ ∘ Fin.natAdd a) =
      ((-1) ^ (a * b) * ∏ j : Fin b, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ)) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin b, (-1) ^ (σ (Fin.natAdd a j) : ℕ)) := by
  have hi : Function.Injective (z ∘ σ) := hz.injective.comp σ.injective
  have h1 := sv_split (z ∘ σ)
  rw [sv_perm, sv_mono hz, mul_one] at h1
  have h2 : ∀ j : Fin b, (-1 : ℝ) ^ (σ (Fin.natAdd a j) : ℕ) =
      (∏ i : Fin a, sg ((z ∘ σ) (Fin.castAdd b i) - (z ∘ σ) (Fin.natAdd a j))) *
        ∏ k ∈ {j}ᶜ, sg ((z ∘ σ) (Fin.natAdd a k) - (z ∘ σ) (Fin.natAdd a j)) := fun j => by
    rw [← rank_sign hz]
    have e1 : ∏ v ∈ {σ (Fin.natAdd a j)}ᶜ, sg (z v - z (σ (Fin.natAdd a j))) =
        ∏ v, if v = σ (Fin.natAdd a j) then 1 else sg (z v - z (σ (Fin.natAdd a j))) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1; ext v; simp
    have e2 : ∏ k ∈ {j}ᶜ, sg ((z ∘ σ) (Fin.natAdd a k) - (z ∘ σ) (Fin.natAdd a j)) =
        ∏ k, if k = j then 1 else sg ((z ∘ σ) (Fin.natAdd a k) - (z ∘ σ) (Fin.natAdd a j)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      congr 1; ext v; simp
    rw [e1, e2, ← Equiv.prod_comp σ, Fin.prod_univ_add]
    have h3 : ∀ i : Fin a, Fin.castAdd b i ≠ Fin.natAdd a j := fun i h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    simp only [EmbeddingLike.apply_eq_iff_eq, h3, ite_false, Fin.natAdd_inj, Function.comp]
  have h4 : ∏ j : Fin b, ∏ i : Fin a, sg ((z ∘ σ) (Fin.castAdd b i) - (z ∘ σ) (Fin.natAdd a j)) =
      (-1) ^ (a * b) * ∏ j : Fin b, ∏ i : Fin a,
        sg ((z ∘ σ) (Fin.natAdd a j) - (z ∘ σ) (Fin.castAdd b i)) := by
    have : ∀ (j : Fin b) (i : Fin a), sg ((z ∘ σ) (Fin.castAdd b i) - (z ∘ σ) (Fin.natAdd a j)) =
        (-1) * sg ((z ∘ σ) (Fin.natAdd a j) - (z ∘ σ) (Fin.castAdd b i)) := fun j i => by
      rw [neg_one_mul, ← sg_neg, neg_sub]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_mul]
  simp only [h2, Finset.prod_mul_distrib]
  have h5 : ∏ j : Fin b, ∏ k ∈ {j}ᶜ, sg ((z ∘ σ) (Fin.natAdd a k) - (z ∘ σ) (Fin.natAdd a j)) =
      ∏ j : Fin b, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ) :=
    off_sign (y := (z ∘ σ) ∘ Fin.natAdd a) (hi.comp (Fin.natAdd_injective _ _))
  rw [h4, h5, h1]
  set P := ∏ j : Fin b, ∏ i : Fin a, sg ((z ∘ σ) (Fin.natAdd a j) - (z ∘ σ) (Fin.castAdd b i))
  have hP : P * P = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => sg_sq (sub_ne_zero.mpr (hi.ne fun h => ?_))
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have hE : (∏ j : Fin b, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ)) * ∏ j : Fin b, ∏ _k ∈ Finset.Ioi j,
      (-1 : ℝ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by norm_num
  have hN : ((-1 : ℝ) ^ (a * b)) * (-1) ^ (a * b) = 1 := by rw [← mul_pow]; norm_num
  set E := ∏ j : Fin b, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ)
  set N := (-1 : ℝ) ^ (a * b)
  change sv ((z ∘ σ) ∘ Fin.castAdd b) * sv ((z ∘ σ) ∘ Fin.natAdd a) = _
  set A := sv ((z ∘ σ) ∘ Fin.castAdd b) * sv ((z ∘ σ) ∘ Fin.natAdd a)
  linear_combination (-(A * N * N * E * E)) * hP + (-(A * N * N)) * hE - A * hN

private theorem mp_split {a b n : ℕ} (ν : Measure ℝ) [SigmaFinite ν] (τ : Fin a ⊕ Fin b ≃ Fin n) :
    MeasurePreserving (fun z : Fin n → ℝ => (fun i => z (τ (.inl i)), fun j => z (τ (.inr j))))
      (Measure.pi fun _ => ν) ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) := by
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ν)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin a ⊕ Fin b => ν) τ.symm)
  convert h using 1
  ext z i
  · simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi]
  · simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi]

/-- Interlacing order on two blocks. -/
private def ilf (N : ℕ) : Fin (N + 1) ⊕ Fin N → Fin (N + 1 + N)
  | .inl i => ⟨2 * i, by omega⟩
  | .inr j => ⟨2 * j + 1, by omega⟩

private theorem ilf_bij (N : ℕ) : Function.Bijective (ilf N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp⟩
  have h' := congrArg Fin.val h
  rcases x with i | i <;> rcases y with j | j <;> simp only [ilf] at h'
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The interlacing bijection. -/
private noncomputable def ile (N : ℕ) : Fin (N + 1) ⊕ Fin N ≃ Fin (N + 1 + N) :=
  Equiv.ofBijective _ (ilf_bij N)

private theorem Chm_il {N : ℕ} (z : Fin (N + 1 + N) → ℝ) : z ∈ Chm (N + 1 + N) ↔ ∀ j : Fin N,
    z (ile N (.inl j.castSucc)) < z (ile N (.inr j)) ∧ z (ile N (.inr j)) <
        z (ile N (.inl j.succ)) := by
  constructor
  · intro h j
    exact ⟨h (Fin.lt_def.mpr (by simp [ile, ilf])), h (Fin.lt_def.mpr (by simp [ile, ilf]; omega))⟩
  · intro h i j hij
    have key : ∀ d k : ℕ, ∀ h1 : k < N + 1 + N, ∀ h2 : k + d + 1 < N + 1 + N,
        z ⟨k, h1⟩ < z ⟨k + d + 1, h2⟩ := by
      intro d
      have step : ∀ k : ℕ, ∀ h1 : k < N + 1 + N, ∀ h2 : k + 1 < N + 1 + N,
          z ⟨k, h1⟩ < z ⟨k + 1, h2⟩ := by
        intro k h1 h2
        rcases Nat.even_or_odd' k with ⟨c, hc | hc⟩
        · have := (h ⟨c, by omega⟩).1
          simp only [ile, Equiv.ofBijective_apply, ilf, Fin.val_castSucc] at this
          simpa only [hc] using this
        · have := (h ⟨c, by omega⟩).2
          simp only [ile, Equiv.ofBijective_apply, ilf, Fin.val_succ] at this
          have e : k + 1 = 2 * (c + 1) := by omega
          simpa only [hc, e, show 2 * c + 1 + 1 = 2 * (c + 1) by ring] using this
      induction d with
      | zero => exact fun k h1 h2 => step k h1 h2
      | succ d ih => exact fun k h1 h2 => (ih k h1 (by omega)).trans (step _ _ h2)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
    have := key d i i.2 (by rw [← hd]; exact j.2)
    have e : (⟨i + d + 1, by rw [← hd]; exact j.2⟩ : Fin (N + 1 + N)) = j := Fin.ext hd.symm
    rwa [e] at this

/-- The alternating block determinant. -/
private noncomputable def altM (N : ℕ) (z : Fin (N + 1 + N) → ℝ) :
    Matrix (Fin (N + 1 + N)) (Fin (N + 1 + N)) ℝ :=
  Matrix.of fun k c => Fin.addCases (fun i : Fin (N + 1) => z k ^ (i : ℕ))
    (fun j : Fin N => (-1) ^ (k : ℕ) * z k ^ (j : ℕ)) c

private theorem altM_det (N : ℕ) (z : Fin (N + 1 + N) → ℝ) :
    ((altM N z).submatrix (ile N) finSumFinEquiv).det = (-2) ^ N *
      ((Matrix.vandermonde fun i => z (ile N (.inl i))).det *
        (Matrix.vandermonde fun j => z (ile N (.inr j))).det) := by
  set x := fun i => z (ile N (.inl i))
  set y := fun j => z (ile N (.inr j))
  set J : Matrix (Fin (N + 1)) (Fin N) ℝ := Matrix.of fun i j => if i = j.castSucc then 1 else 0
  set B : Matrix (Fin N) (Fin (N + 1)) ℝ := Matrix.of fun j i => y j ^ (i : ℕ)
  have h1 : (altM N z).submatrix (ile N) finSumFinEquiv =
      Matrix.fromBlocks (Matrix.vandermonde x) 0 B ((-2 : ℝ) • Matrix.vandermonde y) *
        Matrix.fromBlocks 1 J 0 1 := by
    rw [Matrix.fromBlocks_multiply]
    ext p q
    rcases p with i | i <;> rcases q with j | j
    · simp [altM, x, Matrix.vandermonde, ile, ilf]
    · simp [altM, x, Matrix.vandermonde, ile, ilf, Matrix.mul_apply, J]
    · simp [altM, B, y, Matrix.vandermonde, ile, ilf]
    · simp [altM, B, y, Matrix.vandermonde, ile, ilf, Matrix.mul_apply, J, pow_succ, pow_mul]
      ring
  rw [h1, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Fintype.card_fin]
  simp
  ring

private theorem altM_det' (N : ℕ) : ∃ e : ℝ, e ≠ 0 ∧ ∀ z : Fin (N + 1 + N) → ℝ, (altM N z).det = e *
      ((Matrix.vandermonde fun i => z (ile N (.inl i))).det *
        (Matrix.vandermonde fun j => z (ile N (.inr j))).det) := by
  set π : Equiv.Perm (Fin (N + 1 + N)) := finSumFinEquiv.symm.trans (ile N)
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℝ) * (-2) ^ N, mul_ne_zero (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h])
    (pow_ne_zero _ (by norm_num)), fun z => ?_⟩
  have h1 : ((altM N z).submatrix (ile N) finSumFinEquiv).det =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (altM N z).det := by
    rw [← Matrix.det_permute, ← Matrix.det_submatrix_equiv_self finSumFinEquiv
      ((altM N z).submatrix π id)]
    congr 1
    ext p q
    simp [π]
  have h2 : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [mul_assoc, ← altM_det, h1, ← mul_assoc, h2, one_mul]

/-- Primitives of the powers. -/
private noncomputable def Fp (ν : Measure ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 1 else ∫ y in Set.Iio x, y ^ (j - 1) ∂ν

private theorem Fp_bdd {ν : Measure ℝ} (hν : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν) (j :
    ℕ) (x : ℝ) :
    |Fp ν j x| ≤ 1 + ∫ y, |y ^ (j - 1)| ∂ν := by
  unfold Fp
  split_ifs with h
  · rw [abs_one]; linarith [integral_nonneg (μ := ν) fun y => abs_nonneg (y ^ (j - 1))]
  · refine (abs_integral_le_integral_abs).trans ((setIntegral_le_integral (hν _).abs
      (ae_of_all _ fun y => abs_nonneg _)).trans (by linarith))

private theorem Fp_diff {ν : Measure ℝ} [NullSingletonClass ν] (hν : ∀ k :
    ℕ, Integrable (fun x : ℝ => x ^ k) ν) (j : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Set.Ioo a b, y ^ j ∂ν = Fp ν (j + 1) b - Fp ν (j + 1) a := by
  simp only [Fp, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
  have hd : Disjoint (Set.Iio a) (Set.Ico a b) :=
    Set.disjoint_left.mpr fun y h1 h2 => absurd h1 (not_lt.mpr h2.1)
  rw [← integral_Ico_eq_integral_Ioo, eq_sub_iff_add_eq', ← setIntegral_union hd measurableSet_Ico
    (hν j).integrableOn (hν j).integrableOn, Set.Iio_union_Ico_eq_Iio hab]

private theorem Fp_meas {ν : Measure ℝ} [IsFiniteMeasure ν] (j : ℕ) : Measurable (Fp ν j) := by
  unfold Fp
  split_ifs with h
  · exact measurable_const
  · have h1 : ∀ x : ℝ, ∫ y in Set.Iio x, y ^ (j - 1) ∂ν =
        ∫ y, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => p.2 ^ (j - 1)) (x, y) ∂ν := fun x => by
      rw [← integral_indicator measurableSet_Iio]; rfl
    simp only [h1]
    have hm : Measurable ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p => p.2 ^ (j - 1)) :=
      Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem Fp_det {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    ∫ y : Fin N →
        ℝ, (∏ j : Fin N, (Set.Ioo (x j.castSucc) (x j.succ)).indicator (fun _ => (1 : ℝ)) (y j)) *
      (Matrix.vandermonde y).det ∂(Measure.pi fun _ => ν) =
      (Chm (N + 1)).indicator (fun x => (Matrix.of fun i j : Fin (N + 1) => Fp ν j (x i)).det) x :=
          by
  have hi : ∀ i j : Fin N, Integrable (fun t => (Set.Ioo (x i.castSucc) (x i.succ)).indicator
      (fun _ => (1 : ℝ)) t * t ^ (j : ℕ)) ν := fun i j =>
    (hν j).bdd_mul (c := 1) (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
      (ae_of_all _ fun t => by
        by_cases h : t ∈ Set.Ioo (x i.castSucc) (x i.succ)
        · rw [Set.indicator_of_mem h]; simp
        · rw [Set.indicator_of_notMem h]; simp)
  by_cases hx : x ∈ Chm (N + 1)
  · rw [Set.indicator_of_mem hx]
    have h0 := (det_integral ν (fun i : Fin N => (Set.Ioo (x i.castSucc) (x i.succ)).indicator
      fun _ => (1 : ℝ)) (fun (j : Fin N) t => t ^ (j : ℕ)) hi).symm
    refine Eq.trans h0 ?_
    set A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j : Fin (N + 1) => Fp ν j (x i)
    set B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of
      (Fin.cons (A 0) fun i j => A i.succ j - A i.castSucc j)
    have h1 : A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun j => rfl) (fun i j => by simp [B])
    rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
    · have : B 0 0 = 1 := by simp [B, A, Fp]
      rw [this]
      simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
      congr 1
      ext i j
      have hlt : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
      have e : ∫ t, (Set.Ioo (x i.castSucc) (x i.succ)).indicator (fun _ =>
          (1 : ℝ)) t * t ^ (j : ℕ) ∂ν =
          ∫ t in Set.Ioo (x i.castSucc) (x i.succ), t ^ (j : ℕ) ∂ν := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        by_cases h : t ∈ Set.Ioo (x i.castSucc) (x i.succ)
        · simp only [Set.indicator_of_mem h, one_mul]
        · simp only [Set.indicator_of_notMem h, zero_mul]
      rw [Matrix.of_apply, e, Fp_diff hν j hlt.le]
      simp [B, A]
    · have : B i.succ 0 = 0 := by simp [B, A, Fp]
      rw [this]; simp
  · rw [Set.indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have : ∃ j : Fin N, ¬ x j.castSucc < x j.succ := by
      by_contra! h
      exact hx (Fin.strictMono_iff_lt_succ.mpr h)
    obtain ⟨j, hj⟩ := this
    have h0 : (Set.Ioo (x j.castSucc) (x j.succ)).indicator (fun _ => (1 : ℝ)) (y j) = 0 :=
      Set.indicator_of_notMem
        (fun h : y j ∈ Set.Ioo (x j.castSucc) (x j.succ) => hj (h.1.trans h.2)) _
    simp only [Pi.zero_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]

open MvPolynomial in
private theorem vand_poly_int {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν) (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => (Matrix.vandermonde x).det) (Measure.pi fun _ => ν) := by
  have := poly_int (ι := Fin n) hν (∏ i, ∏ j ∈ Finset.Ioi i, (X j - X i))
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Matrix.det_vandermonde, map_prod, map_sub, eval_X]

/-- **Superposition formula**: the product of two consecutive `β = 1` partition functions is a
determinant. -/
private theorem gunson (N : ℕ) : ∃ c :
    ℝ, c ≠ 0 ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν],
    (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν) →
    (∫ x : Fin (N + 1) → ℝ, |(Matrix.vandermonde x).det| ∂(Measure.pi fun _ => ν)) *
      (∫ y : Fin N → ℝ, |(Matrix.vandermonde y).det| ∂(Measure.pi fun _ => ν)) =
      c * (Matrix.of fun i j : Fin (N + 1) => ∫ x, x ^ (i : ℕ) * Fp ν j x ∂ν).det := by
  obtain ⟨e, he0, he⟩ := altM_det' N
  refine ⟨((N + 1).factorial * N.factorial) * (((-1) ^ ((N + 1) * N) *
    ∏ j : Fin N, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ)) * e), mul_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr
      fun j _ => Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num)) he0), fun ν _ _ hν => ?_⟩
  set κ := (-1 : ℝ) ^ ((N + 1) * N) * ∏ j : Fin N, ∏ _k ∈ Finset.Ioi j, (-1 : ℝ)
  rw [abs_vand_int ν hν, abs_vand_int ν hν, mul_mul_mul_comm,
    mul_assoc (((N + 1).factorial : ℝ) * N.factorial)]
  congr 1
  have hsp : ∀ n : ℕ, Integrable (fun z : Fin n → ℝ => sv z * ∏ i, z i ^ (i : ℕ))
      (Measure.pi fun _ => ν) := fun n =>
    (Integrable.fintype_prod fun i : Fin n => hν i).bdd_mul (c := 1)
      measurable_sv.aestronglyMeasurable (ae_of_all _ fun z => by simpa using abs_sv_le z)
  have mp1 := mp_split (n := N + 1 + N) ν (finSumFinEquiv (m := N + 1) (n := N))
  have mp2 := mp_split ν (ile N)
  set g : (Fin (N + 1) → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
    (sv p.1 * ∏ i, p.1 i ^ (i : ℕ)) * (sv p.2 * ∏ i, p.2 i ^ (i : ℕ)) with hg
  have hgi : Integrable g ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) :=
    (hsp (N + 1)).mul_prod (hsp N)
  have hgc : Integrable (fun z : Fin (N + 1 + N) → ℝ => g (fun i => z (finSumFinEquiv (.inl i)),
      fun j => z (finSumFinEquiv (.inr j)))) (Measure.pi fun _ => ν) :=
    mp1.integrable_comp_of_integrable hgi
  rw [← integral_prod_mul]
  change ∫ p, g p ∂_ = _
  rw [← mp1.map_eq, integral_map mp1.measurable.aemeasurable
    (by rw [mp1.map_eq]; exact hgi.aestronglyMeasurable), Chm_int ν hgc]
  have h1 : ∀ z ∈ Chm (N + 1 + N), ∑ σ : Equiv.Perm (Fin (N + 1 + N)),
      g (fun i => (z ∘ σ) (finSumFinEquiv (.inl i)), fun j => (z ∘ σ) (finSumFinEquiv (.inr j))) =
      κ * e * ((Matrix.vandermonde fun i => z (ile N (.inl i))).det *
        (Matrix.vandermonde fun j => z (ile N (.inr j))).det) := fun z hz => by
    rw [mul_assoc, ← he, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 := sign_key (a := N + 1) (b := N) hz σ
    rw [Fin.prod_univ_add]
    simp only [hg, altM, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
      Finset.prod_mul_distrib, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    change (sv (z ∘ σ ∘ Fin.castAdd N) * ∏ i : Fin (N + 1), z (σ (Fin.castAdd N i)) ^ (i : ℕ)) *
      (sv (z ∘ σ ∘ Fin.natAdd (N + 1)) * ∏ i : Fin N, z (σ (Fin.natAdd (N + 1) i)) ^ (i : ℕ)) = _
    linear_combination ((∏ i : Fin (N + 1), z (σ (Fin.castAdd N i)) ^ (i : ℕ)) *
      ∏ i : Fin N, z (σ (Fin.natAdd (N + 1) i)) ^ (i : ℕ)) * h2
  rw [setIntegral_congr_fun (Chm_meas _) h1, integral_const_mul]
  congr 1
  set G : (Fin (N + 1) → ℝ) × (Fin N → ℝ) → ℝ := fun p => (Matrix.vandermonde p.1).det *
    ((∏ j : Fin N, (Set.Ioo (p.1 j.castSucc) (p.1 j.succ)).indicator (fun _ => (1 : ℝ)) (p.2 j)) *
      (Matrix.vandermonde p.2).det) with hG
  set Jl : Set ((Fin (N + 1) → ℝ) × (Fin N → ℝ)) :=
    {p | ∀ j : Fin N, p.1 j.castSucc < p.2 j ∧ p.2 j < p.1 j.succ} with hJl
  have hGm : MeasurableSet Jl := by
    have e1 : Jl = ⋂ j : Fin N, {p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) | p.1 j.castSucc < p.2 j} ∩
        {p | p.2 j < p.1 j.succ} := by ext p; simp [hJl]
    rw [e1]
    have m1 : ∀ i, Measurable fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => p.1 i := fun i =>
      (measurable_pi_apply i).comp measurable_fst
    have m2 : ∀ i, Measurable fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => p.2 i := fun i =>
      (measurable_pi_apply i).comp measurable_snd
    exact MeasurableSet.iInter fun j =>
      (measurableSet_lt (m1 _) (m2 _)).inter (measurableSet_lt (m2 _) (m1 _))
  have hGe : G = Jl.indicator
      fun p => (Matrix.vandermonde p.1).det * (Matrix.vandermonde p.2).det := by
    funext p
    by_cases hp : p ∈ Jl
    · rw [Set.indicator_of_mem hp, hG]
      simp only
      rw [Finset.prod_eq_one fun j _ => Set.indicator_of_mem (show p.2 j ∈ Set.Ioo _ _ from hp j) _,
        one_mul]
    · rw [Set.indicator_of_notMem hp, hG]
      have hp' : ∃ j : Fin N, ¬ (p.1 j.castSucc < p.2 j ∧ p.2 j < p.1 j.succ) := by
        by_contra! h; exact hp h
      obtain ⟨j, hj⟩ := hp'
      simp only
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem
        (fun h : p.2 j ∈ Set.Ioo _ _ => hj h) _), zero_mul, mul_zero]
  have hGi : Integrable G ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) := by
    rw [hGe]
    exact ((vand_poly_int hν (N + 1)).mul_prod (vand_poly_int hν N)).indicator hGm
  have h3 : ∫ z in Chm (N + 1 + N), (Matrix.vandermonde fun i => z (ile N (.inl i))).det *
        (Matrix.vandermonde fun j => z (ile N (.inr j))).det ∂(Measure.pi fun _ => ν) =
      ∫ p, G p ∂((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) := by
    rw [← mp2.map_eq, integral_map mp2.measurable.aemeasurable
      (by rw [mp2.map_eq]; exact hGi.aestronglyMeasurable), ← integral_indicator (Chm_meas _), hGe]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Chm (N + 1 + N)
    · rw [Set.indicator_of_mem hz]
      exact (Set.indicator_of_mem (show ((fun i => z (ile N (.inl i)), fun j =>
          z (ile N (.inr j))) :
        (Fin (N + 1) → ℝ) × (Fin N → ℝ)) ∈ Jl from (Chm_il z).mp hz)
        (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => (Matrix.vandermonde p.1).det *
          (Matrix.vandermonde p.2).det)).symm
    · rw [Set.indicator_of_notMem hz]
      exact (Set.indicator_of_notMem (show ((fun i => z (ile N (.inl i)), fun j =>
          z (ile N (.inr j))) :
        (Fin (N + 1) → ℝ) × (Fin N → ℝ)) ∉ Jl from fun h => hz ((Chm_il z).mpr h))
        (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => (Matrix.vandermonde p.1).det *
          (Matrix.vandermonde p.2).det)).symm
  rw [h3, integral_prod _ hGi]
  have hFi : ∀ i j : Fin (N + 1), Integrable (fun x => x ^ (i : ℕ) * Fp ν j x) ν := fun i j =>
    (hν i).mul_bdd (c := 1 + ∫ y, |y ^ ((j : ℕ) - 1)| ∂ν) (Fp_meas _).aestronglyMeasurable
      (ae_of_all _ fun x => Fp_bdd hν j x)
  rw [det_integral ν (fun (i : Fin (N + 1)) x => x ^ (i : ℕ)) (fun (j : Fin (N + 1)) => Fp ν j) hFi]
  have hDi : Integrable (fun x : Fin (N + 1) → ℝ => (∏ i, x i ^ (i : ℕ)) *
      (Matrix.of fun i j : Fin (N + 1) => Fp ν j (x i)).det) (Measure.pi fun _ => ν) := by
    simp only [Matrix.det_apply', Finset.mul_sum]
    refine integrable_finsetSum _ fun σ _ => ?_
    have h5 := (Integrable.fintype_prod fun i : Fin (N + 1) => hFi i (σ.symm i)).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℝ)
    refine h5.congr (ae_of_all _ fun x => ?_)
    simp only [Finset.prod_mul_distrib, Matrix.of_apply]
    rw [← Equiv.prod_comp σ (fun i => Fp ν (σ.symm i) (x i))]
    simp only [Equiv.symm_apply_apply]
    ring
  rw [Chm_int ν hDi, ← integral_indicator (Chm_meas _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hG]
  rw [integral_const_mul, Fp_det hν]
  by_cases hx : x ∈ Chm (N + 1)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h6 : (Matrix.of fun i j : Fin (N + 1) => Fp ν j ((x ∘ σ) i)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i j : Fin (N + 1) => Fp ν j (x i)).det := by
      rw [← Matrix.det_permute]; rfl
    rw [h6]
    have h7 : ∏ i, Matrix.vandermonde x (σ i) i = ∏ i, (x ∘ σ) i ^ (i : ℕ) := by
      rfl
    rw [h7]; ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- The largest eigenvalue functional. -/
private noncomputable def lmx (m n : ℕ) (M : Fin m × Fin n → ℝ) : ℝ :=
  ⨆ v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1}, ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2

private theorem pow_test {m : ℕ} {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 < t) :
    ((∀ i, y i ≤ t) → ∀ k : ℕ, ∑ i, y i ^ k ≤ m * t ^ k) ∧
      ((¬ ∀ i, y i ≤ t) → ∀ᶠ k : ℕ in atTop, m * t ^ k < ∑ i, y i ^ k) := by
  constructor
  · intro h k
    calc ∑ i, y i ^ k ≤ ∑ _i : Fin m, t ^ k :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hy i) (h i) k
      _ = _ := by simp
  · intro h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 : 1 < y i / t := (one_lt_div ht).mpr hi
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (m : ℝ)] with k hk
    rw [div_pow, lt_div_iff₀ (by positivity)] at hk
    exact hk.trans_le (Finset.single_le_sum (f := fun i => y i ^ k)
      (fun i _ => pow_nonneg (hy i) k) (Finset.mem_univ i))

/-- If the laws of all power sums agree, so do the laws of the maxima. -/
private theorem max_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {b : ℕ → ℝ}
    {p : ℕ → Ω → ℝ} {p' : ℕ → Ω' → ℝ} (hp : ∀ k, Measurable (p k)) (hp' : ∀ k, Measurable (p' k))
    {A : Set Ω} {A' : Set Ω'}
    (hA : ∀ᵐ ω ∂P, (ω ∈ A → ∀ k, p k ω ≤ b k) ∧ (ω ∉ A → ∀ᶠ k : ℕ in atTop, b k < p k ω))
    (hA' : ∀ᵐ ω ∂P', (ω ∈ A' → ∀ k, p' k ω ≤ b k) ∧ (ω ∉ A' → ∀ᶠ k : ℕ in atTop, b k < p' k ω))
    (h : ∀ k ≠ 0, ∀ C, P {ω | p k ω ≤ C} = P' {ω | p' k ω ≤ C}) : P A = P' A' := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
      {p : ℕ → Ω → ℝ} {A : Set Ω} (_ : ∀ k, Measurable (p k))
      (_ : ∀ᵐ ω ∂P, (ω ∈ A → ∀ k, p k ω ≤ b k) ∧ (ω ∉ A → ∀ᶠ k : ℕ in atTop, b k < p k ω)),
      Tendsto (fun k => P {ω | p k ω ≤ b k}) atTop (𝓝 (P A)) := by
    intro Ω _ P _ p A hp hA
    have hm : ∀ k, MeasurableSet {ω | p k ω ≤ b k} := fun k =>
      measurableSet_le (hp k) measurable_const
    have hB : MeasurableSet {ω | ∀ k, p k ω ≤ b k} := by
      rw [Set.ofPred_forall]; exact MeasurableSet.iInter hm
    have hBA : ∀ᵐ ω ∂P, (∀ k, p k ω ≤ b k) ↔ ω ∈ A := by
      filter_upwards [hA] with ω h1
      refine ⟨fun h => ?_, h1.1⟩
      by_contra h2
      obtain ⟨k, hk⟩ := (h1.2 h2).exists
      exact absurd (h k) (not_le.mpr hk)
    rw [← measure_congr (show {ω | ∀ k, p k ω ≤ b k} =ᵐ[P] A from hBA)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hB hm ?_
    filter_upwards [hA, hBA] with ω h1 h2
    by_cases h : ω ∈ A
    · exact Eventually.of_forall fun k => ⟨fun _ => h2.mpr h, fun h' => h' k⟩
    · filter_upwards [h1.2 h] with k hk
      exact ⟨fun h' => absurd h' (not_le.mpr hk), fun h' => absurd (h' k) (not_le.mpr hk)⟩
  refine tendsto_nhds_unique (key hp hA) ((key hp' hA').congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with k hk
  exact (h k hk _).symm

section Spec
open Matrix

/-- Spectral data of a real Gram matrix. -/
private theorem gram_spec {m n : ℕ} (hm : 0 < m) (M : Fin m × Fin n → ℝ) : ∃ y : Fin m →
    ℝ, (∀ i, 0 ≤ y i) ∧
    (∀ k : ℕ, MvPolynomial.eval M (pM m n k) = ∑ i, y i ^ k) ∧
      ∀ t, lmx m n M ≤ t ↔ ∀ i, y i ≤ t := by
  set A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => M (i, j) with hAd
  have hS : (A * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hpos : (A * Aᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hq : ∀ v : Fin m → ℝ, ∑ j, (∑ i, M (i, j) * v i) ^ 2 = v ⬝ᵥ (A * Aᵀ) *ᵥ v := fun v => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    simp [Matrix.mulVec, dotProduct, hAd]
  set y := hS.eigenvalues with hy
  set U : Matrix (Fin m) (Fin m) ℝ := (hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hUd
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by rw [← hst]; exact Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := by rw [← hst]; exact Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hspec : A * Aᵀ = U * Matrix.diagonal y * Uᵀ := by
    have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hst]
    simpa [Function.comp_def] using this
  have hnn : ∀ i, 0 ≤ y i := hpos.eigenvalues_nonneg
  have hquad : ∀ v : Fin m → ℝ, ∑ j, (∑ i, M (i, j) * v i) ^ 2 = ∑ i, y i * (Uᵀ *ᵥ v) i ^ 2 :=
      fun v => by
    rw [hq, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]; ring
  have hns : ∀ v : Fin m → ℝ, ∑ i, (Uᵀ *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := fun v => by
    have : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    simpa [dotProduct, sq] using this
  have hn1 : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 → ∑ i, v i ^ 2 = 1 := fun v hv => by
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv] at this
    rw [← this]; norm_num
  refine ⟨y, hnn, fun k => ?_, fun t => ?_⟩
  · have h1 : MvPolynomial.eval M (pM m n k) = Matrix.trace ((A * Aᵀ) ^ k) := by
      rw [pM, AddMonoidHom.map_trace (MvPolynomial.eval M)]
      congr 1
      change (MvPolynomial.eval M).mapMatrix (SM m n ^ k) = _
      rw [map_pow]
      congr 1
      ext a b
      simp [SM, XM, Matrix.mul_apply, hAd]
    have h2 : (A * Aᵀ) ^ k = U * Matrix.diagonal y ^ k * Uᵀ := by
      rw [hspec]
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU']
      | succ k ih =>
        rw [pow_succ, ih (by
          rw [pM, AddMonoidHom.map_trace (MvPolynomial.eval M)]
          congr 1
          change (MvPolynomial.eval M).mapMatrix (SM m n ^ k) = _
          rw [map_pow]
          congr 1
          ext a b
          simp [SM, XM, Matrix.mul_apply, hAd]), pow_succ]
        calc U * Matrix.diagonal y ^ k * Uᵀ * (U * Matrix.diagonal y * Uᵀ) =
              U * Matrix.diagonal y ^ k * (Uᵀ * U) * Matrix.diagonal y * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.diagonal_pow,
      Matrix.trace_diagonal]
    rfl
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hc : ∀ v : Fin m → ℝ, ∑ i, v i ^ 2 = 1 → (∀ i, y i ≤ t) →
        ∑ i, y i * (Uᵀ *ᵥ v) i ^ 2 ≤ t := fun v hv h => by
      calc ∑ i, y i * (Uᵀ *ᵥ v) i ^ 2 ≤ ∑ i, t * (Uᵀ *ᵥ v) i ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
        _ = t := by rw [← Finset.mul_sum, hns, hv, mul_one]
    have hw : ∀ i : Fin m, ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 ∧
        Uᵀ *ᵥ (v : Fin m → ℝ) = Pi.single i 1 := fun i => by
      have h3 : Uᵀ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      refine ⟨WithLp.toLp 2 (U *ᵥ Pi.single i 1), ?_, h3⟩
      have h4 := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (U *ᵥ Pi.single i (1 : ℝ)))
      have h5 := hns (U *ᵥ Pi.single i 1)
      rw [h3] at h5
      have h6 : ∑ j, (Pi.single i 1 : Fin m → ℝ) j ^ 2 = 1 := by
        simp [Pi.single_apply]
      rw [h6] at h5
      have h7 : ‖WithLp.toLp 2 (U *ᵥ Pi.single i (1 : ℝ))‖ ^ 2 = 1 := h4.trans h5.symm
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h7
    have instLocalAuto1 : Nonempty {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1} := by
      obtain ⟨v, hv, _⟩ := hw ⟨0, hm⟩; exact ⟨⟨v, hv⟩⟩
    have hbd : BddAbove (Set.range fun v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1} =>
        ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2) := by
      refine ⟨∑ i, y i, ?_⟩
      rintro _ ⟨v, rfl⟩
      simp only
      rw [hquad]
      refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hnn i) ?_
      have h9 := Finset.single_le_sum (f := fun i => (Uᵀ *ᵥ (v.1 : Fin m → ℝ)) i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hns, hn1 v.1 v.2] at h9
      exact h9
    rw [lmx, ciSup_le_iff hbd]
    constructor
    · intro h i
      obtain ⟨v, hv, hv'⟩ := hw i
      have h8 := h ⟨v, hv⟩
      rw [hquad, hv'] at h8
      simpa [Pi.single_apply] using h8
    · intro h v
      rw [hquad]
      exact hc _ (hn1 v.1 v.2) h

end Spec

open MvPolynomial in
/-- **Law of the largest eigenvalue** of a Gaussian Gram matrix, up to a constant. -/
private theorem lam_law {m : ℕ} (hm : 0 < m) (b : ℕ) : ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ, 0 < t →
    (Measure.pi fun _ : Fin m × Fin (m + (2 * b + 1)) => gaussianReal 0 1).real
      {M | lmx m (m + (2 * b + 1)) M ≤ t} =
      c * ∫ x, |(Matrix.vandermonde x).det| ∂(Measure.pi fun _ : Fin m =>
          (we b).restrict (Set.Iic t)) := by
  set n := m + (2 * b + 1) with hn
  set Z := sE b (VP m) with hZ
  set P := Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1
  have hvi : Integrable (fun x : Fin m → ℝ => |(Matrix.vandermonde x).det|)
      (Measure.pi fun _ => we b) := by
    refine (sv_int b (VP m)).congr (ae_of_all _ fun x => ?_)
    simp only [eval_VP, sv_mul_det]
  set R : Measure (Fin m → ℝ) := (Measure.pi fun _ => we b).withDensity
    fun x => ENNReal.ofReal |(Matrix.vandermonde x).det| with hR
  have hRf : IsFiniteMeasure R := isFiniteMeasure_withDensity_ofReal hvi.2
  have hRi : ∀ f : (Fin m → ℝ) → ℝ, ∫ x, f x ∂R =
      ∫ x, |(Matrix.vandermonde x).det| * f x ∂(Measure.pi fun _ => we b) := fun f => by
    rw [hR, integral_withDensity_eq_integral_toReal_smul₀ hvi.1.aemeasurable.ennreal_ofReal
        (by simp)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  have hvR : ∀ F : MvPolynomial (Fin m) ℝ, ∫ x, eval x F ∂R = sE b (VP m * F) := fun F => by
    rw [hRi, sE]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, eval_VP]
    rw [← mul_assoc, sv_mul_det]
  have hZ' : Z = ∫ x, |(Matrix.vandermonde x).det| ∂(Measure.pi fun _ : Fin m => we b) := by
    rw [hZ, sE]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [eval_VP, sv_mul_det])
  have hZp : 0 < Z := by
    rw [hZ', integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _) hvi]
    have h1 : Function.support (fun x : Fin m → ℝ => |(Matrix.vandermonde x).det|) =ᵐ[
        Measure.pi fun _ => we b] Set.univ := by
      filter_upwards [ae_inj_pi (n := m) (we b)] with x hx
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      exact abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
    rw [measure_congr h1, Measure.pi_univ]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    have h2 : 0 < ∫ x, (1 : ℝ) ∂we b := by
      rw [we_int]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0 : ℝ) < x := hx
        simp only [Pi.zero_apply]; positivity
      · have := poly_exp_int (Polynomial.X ^ b) (fun _ => 1) (by fun_prop) (by simp)
        refine this.congr (ae_of_all _ fun x => ?_)
        simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring
      · have : Set.Ioi (0 : ℝ) ⊆ (Function.support fun x : ℝ => x ^ b * Real.exp (-x / 2) * 1) ∩
            Set.Ioi 0 := fun x hx => by
          have hx' : (0 : ℝ) < x := hx
          exact ⟨by rw [Function.mem_support]; positivity, hx⟩
        exact lt_of_lt_of_le (by simp) (measure_mono this)
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h2
    exact (ENNReal.toReal_pos_iff.mp h2).1.ne'
  have hun : ∀ d (κ : Fin d → ℕ), gE (∏ i, pM m n (κ i)) = Z⁻¹ * ∫ x, eval x (∏ i, pX m (κ i)) ∂R :=
      by
    intro d κ
    rw [hvR]
    have h1 : IsLoop (n : ℝ) fun d κ => sE b (VP m * ∏ i : Fin d, pX m (κ i)) := by
      have := vand_loop b m
      rwa [show (m : ℝ) + 2 * b + 1 = (n : ℝ) by rw [hn]; push_cast; ring] at this
    have hp0 : pM m n 0 = C (m : ℝ) := by simp [pM]
    have hx0 : pX m 0 = C (m : ℝ) := by simp [pX]
    refine loop_unique (m := m) (c := Z⁻¹) (by positivity) (gauss_loop m n) h1 ?_ ?_ ?_ _ d κ rfl
    · intro d κ h0
      simp only [h0, hp0, hx0, Finset.prod_const, ← map_pow]
      rw [mul_comm (VP m), sE_smul, ← hZ]
      have h2 :
          gE (C ((m : ℝ) ^ (Finset.univ : Finset (Fin d)).card) : MvPolynomial (Fin m × Fin n) ℝ) =
          (m : ℝ) ^ (Finset.univ : Finset (Fin d)).card := by simp [gE]
      rw [h2]; field_simp
    · intro d κ i
      rw [← gE_smul, ← hp0]
      congr 1
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← Finset.mul_prod_erase _ (fun x => pM m n (κ x)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun x => pM m n (Function.update κ i 0 x)) (Finset.mem_univ i),
        Function.update_self, Finset.prod_congr rfl fun x hx => congrArg (pM m n)
          (Function.update_of_ne (Finset.ne_of_mem_erase hx) (0 : ℕ) κ)]
      ring
    · intro d κ i
      rw [← sE_smul, ← hx0]
      congr 1
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← Finset.mul_prod_erase _ (fun x => pX m (κ x)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun x => pX m (Function.update κ i 0 x)) (Finset.mem_univ i),
        Function.update_self, Finset.prod_congr rfl fun x hx => congrArg (pX m)
          (Function.update_of_ne (Finset.ne_of_mem_erase hx) (0 : ℕ) κ)]
      ring
  have hmom : ∀ k i j : ℕ, ∫ M, eval M (pM m n 1) ^ i * eval M (pM m n k) ^ j ∂P =
      Z⁻¹ * ∫ x, eval x (pX m 1) ^ i * eval x (pX m k) ^ j ∂R := fun k i j => by
    have h1 := hun (i + j) (Fin.append (fun _ => 1) fun _ => k)
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, gE, map_mul, map_pow] at h1
    exact h1
  have hpow : ∀ {y : Fin m → ℝ}, (∀ i, 0 ≤ y i) → ∀ k ≠ 0, 0 ≤ ∑ i, y i ^ 1 ∧ 0 ≤ ∑ i, y i ^ k ∧
      ∑ i, y i ^ k ≤ (∑ i, y i ^ 1) ^ k := fun {y} hy k hk => by
    simp only [pow_one]
    have h0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
    refine ⟨h0, Finset.sum_nonneg fun i _ => pow_nonneg (hy i) k, ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    calc ∑ i, y i ^ (l + 1) ≤ ∑ i, (∑ i, y i) ^ l * y i := Finset.sum_le_sum fun i _ => by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy i)
            (Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ i)) l) (hy i)
      _ = _ := by rw [← Finset.mul_sum, pow_succ]
  have hRp : ∀ᵐ x ∂R, ∀ i, 0 ≤ x i := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    refine ae_all_iff.mpr fun i => ?_
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => we b) i).ae ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact le_of_lt hx
  have hXe : ∀ (x : Fin m → ℝ) k, eval x (pX m k) = ∑ i, x i ^ k := fun x k => by simp [pX]
  set P' : Measure (Fin m → ℝ) := ENNReal.ofReal Z⁻¹ • R with hP'
  have hPf : IsFiniteMeasure P' := by
    rw [hP']; exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hP'i : ∀ f : (Fin m → ℝ) → ℝ, ∫ x, f x ∂P' = Z⁻¹ * ∫ x, f x ∂R := fun f => by
    rw [hP', integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hP'ac : P' ≪ R := Measure.smul_absolutelyContinuous
  have he1 : Integrable (fun M => Real.exp (1 / 8 * eval M (pM m n 1))) P := by
    have h1 : ∀ M : Fin m × Fin n → ℝ, Real.exp (1 / 8 * eval M (pM m n 1)) =
        ∏ e, Real.exp (1 / 8 * M e ^ 2) := fun M => by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      simp [pM, SM, XM, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, sq]
    simp only [h1]
    refine Integrable.fintype_prod (f := fun _ t => Real.exp (1 / 8 * t ^ 2)) fun e => ?_
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => gaussianPDF_lt_top)]
    have h2 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 3 / 8 by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have he2 : Integrable (fun x => Real.exp (1 / 8 * eval x (pX m 1))) P' := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [hR, integrable_withDensity_iff_integrable_smul₀' hvi.1.aemeasurable.ennreal_ofReal
        (by simp)]
    have h1 : Integrable (fun x : Fin m → ℝ => ∏ i, Real.exp (1 / 4 * x i))
        (Measure.pi fun _ => we b) := by
      refine Integrable.fintype_prod (f := fun _ t => Real.exp (1 / 4 * t)) fun i => ?_
      rw [we, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
      obtain ⟨C, hC, h⟩ := poly_le ((Polynomial.X ^ b).comp (Polynomial.C 2 * Polynomial.X))
      have h2 : IntegrableOn (fun x : ℝ => C * Real.exp (-(1 / 8) * x)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
      refine h2.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun x hx => ?_))
      have hx' : (0 : ℝ) < x := hx
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have h3 := h (x / 2) (by positivity)
      simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C] at h3
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), abs_of_pos (by positivity)] at h3
      calc x ^ b * Real.exp (-x / 2) * Real.exp (1 / 4 * x) ≤
            C * Real.exp (x / 2 / 4) * Real.exp (-x / 2) * Real.exp (1 / 4 * x) := by gcongr
        _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have h2 := (poly_int (we_pow_int b) (VP m ^ 2)).add (h1)
    refine h2.mono' ?_ (ae_of_all _ fun x => ?_)
    · have h4 : Measurable fun x : Fin m → ℝ => (Matrix.vandermonde x).det := by
        simp only [Matrix.det_vandermonde]; fun_prop
      have h5 : Measurable fun x : Fin m → ℝ => Real.exp (1 / 8 * eval x (pX m 1)) := by
        simp only [hXe]; fun_prop
      exact ((continuous_abs.measurable.comp h4).ennreal_ofReal.ennreal_toReal.smul
        h5).aestronglyMeasurable
    · simp only [Pi.add_apply, map_pow, eval_VP, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Finset.mul_sum, hXe]
      simp only [pow_one]
      have h3 : Real.exp (1 / 4 * ∑ i, x i) = Real.exp (1 / 8 * ∑ i, x i) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h3, ← sq_abs]
      nlinarith [sq_nonneg (|(Matrix.vandermonde x).det| - Real.exp (1 / 8 * ∑ i, x i)),
        sq_nonneg |(Matrix.vandermonde x).det|, sq_nonneg (Real.exp (1 / 8 * ∑ i, x i))]
  have hmeas : ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι ℝ), Measurable fun x : ι → ℝ =>
      eval x F :=
    fun F => (MvPolynomial.continuous_eval F).measurable
  have hlaw : ∀ k ≠ 0, ∀ C, P {M | eval M (pM m n k) ≤ C} = P' {x | eval x (pX m k) ≤ C} :=
    fun k hk C => by
      refine two_mom (hmeas (pM m n 1)) (hmeas _) (hmeas (pX m 1)) (hmeas _) hk
        (ae_of_all _ fun M => ?_) (hP'ac.ae_le (hRp.mono fun x hx => ?_))
        (show (0 : ℝ) < 1 / 8 by norm_num) he1 he2 (fun i j => ?_) C
      · obtain ⟨y, hy, h1, _⟩ := gram_spec hm M
        rw [h1, h1]; exact hpow hy k hk
      · rw [hXe, hXe]; exact hpow hx k hk
      · rw [hmom, hP'i]
  refine ⟨Z⁻¹, (inv_pos.mpr hZp).ne', fun t ht => ?_⟩
  have hfin := max_law (P := P) (P' := P') (b := fun k => m * t ^ k)
    (A := {M | lmx m n M ≤ t}) (A' := {x | ∀ i, x i ≤ t}) (fun k => hmeas (pM m n k))
    (fun k => hmeas (pX m k)) (ae_of_all _ fun M => by
      obtain ⟨y, hy, h1, h2⟩ := gram_spec hm M
      have h3 := pow_test hy ht
      simp only [h1, Set.mem_ofPred_eq, h2 t]
      exact h3) (hP'ac.ae_le (hRp.mono fun x hx => by
      have h3 := pow_test hx ht
      simp only [hXe, Set.mem_ofPred_eq]
      exact h3)) hlaw
  have hS : {x : Fin m → ℝ | ∀ i, x i ≤ t} = Set.univ.pi fun _ => Set.Iic t := by
      ext x; simp [Pi.le_def]
  have hSm : MeasurableSet {x : Fin m → ℝ | ∀ i, x i ≤ t} := by
    rw [hS]; exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
  rw [measureReal_def, hfin, ← measureReal_def, ← integral_indicator_one hSm, hP'i, hRi,
    ← Measure.restrict_pi_pi, ← hS, ← integral_indicator hSm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ {x : Fin m → ℝ | ∀ i, x i ≤ t}
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Change of variables to the logarithmic scale. -/
private theorem log_cv (b : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Iic (Real.exp (θ + ε * t)), g x ∂we b =
      ε * ∫ ξ in Set.Iic t, lW (2 * b + 1) (θ + ε * ξ) * g (Real.exp (θ + ε * ξ)) := by
  set φ : ℝ → ℝ := fun ξ => Real.exp (θ + ε * ξ) with hφ
  have hd : ∀ ξ ∈ Set.Iic t, HasDerivWithinAt φ (φ ξ * ε) (Set.Iic t) ξ := fun ξ _ => by
    have d0 : HasDerivAt (fun ξ => θ + ε * ξ) ε ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul ε).const_add θ
    exact d0.exp.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Iic t) := fun x _ y _ h => by
    have := Real.exp_injective h
    have h2 : ε * x = ε * y := by linarith
    exact mul_left_cancel₀ hε.ne' h2
  have him : φ '' Set.Iic t = Set.Ioc 0 (Real.exp (θ + ε * t)) := by
    ext x
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      have hξ' : ξ ≤ t := hξ
      exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(Real.log x - θ) / ε, ?_, ?_⟩
      · rw [Set.mem_Iic, div_le_iff₀ hε]
        have := Real.log_le_log h1 h2
        rw [Real.log_exp] at this; linarith
      · simp only [hφ]
        rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel, Real.exp_log h1]
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Iic hd hinj
    (fun x => x ^ b * Real.exp (-x / 2) * g x)
  rw [him] at h1
  have h2 : ∫ x in Set.Iic (Real.exp (θ + ε * t)), g x ∂we b =
      ∫ x in Set.Ioc 0 (Real.exp (θ + ε * t)), x ^ b * Real.exp (-x / 2) * g x := by
    rw [← integral_indicator measurableSet_Iic, we_int, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h3 : 0 < x <;> by_cases h4 : x ≤ Real.exp (θ + ε * t) <;>
      simp [Set.indicator, h3, h4]
  rw [h2, h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun ξ _ => ?_
  simp only [smul_eq_mul, hφ, lW]
  rw [abs_of_pos (by positivity)]
  have e1 : Real.exp (θ + ε * ξ) ^ b * Real.exp (-Real.exp (θ + ε * ξ) / 2) * Real.exp (θ + ε * ξ) =
      Real.exp (((2 * b + 1 : ℕ) + 1 : ℝ) / 2 * (θ + ε * ξ) - Real.exp (θ + ε * ξ) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [← e1]; ring

/-- Monomial expansion of the rescaled Laguerre functions. -/
private theorem lps_poly (a : ℕ) (θ ε : ℝ) (k n : ℕ) (hk : k < n) (ξ : ℝ) : lps a θ ε k ξ =
    ∑ i ∈ Finset.range n, Real.sqrt ε * lc a k * (lgP a k).coeff i *
      (lW a (θ + ε * ξ) * Real.exp (θ + ε * ξ) ^ i) := by
  rw [lps, lg, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (lgP_deg a k) hk), Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem lps_prim (b : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k n : ℕ) (hk : k < n) {t ξ : ℝ} (hξ :
    ξ ≤ t) :
    ∫ x in Set.Iic ξ, lps (2 * b + 1) θ ε k x = ∑ i ∈ Finset.range n,
      Real.sqrt ε * lc (2 * b + 1) k * (lgP (2 * b + 1) k).coeff i * ε⁻¹ *
        Fp ((we b).restrict (Set.Iic (Real.exp (θ + ε * t)))) (i + 1) (Real.exp (θ + ε * ξ)) := by
  have h0 : ∀ i : ℕ, Fp ((we b).restrict (Set.Iic (Real.exp (θ + ε * t)))) (i + 1)
      (Real.exp (θ + ε * ξ)) = ∫ x in Set.Iic (Real.exp (θ + ε * ξ)), x ^ i ∂we b := fun i => by
    rw [Fp, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, ← integral_Iic_eq_integral_Iio,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr
        (Real.exp_le_exp.mpr (by nlinarith)))]
  have h1 := log_cv b θ hε ξ fun x => ∑ i ∈ Finset.range n,
    Real.sqrt ε * lc (2 * b + 1) k * (lgP (2 * b + 1) k).coeff i * x ^ i
  rw [integral_finsetSum _ fun i _ => ((we_pow_int b i).integrableOn).const_mul _] at h1
  have h2 : ∫ x in Set.Iic ξ, lps (2 * b + 1) θ ε k x = ∫ x in Set.Iic ξ,
      lW (2 * b + 1) (θ + ε * x) * ∑ i ∈ Finset.range n, Real.sqrt ε * lc (2 * b + 1) k *
        (lgP (2 * b + 1) k).coeff i * Real.exp (θ + ε * x) ^ i := by
    refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
    rw [lps_poly _ θ ε k n hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← mul_right_inj' hε.ne', ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h0, integral_const_mul]
  field_simp

private theorem Fd_der {ψ : ℕ → ℝ → ℝ} {v : ℕ → ℝ} (h : OSys ψ v) (M j : ℕ) (hj : j < 2 * M + 3) :
    ∃ (c g0 g1 : ℝ) (k0 k1 : ℕ), k0 < 2 * M + 2 ∧ k1 < 2 * M + 2 ∧
      (∀ x, HasDerivAt (Fd ψ v M j) (g0 * ψ k0 x + g1 * ψ k1 x) x) ∧
        Tendsto (Fd ψ v M j) atBot (𝓝 c) := by
  rcases Nat.lt_or_ge j (2 * M + 1) with h1 | h1
  · have e : Fd ψ v M j = ψ j := by funext x; simp only [Fd]; rw [ite_eq_left (by omega)]
    refine ⟨0, v j / 2, -(v (j + 1) / 2), j - 1, j + 1, by omega, by omega, fun x => ?_, ?_⟩
    · rw [e]; exact h.der' j x
    · rw [e]; exact (h.dec j).lim.2
  · obtain h2 | h2 : j = 2 * M + 1 ∨ j = 2 * M + 2 := by omega
    · subst h2
      set α := v (2 * M + 2) * (∫ x, ψ (2 * M + 2) x) / 4
      have e : Fd ψ v M (2 * M + 1) = fun x => ψ (2 * M + 1) x +
          (α - v (2 * M + 2) / 2 * Jt (ψ (2 * M + 2)) x) := by
        funext x; simp only [Fd]; rw [ite_eq_right (by omega), ite_true]
      refine ⟨0 + (α - v (2 * M + 2) / 2 * ∫ x, ψ (2 * M + 2) x), v (2 * M + 1) / 2, 0, 2 * M, 0,
        by omega, by omega, fun x => ?_, ?_⟩
      · rw [e]
        refine ((h.der' (2 * M + 1) x).add (((hasDerivAt_Jt (h.dec (2 * M + 2)) x).const_mul
          (v (2 * M + 2) / 2)).const_sub α)).congr_deriv ?_
        simp only [dps, Nat.add_sub_cancel]; ring
      · rw [e]
        exact (h.dec _).lim.2.add (((Jt_lim (h.dec _)).2.const_mul _).const_sub α)
    · subst h2
      set β := 1 / ∫ x, ψ (2 * M + 2) x
      have e : Fd ψ v M (2 * M + 2) = fun x => ψ (2 * M + 2) x +
          (β - v (2 * M + 3) / 2 * Jt (ψ (2 * M + 3)) x) := by
        funext x; simp only [Fd]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨0 + (β - v (2 * M + 3) / 2 * ∫ x, ψ (2 * M + 3) x), v (2 * M + 2) / 2, 0, 2 * M + 1,
          0,
        by omega, by omega, fun x => ?_, ?_⟩
      · rw [e]
        refine ((h.der' (2 * M + 2) x).add (((hasDerivAt_Jt (h.dec (2 * M + 3)) x).const_mul
          (v (2 * M + 3) / 2)).const_sub β)).congr_deriv ?_
        simp only [dps, show 2 * M + 2 - 1 = 2 * M + 1 by omega]; ring
      · rw [e]
        exact (h.dec _).lim.2.add (((Jt_lim (h.dec _)).2.const_mul _).const_sub β)

/-- The dual basis lies in the span of the primitives of the powers. -/
private theorem Fd_span (b M : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ → ℕ → ℝ, ∀ j < 2 * M + 3,
    ∀ t ξ, ξ ≤ t → Fd (lps (2 * b + 1) θ ε) (lv (2 * b + 1) ε) M j ξ =
      ∑ k ∈ Finset.range (2 * M + 3), K k j *
        Fp ((we b).restrict (Set.Iic (Real.exp (θ + ε * t)))) k (Real.exp (θ + ε * ξ)) := by
  have h := lps_sys (2 * b + 1) θ hε
  choose! c g0 g1 k0 k1 h0 h1 hd hl using Fd_der h M
  set co : ℕ → ℕ → ℝ := fun k i =>
      Real.sqrt ε * lc (2 * b + 1) k * (lgP (2 * b + 1) k).coeff i * ε⁻¹
  refine ⟨fun k j => if k = 0 then c j else g0 j * co (k0 j) (k - 1) + g1 j * co (k1 j) (k - 1),
    fun j hj t ξ hξ => ?_⟩
  have i0 := (h.dec (k0 j)).int
  have i1 := (h.dec (k1 j)).int
  have h2 := integral_Iic_of_hasDerivAt_of_tendsto' (a := ξ) (fun x _ => hd j hj x)
    ((i0.const_mul _).add (i1.const_mul _)).integrableOn (hl j hj)
  rw [integral_add (i0.const_mul _).integrableOn (i1.const_mul _).integrableOn, integral_const_mul,
    integral_const_mul, lps_prim b θ hε _ _ (h0 j hj) hξ, lps_prim b θ hε _ _ (h1 j hj) hξ] at h2
  rw [sub_eq_iff_eq_add.mp h2.symm, Finset.sum_range_succ' _ (2 * M + 2)]
  simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  have h3 : Fp ((we b).restrict (Set.Iic (Real.exp (θ + ε * t)))) 0 (Real.exp (θ + ε * ξ)) = 1 := by
    simp [Fp]
  rw [h3, mul_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [co]; ring

/-- **Finite-size identity.** The finite determinant is proportional to a product of two
distribution functions (`Dd_eq_PP` later shows the constant is `1`). -/
private theorem fin_id (b M : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, ∀ t : ℝ,
    Dd (lps (2 * b + 1) θ ε) (lv (2 * b + 1) ε) M t = c *
      ((Measure.pi fun _ : Fin (2 * M + 3) × Fin (2 * M + 3 + (2 * b + 1)) => gaussianReal 0 1).real
        {X | lmx _ _ X ≤ Real.exp (θ + ε * t)} *
      (Measure.pi fun _ : Fin (2 * M + 2) × Fin (2 * M + 2 + (2 * b + 1)) => gaussianReal 0 1).real
        {X | lmx _ _ X ≤ Real.exp (θ + ε * t)}) := by
  obtain ⟨c1, h1, l1⟩ := lam_law (m := 2 * M + 3) (by omega) b
  obtain ⟨c2, h2, l2⟩ := lam_law (m := 2 * M + 2) (by omega) b
  obtain ⟨c3, h3, l3⟩ := gunson (2 * M + 2)
  obtain ⟨K, hK⟩ := Fd_span b M θ hε
  set a := 2 * b + 1
  have h := lps_sys a θ hε
  set Km : Matrix (Fin (2 * M + 3)) (Fin (2 * M + 3)) ℝ := Matrix.of fun k j => K k j
  set L : Matrix (Fin (2 * M + 3)) (Fin (2 * M + 3)) ℝ :=
    Matrix.of fun k i => Real.sqrt ε * lc a k * (lgP a k).coeff i * ε⁻¹
  refine ⟨L.det * Km.det * (c3⁻¹ * (c1⁻¹ * c2⁻¹)), fun t => ?_⟩
  set T := Real.exp (θ + ε * t) with hT
  set ν := (we b).restrict (Set.Iic T) with hν
  have hνi : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν := fun k => (we_pow_int b k).integrableOn
  have hG := l3 ν hνi
  have l1' := l1 T (Real.exp_pos _)
  have l2' := l2 T (Real.exp_pos _)
  rw [← hν] at l1' l2'
  rw [l1', l2']
  have hFi : ∀ i j : ℕ, Integrable (fun x => x ^ i * Fp ν j x) ν := fun i j =>
    (hνi i).mul_bdd (c := 1 + ∫ y, |y ^ (j - 1)| ∂ν) (Fp_meas _).aestronglyMeasurable
      (ae_of_all _ fun x => Fp_bdd hνi j x)
  have hM : 1 - Rm (lps a θ ε) (lv a ε) M t = L * (Matrix.of fun i j : Fin (2 * M + 3) =>
      ∫ x, x ^ (i : ℕ) * Fp ν j x ∂ν) * Km := by
    ext k j
    have e1 : (1 - Rm (lps a θ ε) (lv a ε) M t) k j =
        ∫ ξ in Set.Iic t, lps a θ ε k ξ * Fd (lps a θ ε) (lv a ε) M j ξ := by
      have hd := h.dual M (i := k) (j := j) (by omega) (by omega)
      have hi := (h.pdec M k j).int
      have h4 := intervalIntegral.integral_Iic_add_Ioi (b := t) hi.integrableOn hi.integrableOn
      rw [hd] at h4
      simp only [Rm, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Jt, Fin.ext_iff]
      linarith
    rw [e1]
    have e2 : ∫ ξ in Set.Iic t, lps a θ ε k ξ * Fd (lps a θ ε) (lv a ε) M j ξ =
        ∫ ξ in Set.Iic t, lW a (θ + ε * ξ) * (∑ i ∈ Finset.range (2 * M + 3),
          ∑ l ∈ Finset.range (2 * M + 3), Real.sqrt ε * lc a k * (lgP a k).coeff i * K l j *
            (Real.exp (θ + ε * ξ) ^ i * Fp ν l (Real.exp (θ + ε * ξ)))) := by
      refine setIntegral_congr_fun measurableSet_Iic fun ξ hξ => ?_
      rw [hK j j.2 t ξ hξ, lps_poly a θ ε k _ k.2, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e3 := log_cv b θ hε t fun x => ∑ i ∈ Finset.range (2 * M + 3),
          ∑ l ∈ Finset.range (2 * M + 3), Real.sqrt ε * lc a k * (lgP a k).coeff i * K l j *
            (x ^ i * Fp ν l x)
    rw [e2, ← mul_right_inj' hε.ne']
    refine e3.symm.trans ?_
    rw [← hT, ← hν, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      (hFi i l).const_mul _]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, L, Km, Matrix.of_apply]
    rw [Finset.sum_comm, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => (hFi i l).const_mul _, Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    field_simp
  rw [Dd, hM, Matrix.det_mul, Matrix.det_mul]
  have h5 : (Matrix.of fun i j : Fin (2 * M + 3) => ∫ x, x ^ (i : ℕ) * Fp ν j x ∂ν).det =
      c3⁻¹ * ((∫ x : Fin (2 * M + 3) → ℝ, |(Matrix.vandermonde x).det| ∂(Measure.pi fun _ => ν)) *
      (∫ y : Fin (2 * M + 2) → ℝ, |(Matrix.vandermonde y).det| ∂(Measure.pi fun _ => ν))) := by
    refine (eq_inv_mul_iff_mul_eq₀ h3).mpr hG.symm
  rw [h5]
  change L.det * (c3⁻¹ * (_ * _)) * Km.det = _
  field_simp

private theorem ExpB.smul {g : ℝ → ℝ} (hg : ExpB g) (u : ℝ) : ExpB fun x => u * g x := by
  refine ⟨continuous_const.mul hg.1, fun t => ?_⟩
  obtain ⟨C, hC, h⟩ := hg.2 t
  refine ⟨|u| * C, by positivity, fun z hz => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg u)

private theorem Hk_smul {g : ℝ → ℝ} (hg : ExpB g) (u t : ℝ) : Hk (fun x =>
    u * g x) t = u • Hk g t := by
  have h := Kop_lin (hg.good t) (hg.good t) (u - 1)
  have e : (fun x y => shk g t x y + (u - 1) * shk g t x y) = shk (fun x => u * g x) t := by
    funext x y; simp only [shk]; ring
  rw [e] at h
  simp only [Hk]
  rw [h]; module

private theorem vec_smul {g : ℝ → ℝ} (hg : ExpB g) (u t : ℝ) : vec (fun x =>
    u * g x) t = u • vec g t := by
  ext x
  rw [vec_apply (hg.smul u), FunLike.coe_smul, Pi.smul_apply, vec_apply hg,
    smul_eq_mul]

/-- The edge operators do not depend on the normalisation of the three functions. -/
private theorem kop_scale {A0 A1 A2 : ℝ → ℝ} (h0 : ExpB A0) (h1 : ExpB A1) (h2 : ExpB A2) {u : ℝ}
    (hu : u ≠ 0) (c0 c1 α β t : ℝ) :
    kop (fun x => u * A0 x) (fun x => u * A1 x) (fun x => u * A2 x) (c0 / u ^ 2) (c1 / u ^ 2)
      (α / u) (β / u) t = kop A0 A1 A2 c0 c1 α β t ∧
    kve (fun x => u * A0 x) (fun x => u * A1 x) (fun x => u * A2 x) (c0 / u ^ 2) (c1 / u ^ 2)
      (α / u) (β / u) t = kve A0 A1 A2 c0 c1 α β t := by
  have hl : ∀ {A : ℝ → ℝ} (_ : ExpB A), lamg (fun x => u * A x) t = u • lamg A t := fun {A} hA => by
    ext f; simp [lamg, Hk_smul hA]
  constructor
  · ext f x
    simp only [kop, hl h0, hl h1, Hk_smul h1, Hk_smul h2, add_apply,
      smul_apply, mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
      map_smul, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · ext x
    simp only [kve, Hk_smul h1, Hk_smul h2, vec_smul h0, vec_smul h1, vec_smul h2,
      smul_apply, map_smul, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- The product of the distribution functions of two consecutive sizes. -/
private noncomputable def PP (M b : ℕ) (T : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin (2 * M + 3) × Fin (2 * M + 3 + (2 * b + 1)) => gaussianReal 0 1).real
      {X | lmx _ _ X ≤ T} *
    (Measure.pi fun _ : Fin (2 * M + 2) × Fin (2 * M + 2 + (2 * b + 1)) => gaussianReal 0 1).real
      {X | lmx _ _ X ≤ T}

/-- The distribution function of the largest eigenvalue tends to one. -/
private theorem lmx_one {m n : ℕ} : Tendsto (fun T : ℝ =>
    (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1).real {X | lmx _ _ X ≤ T}) atTop (𝓝 1) :=
        by
  set P := Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1
  have h1 : Tendsto (fun T : ℝ =>
      P {X | lmx m n X ≤ T}) atTop (𝓝 (P (⋃ T : ℝ, {X | lmx m n X ≤ T}))) :=
    tendsto_measure_iUnion_atTop fun s t hst X hX => le_trans (show lmx m n X ≤ s from hX) hst
  have h2 : (⋃ T : ℝ, {X | lmx m n X ≤ T}) = Set.univ :=
    Set.eq_univ_of_forall fun X =>
        Set.mem_iUnion.mpr ⟨lmx m n X, show lmx m n X ≤ lmx m n X from le_refl _⟩
  rw [h2, measure_univ] at h1
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1

/-- The largest eigenvalue is at most the trace. -/
private theorem lmx_le_tr {m n : ℕ} (X : Fin m × Fin n → ℝ) : lmx m n X ≤ ∑ j, ∑ i, X (i, j) ^ 2 :=
    by
  refine Real.iSup_le (fun v => Finset.sum_le_sum fun j _ => ?_)
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => X (i, j)) (fun i => v.1 i)
  have h1 : ∑ i, v.1 i ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v.1
    rw [v.2] at this
    simpa using this.symm
  rwa [h1, mul_one] at h

private theorem lmx_pos {m n : ℕ} {T : ℝ} (hT : 0 < T) :
    0 < (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1).real {X | lmx _ _ X ≤ T} := by
  set P := Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ : ℝ, 0 < δ ∧ (n * m : ℝ) * δ ^ 2 ≤ T := by
    refine ⟨Real.sqrt (T / (n * m + 1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsub : (Set.univ.pi fun _ : Fin m × Fin n => Set.Icc (-δ) δ) ⊆ {X | lmx _ _ X ≤ T} := by
    intro X hX
    refine (lmx_le_tr X).trans (le_trans ?_ hδT)
    calc ∑ j, ∑ i, X (i, j) ^ 2 ≤ ∑ _j : Fin n, ∑ _i : Fin m, δ ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
            sq_le_sq' (hX (i, j) (Set.mem_univ _)).1 (hX (i, j) (Set.mem_univ _)).2
      _ = _ := by simp; ring
  refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))) (measure_ne_top _ _)
  rw [Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ h => ?_)
  have h1 := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h
  rw [Real.volume_Icc] at h1
  have := ENNReal.ofReal_eq_zero.mp h1
  linarith

private theorem PP_mono (M b : ℕ) : Monotone (PP M b) := by
  intro s t hst
  have h : ∀ {m n : ℕ}, (Measure.pi fun _ : Fin m × Fin n =>
      gaussianReal 0 1).real {X | lmx _ _ X ≤ s} ≤
      (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1).real {X | lmx _ _ X ≤ t} :=
          fun {m n} =>
    measureReal_mono fun X hX => le_trans (show lmx _ _ X ≤ s from hX) hst
  exact mul_le_mul h h measureReal_nonneg measureReal_nonneg

/-- The finite determinant equals the product of the two distribution functions. -/
private theorem Dd_eq_PP (b M : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Dd (lps (2 * b + 1) θ ε) (lv (2 * b + 1) ε) M t = PP M b (Real.exp (θ + ε * t)) := by
  obtain ⟨c, hc⟩ := fin_id b M θ hε
  have h1 := (lps_sys (2 * b + 1) θ hε).Dd_lim M
  have h2 : Tendsto (fun t : ℝ => Real.exp (θ + ε * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hε))
  have h3 : Tendsto (fun t => c * PP M b (Real.exp (θ + ε * t))) atTop (𝓝 (c * (1 * 1))) :=
    ((lmx_one.comp h2).mul (lmx_one.comp h2)).const_mul c
  have h4 : c = 1 := by
    have := tendsto_nhds_unique (h1.congr hc) h3
    linarith
  rw [hc t, h4, one_mul]; rfl

/-- **Edge limit of the product of two consecutive distribution functions.** -/
private theorem PP_edge {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hai : Tendsto (fun s => q s * airyG s) atTop (𝓝 1))
    {M b : ℕ → ℕ} {P Q e ε : ℕ → ℝ}
    (h : EPar (fun n => 2 * M n + 2) (fun n => 2 * b n + 1) P Q e ε)
    (s : ℝ) (hi1 : IntegrableOn q (Set.Ioi s))
    (hi2 : IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s)) :
    Tendsto (fun n => PP (M n) (b n) (Real.exp (Real.log ((P n + Q n) ^ 2) + ε n * s))) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2)))) := by
  set θ : ℕ → ℝ := fun n => Real.log ((P n + Q n) ^ 2)
  set a : ℕ → ℕ := fun n => 2 * b n + 1 with ha
  have hsys := fun n => lps_sys (a n) (θ n) (h.hε0 n)
  set u : ℕ → ℝ := fun n => Real.sqrt (ε n * (P n * Q n)) with hu
  have hu0 : ∀ n, 0 < u n := fun n => Real.sqrt_pos.mpr (mul_pos (h.hε0 n) (h.w0 n))
  have hv : ∀ n, lv (a n) (ε n) (2 * M n + 2) = u n ^ 2 := fun n => by
    rw [hu, Real.sq_sqrt (mul_pos (h.hε0 n) (h.w0 n)).le, lv]
    congr 1
    have h1 := h.hq2 n
    have h2 := h.hp2 n
    push_cast at h1 h2
    have : (((2 * M n + 2 : ℕ) : ℝ)) * ((2 * M n + 2 : ℕ) + (a n : ℝ)) = (P n * Q n) ^ 2 := by
      rw [mul_pow, h1, h2]; simp only [ha]; push_cast; ring
    rw [this, Real.sqrt_sq (h.w0 n).le]
  obtain ⟨C0, C1, C2⟩ :=
      Ck_lim (N := fun n => 2 * M n + 2) (a := a) h.hN (fun n => by omega) h.hp h.hq
    h.hq2 h.hp2
  have hM1 : Tendsto (fun n => M n + 1) atTop atTop := by
    have := h.hN
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [this.eventually_ge_atTop (2 * c)] with n hn
    omega
  have hkap := kap_lim (N := fun n => 2 * M n + 2) (a := a) (b := b) (M := fun n => M n + 1)
    (θ := θ) (ε := ε) (p := P) (q := Q) hM1 (fun n => by ring) (fun n => rfl) (fun n =>
        by omega) h.hp h.hq
    h.hq2 h.hp2 h.hε0
  set J : ℕ → ℝ := fun n => ∫ x, lps (a n) (θ n) (ε n) (2 * M n + 2) x
  have hJ : ∀ n, 0 < J n := fun n => (hsys n).even (M n + 1)
  have hkap' : Tendsto (fun n => u n * J n) atTop (𝓝 2) := hkap
  have hv3 : Tendsto (fun n => lv (a n) (ε n) (2 * M n + 3) / u n ^ 2) atTop (𝓝 1) := by
    have c1 : Tendsto (fun n => 1 + 1 / ((2 * M n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp h.hN).const_add 1
    have hNa : Tendsto (fun n => 2 * M n + 2 + a n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) h.hN
    have c2 : Tendsto (fun n => 1 + 1 / ((2 * M n + 2 + a n : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hNa).const_add 1
    have c3 := (Real.continuous_sqrt.tendsto _).comp (c1.mul c2)
    norm_num only [add_zero, mul_one, Real.sqrt_one] at c3
    refine c3.congr fun n => ?_
    have hε := h.hε0 n
    rw [← hv n, lv, lv, mul_div_mul_left _ _ hε.ne', ← Real.sqrt_div (by positivity)]
    simp only [Function.comp]
    congr 1
    push_cast
    field_simp
    ring
  have key := edge_airy hq hq_ode hai
    (D := fun n => Dd (lps (a n) (θ n) (ε n)) (lv (a n) (ε n)) (M n))
    (A0 := fun n x => u n * lps (a n) (θ n) (ε n) (2 * M n + 1) x)
    (A1 := fun n x => u n * lps (a n) (θ n) (ε n) (2 * M n + 2) x)
    (A2 := fun n x => u n * lps (a n) (θ n) (ε n) (2 * M n + 3) x)
    (c0 := fun n => lv (a n) (ε n) (2 * M n + 2) / u n ^ 2)
    (c1 := fun n => lv (a n) (ε n) (2 * M n + 3) / u n ^ 2)
    (α := fun n => lv (a n) (ε n) (2 * M n + 2) * J n / 4 / u n)
    (β := fun n => 1 / J n / u n)
    (fun n => ((hsys n).ex _).smul _) (fun n => ((hsys n).ex _).smul _) (fun n =>
        ((hsys n).ex _).smul _)
    (fun t0 η hη => h.airy_edge (k := fun n => 2 * M n + 1) (fun n => by omega)
      (fun n => by omega) C0 t0 hη)
    (fun t0 η hη => h.airy_edge (k := fun n => 2 * M n + 2) (fun n => by omega)
      (fun n => by omega) C1 t0 hη)
    (fun t0 η hη => h.airy_edge (k := fun n => 2 * M n + 3) (fun n => by omega)
      (fun n => by omega) C2 t0 hη)
    ?_ hv3 ?_ ?_ ?_ ?_ ?_ s hi1 hi2
  · refine key.congr fun n => ?_
    exact Dd_eq_PP (b n) (M n) (θ n) (h.hε0 n) s
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [hv n, div_self (pow_pos (hu0 n) 2).ne']
  · have h1 := hkap'.div_const 4
    norm_num only at h1
    refine h1.congr fun n => ?_
    have := (hu0 n).ne'
    rw [hv n]; field_simp
  · have h1 := hkap'.inv₀ two_ne_zero
    rw [← one_div] at h1
    refine h1.congr fun n => ?_
    have := (hu0 n).ne'
    have := (hJ n).ne'
    field_simp
  · refine Eventually.of_forall fun n t => ?_
    rw [Dd_eq_PP (b n) (M n) (θ n) (h.hε0 n) t]
    exact mul_pos (lmx_pos (Real.exp_pos _)) (lmx_pos (Real.exp_pos _))
  · refine Eventually.of_forall fun n t r hr => ?_
    obtain ⟨k1, k2⟩ := kop_scale ((hsys n).ex (2 * M n + 1)) ((hsys n).ex (2 * M n + 2))
      ((hsys n).ex (2 * M n + 3)) (hu0 n).ne' (lv (a n) (ε n) (2 * M n + 2))
      (lv (a n) (ε n) (2 * M n + 3)) (lv (a n) (ε n) (2 * M n + 2) * J n / 4) (1 / J n) t
    rw [k1, k2] at hr
    exact (hsys n).Dd_der (M n) hr
  · exact Eventually.of_forall fun n => (hsys n).Dd_lim (M n)

/-- Coordinates of a product measure along an injection. -/
private theorem pi_inj {ι κ : Type} [Fintype ι] [Fintype κ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ι → κ} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : κ → ℝ) i => x (f i)) (Measure.pi fun _ => ν) (Measure.pi fun _ =>
        ν) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply _, ?_⟩
  have h1 := (iIndepFun_pi (μ := fun _ : κ => ν) (X := fun _ x => x)
    (fun _ => measurable_id.aemeasurable)).precomp hf
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp h1
  refine h2.trans ?_
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : κ => ν) (f i)).map_eq

/-- The largest eigenvalue through the bilinear form of the matrix. -/
private theorem lmx_iff {m n : ℕ} (X : Fin m × Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) : lmx m n X ≤ T ↔
    ∀ (v : Fin m → ℝ) (w : Fin n → ℝ), (∑ i, ∑ j, X (i, j) * v i * w j) ^ 2 ≤
      T * ((∑ i, v i ^ 2) * ∑ j, w j ^ 2) := by
  have hsw : ∀ (v : Fin m → ℝ) (w : Fin n → ℝ), ∑ i, ∑ j, X (i, j) * v i * w j =
      ∑ j, (∑ i, X (i, j) * v i) * w j := fun v w => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hn : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ^ 2 = ∑ i, v i ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]; simp
  constructor
  · intro h v w
    have hbdd : BddAbove (Set.range fun v : {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1} =>
        ∑ j, (∑ i, X (i, j) * v.1 i) ^ 2) := by
      refine ⟨∑ j, ∑ i, X (i, j) ^ 2, ?_⟩
      rintro _ ⟨v, rfl⟩
      refine Finset.sum_le_sum fun j _ => ?_
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => X (i, j)) (fun i => v.1 i)
      rwa [← hn v.1, v.2, one_pow, mul_one] at h
    have hv : ∑ j, (∑ i, X (i, j) * v i) ^ 2 ≤ T * ∑ i, v i ^ 2 := by
      set V : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
      have hV : ∑ i, v i ^ 2 = ‖V‖ ^ 2 := (hn V).symm
      by_cases h0 : V = 0
      · have : ∀ i, v i = 0 := fun i => congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin m) =>
          (u : Fin m → ℝ)) h0) i
        simp [this]
      · have hp : 0 < ‖V‖ := norm_pos_iff.mpr h0
        have h1 := (le_ciSup hbdd ⟨‖V‖⁻¹ • V, by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']⟩).trans h
        have h2 : ∑ j, (∑ i, X (i, j) * (‖V‖⁻¹ • V) i) ^ 2 =
            (‖V‖⁻¹) ^ 2 * ∑ j, (∑ i, X (i, j) * v i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_pow, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          change X (i, j) * (‖V‖⁻¹ * v i) = _
          ring
        simp only at h1
        rw [h2, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
        rw [hV]; linarith
    rw [hsw]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ∑ i, X (i, j) * v i) w).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · intro h
    refine Real.iSup_le (fun v => ?_) hT
    set S := ∑ j, (∑ i, X (i, j) * v.1 i) ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 := h (fun i => v.1 i) (fun j => ∑ i, X (i, j) * v.1 i)
    rw [hsw, ← hn v.1, v.2, one_pow, one_mul] at h1
    have h2 : ∑ j, (∑ i, X (i, j) * v.1 i) * (∑ i, X (i, j) * v.1 i) = S :=
      Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [h2] at h1
    rcases hS0.eq_or_lt with h3 | h3
    · rw [← h3]; exact hT
    · nlinarith

/-- The distribution function of the largest eigenvalue. -/
private noncomputable def PL (m n : ℕ) (T : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1).real {X | lmx m n X ≤ T}

private theorem PL_nonneg (m n : ℕ) (T : ℝ) : 0 ≤ PL m n T := measureReal_nonneg

private theorem PL_swap (m n : ℕ) {T : ℝ} (hT : 0 ≤ T) : PL m n T = PL n m T := by
  have h := pi_inj (gaussianReal 0 1) (f := fun p : Fin m × Fin n => (p.2, p.1))
    (fun p q h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hm : MeasurableSet {X : Fin m × Fin n → ℝ | lmx m n X ≤ T} := by
    have : {X : Fin m × Fin n → ℝ | lmx m n X ≤ T} = ⋂ (v : Fin m → ℝ), ⋂ (w : Fin n → ℝ),
        {X | (∑ i, ∑ j, X (i, j) * v i * w j) ^ 2 ≤ T * ((∑ i, v i ^ 2) * ∑ j, w j ^ 2)} := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact lmx_iff X hT
    rw [this]
    refine IsClosed.measurableSet (isClosed_iInter fun v => isClosed_iInter fun w => ?_)
    exact isClosed_le (by fun_prop) continuous_const
  rw [PL, PL, measureReal_def, measureReal_def, ← h.measure_preimage hm.nullMeasurableSet]
  congr 2
  ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [lmx_iff _ hT, lmx_iff _ hT]
  constructor
  · intro H v w
    have := H w v
    rw [Finset.sum_comm] at this
    rw [mul_comm (∑ i, v i ^ 2)]
    refine le_of_eq_of_le ?_ this
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro H v w
    have := H w v
    rw [Finset.sum_comm] at this
    rw [mul_comm (∑ i, v i ^ 2)]
    refine le_of_eq_of_le ?_ this
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem sum_ext {a b : ℕ} (hab : a ≤ b) (g : Fin b → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) (v :
    Fin a → ℝ) :
    ∑ i, g i (if h : (i : ℕ) < a then v ⟨i, h⟩ else 0) = ∑ i, g (Fin.castLE hab i) (v i) := by
  have h1 : ∑ i, g (Fin.castLE hab i) (v i) = ∑ i, (fun i =>
      g i (if h : (i : ℕ) < a then v ⟨i, h⟩ else 0))
      (Fin.castLE hab i) := Finset.sum_congr rfl fun i _ => by simp
  rw [h1]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hab) (Fin.castLE_injective hab).injOn (by simp) ?_
      (by simp)
  intro i _ hi
  have : ¬ (i : ℕ) < a := fun h => hi ⟨⟨i, h⟩, by simp, by ext; simp⟩
  rw [dite_eq_right this, hg]

private theorem PL_anti {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') {T : ℝ} (hT : 0 ≤ T) :
    PL m' n' T ≤ PL m n T := by
  have h := pi_inj (gaussianReal 0 1)
    (f := fun p : Fin m × Fin n => (Fin.castLE hm p.1, Fin.castLE hn p.2))
    (fun p q h => Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst h))
      (Fin.castLE_injective hn (congrArg Prod.snd h)))
  rw [PL, PL, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine le_trans (measure_mono fun X hX => ?_) (h.measure_preimage_le _)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hX ⊢
  rw [lmx_iff _ hT] at hX ⊢
  intro v w
  have h1 := hX (fun i => if h : (i : ℕ) < m then v ⟨i, h⟩ else 0)
    (fun j => if h : (j : ℕ) < n then w ⟨j, h⟩ else 0)
  have e1 := sum_ext hm (fun _ x => x ^ 2) (by simp) v
  have e2 := sum_ext hn (fun _ x => x ^ 2) (by simp) w
  have e3 : ∀ i x, ∑ j, X (i, j) * x * (if h : (j : ℕ) < n then w ⟨j, h⟩ else 0) =
      ∑ j, X (i, Fin.castLE hn j) * x * w j := fun i x =>
    sum_ext hn (fun j y => X (i, j) * x * y) (by simp) w
  have e4 := sum_ext hm (fun i x => ∑ j, X (i, Fin.castLE hn j) * x * w j) (by simp) v
  rw [e1, e2] at h1
  simp only [e3] at h1
  rwa [e4] at h1

/-- Monotone functions converging to a continuous limit converge along convergent arguments. -/
private theorem mono_lim {D : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hmono : ∀ n, Monotone (D n)) (hG :
    Continuous G)
    (h : ∀ t, Tendsto (fun n => D n t) atTop (𝓝 (G t))) {x : ℕ → ℝ} {t : ℝ}
    (hx : Tendsto x atTop (𝓝 t)) : Tendsto (fun n => D n (x n)) atTop (𝓝 (G t)) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[<] t, c < G y :=
      (hG.continuousAt.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hyt⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [(h y).eventually (lt_mem_nhds hy), hx.eventually (lt_mem_nhds hyt)] with n h2 h3
    exact h2.trans_le (hmono n (le_of_lt h3))
  · have h1 : ∀ᶠ y in 𝓝[>] t, G y < c :=
      (hG.continuousAt.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hyt⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [(h y).eventually (gt_mem_nhds hy), hx.eventually (gt_mem_nhds hyt)] with n h2 h3
    exact (hmono n (le_of_lt h3)).trans_lt h2

private theorem log_lim {y ε : ℕ → ℝ} {t : ℝ} (hε : ∀ n, 0 < ε n) (hy : Tendsto y atTop (𝓝 0))
    (h : Tendsto (fun n => y n / ε n) atTop (𝓝 t)) :
    Tendsto (fun n => Real.log (1 + y n) / ε n) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n => 1 + y n) atTop (𝓝 1) := by simpa using hy.const_add 1
  have h2 : Tendsto (fun n => y n / ε n / (1 + y n)) atTop (𝓝 t) := by
    have := h.div h1 one_ne_zero
    rwa [div_one] at this
  have h3 : ∀ᶠ n in atTop, 0 < 1 + y n := h1.eventually (lt_mem_nhds one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h ?_ ?_
  · filter_upwards [h3] with n hn
    have h4 := Real.one_sub_inv_le_log_of_pos hn
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h4) (hε n).le
    field_simp; ring
  · filter_upwards [h3] with n hn
    have h4 := Real.log_le_sub_one_of_pos hn
    exact div_le_div_of_nonneg_right (by linarith) (hε n).le

private theorem one_div_mul_cancel_of {w e : ℝ} (hw : w ≠ 0) (he : e ≠ 0) :
    1 / (w * e) * w * e = 1 := by
  field_simp

/-- Every pair of sizes with bounded ratio gives admissible edge parameters. -/
private theorem mk_EPar {M b : ℕ → ℕ} (hM : Tendsto M atTop atTop) {C : ℝ} (hC : 0 < C)
    (hR : ∀ᶠ n in atTop, ((2 * M n + 2 + (2 * b n + 1) : ℕ) : ℝ) ≤ C * (2 * M n + 2 : ℕ)) :
    ∃ P Q e ε : ℕ → ℝ, EPar (fun n => 2 * M n + 2) (fun n => 2 * b n + 1) P Q e ε := by
  set P : ℕ → ℝ := fun n => Real.sqrt ((2 * M n + 2 + (2 * b n + 1) : ℕ) : ℝ) with hP
  set Q : ℕ → ℝ := fun n => Real.sqrt ((2 * M n + 2 : ℕ) : ℝ) with hQ
  have hQ0 : ∀ n, 0 < Q n := fun n => Real.sqrt_pos.mpr (by positivity)
  have hP0 : ∀ n, 0 < P n := fun n => Real.sqrt_pos.mpr (by positivity)
  have hw : ∀ n, 0 < P n * Q n := fun n => mul_pos (hP0 n) (hQ0 n)
  set x : ℕ → ℝ := fun n => (P n + Q n) ^ 2 / (P n * Q n) ^ 2 with hx
  have hx0 : ∀ n, 0 < x n := fun n =>
      div_pos (pow_pos (add_pos (hP0 n) (hQ0 n)) 2) (pow_pos (hw n) 2)
  set e : ℕ → ℝ := fun n => x n ^ (((3 : ℕ) : ℝ))⁻¹ with he
  have he0 : ∀ n, 0 < e n := fun n => Real.rpow_pos_of_pos (hx0 n) _
  refine ⟨P, Q, e, fun n => 1 / (P n * Q n * e n), ⟨?_, hQ0, fun n => ?_, fun n => ?_, fun n => ?_,
    he0, fun n => ?_, fun n => ?_, ?_⟩⟩
  · exact tendsto_atTop_mono (fun n => by omega) hM
  · exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right _ _)
  · exact Real.sq_sqrt (Nat.cast_nonneg _)
  · exact Real.sq_sqrt (Nat.cast_nonneg _)
  · have : e n ^ 3 = x n := Real.rpow_inv_natCast_pow (hx0 n).le (by norm_num)
    rw [this, hx]
    have h1 := (hP0 n).ne'
    have h2 := (hQ0 n).ne'
    rw [mul_div_cancel₀]
    exact pow_ne_zero 2 (mul_ne_zero h1 h2)
  · exact one_div_mul_cancel_of (hw n).ne' (he0 n).ne'
  · have h1 : ∀ᶠ n in atTop, P n / Q n ≤ Real.sqrt C := by
      filter_upwards [hR] with n hn
      rw [div_le_iff₀ (hQ0 n), hP, hQ]
      simp only
      rw [← Real.sqrt_mul hC.le]
      exact Real.sqrt_le_sqrt hn
    obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le h1).bddAbove_range
    refine ⟨max B 1, by positivity, fun n => ?_⟩
    rw [← div_le_iff₀ (hQ0 n)]
    exact (hB ⟨n, rfl⟩).trans (le_max_left _ _)

/-- A bounded perturbation of a quantity tending to infinity has ratio tending to one. -/
private theorem ratio_one {x y : ℕ → ℝ} (hy : Tendsto y atTop atTop) {K : ℝ}
    (h : ∀ᶠ n in atTop, |x n - y n| ≤ K) : Tendsto (fun n => x n / y n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => (x n - y n) / y n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hy.const_div_atTop K)
    filter_upwards [h, hy.eventually_gt_atTop 0] with n h1 h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have h2 := h1.add_const 1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0] with n h1
  field_simp; ring

/-- Johnstone's threshold. -/
private noncomputable def TJ (m n : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt ((n : ℝ) - 1) + Real.sqrt m) ^ 2 + t * ((Real.sqrt ((n : ℝ) - 1) + Real.sqrt m) *
    (1 / Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt m) ^ (1 / 3 : ℝ))

private theorem shift_div (X S W E t : ℝ) (hW : W ≠ 0) (hE : E ≠ 0) :
    (X - W) * (1 / (W * E)) + t * (S / (W * E)) = ((X + t * S) / W - 1) / E := by
  field_simp
  ring

/-- **Johnstone's centring and scaling agree with the edge scaling.** -/
private theorem scale_lim {m n : ℕ → ℕ} {N a : ℕ → ℕ} {P Q e ε : ℕ → ℝ} (h : EPar N a P Q e ε)
    (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (h1 : ∀ᶠ k in atTop, |((n k : ℝ) + m k) - ((N k + a k : ℕ) + N k)| ≤ 6)
    (h2 : ∀ᶠ k in atTop, |(n k : ℝ) * m k - ((N k + a k : ℕ) : ℝ) * N k| ≤ 3 * ((n k : ℝ) + m k) +
        9)
    (t : ℝ) : (∀ᶠ k in atTop, 0 < TJ (m k) (n k) t) ∧
    Tendsto (fun k =>
        (Real.log (TJ (m k) (n k) t) - Real.log ((P k + Q k) ^ 2)) / ε k) atTop (𝓝 t) := by
  obtain ⟨C, hC, hR⟩ := h.hR
  set x : ℕ → ℝ := fun k => Real.sqrt ((n k : ℝ) - 1) with hx
  set y : ℕ → ℝ := fun k => Real.sqrt (m k) with hy
  set K1 := 4 * (C ^ 2 + 1) + 33 with hK1
  have hK10 : 0 < K1 := by positivity
  have hxy0 : ∀ᶠ k in atTop, 0 < x k ∧ 0 < y k ∧ x k ^ 2 = n k - 1 ∧ y k ^ 2 = m k := by
    filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with k k1 k2
    have k1' : (1 : ℝ) ≤ m k := by exact_mod_cast k1
    have k2' : (2 : ℝ) ≤ n k := by exact_mod_cast k2
    exact ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (by linarith),
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩
  -- the products differ by a bounded amount
  have hprod : ∀ᶠ k in atTop, |x k * y k - P k * Q k| ≤ K1 := by
    filter_upwards [hxy0, h1, h2, h.hN.eventually_ge_atTop 1] with k ⟨hx0, hy0, hx2, hy2⟩ k1 k2 k3
    have hP := h.hp k
    have hQ := h.hq k
    have hP2 := h.hp2 k
    have hQ2 := h.hq2 k
    have hPC : P k ^ 2 ≤ C ^ 2 * Q k ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hP.le (hR k) 2
    have hN1 : (1 : ℝ) ≤ Q k ^ 2 := by rw [hQ2]; exact_mod_cast k3
    have hPQ : Q k ^ 2 ≤ P k * Q k := by nlinarith [h.hqp k]
    rw [← hP2, ← hQ2] at k1 k2
    have e1 : (x k * y k - P k * Q k) * (x k * y k + P k * Q k) =
        (n k : ℝ) * m k - P k ^ 2 * Q k ^ 2 - m k := by
      linear_combination y k ^ 2 * hx2 + (n k - 1 : ℝ) * hy2
    have hmk : (0 : ℝ) ≤ m k := Nat.cast_nonneg _
    have hnk : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    have e2 : |x k * y k - P k * Q k| * (x k * y k + P k * Q k) ≤ 4 * ((n k : ℝ) + m k) + 9 := by
      rw [← abs_of_pos (show 0 < x k * y k + P k * Q k by positivity), ← abs_mul, e1]
      have := abs_le.mp k2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have e3 :
        |x k * y k - P k * Q k| * Q k ^ 2 ≤ |x k * y k - P k * Q k| * (x k * y k + P k * Q k) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hx0 hy0]) (abs_nonneg _)
    have e4 : 4 * ((n k : ℝ) + m k) + 9 ≤ K1 * Q k ^ 2 := by
      have := (abs_le.mp k1).2
      rw [hK1]; nlinarith
    exact le_of_mul_le_mul_right (e3.trans (e2.trans e4)) (by linarith)
  have hsq : ∀ᶠ k in atTop, |(x k + y k) ^ 2 - (P k + Q k) ^ 2| ≤ 7 + 2 * K1 := by
    filter_upwards [hxy0, h1, hprod] with k ⟨hx0, hy0, hx2, hy2⟩ k1 k2
    rw [← h.hp2 k, ← h.hq2 k] at k1
    have e1 : (x k + y k) ^ 2 - (P k + Q k) ^ 2 =
        ((n k : ℝ) + m k - (P k ^ 2 + Q k ^ 2)) - 1 + 2 * (x k * y k - P k * Q k) := by
      linear_combination hx2 + hy2
    rw [e1]
    have := abs_le.mp k1
    have := abs_le.mp k2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmu : Tendsto (fun k => (P k + Q k) ^ 2) atTop atTop := tendsto_atTop_mono h.mu_ge h.qlim
  have hwl : Tendsto (fun k => P k * Q k) atTop atTop :=
    tendsto_atTop_mono (fun k => by nlinarith [h.hqp k, h.hq k]) h.qlim
  have r1 := ratio_one hmu hsq
  have r2 := ratio_one hwl hprod
  set σ : ℕ → ℝ := fun k => (x k + y k) * (1 / x k + 1 / y k) ^ (1 / 3 : ℝ) with hσ
  -- the scales agree
  have hρ3 : Tendsto (fun k => (σ k / ((P k + Q k) ^ 2 * ε k)) ^ 3) atTop (𝓝 1) := by
    have h3 := (r1.pow 2).div r2 one_ne_zero
    norm_num only at h3
    refine h3.congr' ?_
    filter_upwards [hxy0] with k ⟨hx0, hy0, _, _⟩
    have hP := h.hp k
    have hQ := h.hq k
    have hw := h.w0 k
    have hε := h.hε0 k
    have he := h.he k
    have e1 : ((1 / x k + 1 / y k) ^ (1 / 3 : ℝ)) ^ 3 = 1 / x k + 1 / y k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have e2 : ε k ^ 3 * ((P k * Q k) * (P k + Q k) ^ 2) = 1 := by
      rw [← h.h3 k]
      calc _ = (ε k * (P k * Q k) * e k) ^ 3 := by ring
        _ = 1 := by rw [h.hε k, one_pow]
    have e3 : ε k ^ 3 = 1 / ((P k * Q k) * (P k + Q k) ^ 2) := by
      rw [eq_div_iff (by positivity)]; exact e2
    simp only [Pi.div_apply]
    rw [div_pow (σ k)]
    have e4 : σ k ^ 3 = (x k + y k) ^ 3 * (1 / x k + 1 / y k) := by
      rw [← e1, ← mul_pow]
    rw [e4, mul_pow, e3]
    field_simp
    ring
  have hρ : Tendsto (fun k => σ k / ((P k + Q k) ^ 2 * ε k)) atTop (𝓝 1) := by
    have h3 := hρ3.rpow_const (p := (((3 : ℕ) : ℝ))⁻¹) (Or.inr (by positivity))
    rw [Real.one_rpow] at h3
    refine h3.congr' ?_
    filter_upwards [hxy0] with k ⟨hx0, hy0, _, _⟩
    have := h.mu0 k
    have := h.hε0 k
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hinv : Tendsto (fun k => 1 / ((P k + Q k) ^ 2 * ε k)) atTop (𝓝 0) := by
    -- `μ ε = μ / (w e) ≥ 1 / e`
    refine squeeze_zero (fun k => ?_) (fun k => ?_) h.e_lim
    · have := h.mu0 k
      have := h.hε0 k
      positivity
    · have h3 := h.mu0 k
      have h4 := h.hε0 k
      have h5 := h.he k
      rw [div_le_iff₀ (by positivity), ← h.hε k]
      have := mul_le_mul_of_nonneg_left (h.w_le k) (mul_pos h4 h5).le
      linarith
  set z : ℕ → ℝ := fun k => TJ (m k) (n k) t / (P k + Q k) ^ 2 - 1 with hz
  have hzε : Tendsto (fun k => z k / ε k) atTop (𝓝 t) := by
    have h3 : Tendsto (fun k => ((x k + y k) ^ 2 - (P k + Q k) ^ 2) * (1 / ((P k + Q k) ^ 2 * ε k)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k => (7 + 2 * K1) * (1 / ((P k + Q k) ^ 2 * ε k))) ?_
        (by simpa using hinv.const_mul (7 + 2 * K1))
      filter_upwards [hsq] with k hk
      have := h.mu0 k
      have := h.hε0 k
      rw [norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((P k + Q k) ^ 2 * ε k))]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    have h4 := h3.add (hρ.const_mul t)
    rw [zero_add, mul_one] at h4
    refine h4.congr fun k => ?_
    exact shift_div _ _ _ _ _ (h.mu0 k).ne' (h.hε0 k).ne'
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have h3 := hzε.mul h.eps_lim
    rw [mul_zero] at h3
    exact h3.congr fun k => div_mul_cancel₀ _ (h.hε0 k).ne'
  have hpos : ∀ᶠ k in atTop, 0 < TJ (m k) (n k) t := by
    filter_upwards [hz0.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with k hk
    have h3 : 0 < TJ (m k) (n k) t / (P k + Q k) ^ 2 := by simp only [hz] at hk; linarith
    exact (div_pos_iff_of_pos_right (h.mu0 k)).mp h3
  refine ⟨hpos, (log_lim h.hε0 hz0 hzε).congr' ?_⟩
  filter_upwards [hpos] with k hk
  rw [← Real.log_div hk.ne' (h.mu0 k).ne']
  congr 2
  simp only [hz]; ring

/-- The product of consecutive distribution functions at Johnstone's threshold. -/
private theorem PP_J {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hai : Tendsto (fun s => q s * airyG s) atTop (𝓝 1))
    (hi1 : ∀ s, IntegrableOn q (Set.Ioi s))
    (hi2 : ∀ s, IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s))
    (hcont : Continuous fun s => ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2))
    {m n M b : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (hM : Tendsto M atTop atTop) {C : ℝ} (hC : 0 < C)
    (hR : ∀ᶠ k in atTop, ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ) ≤ C * (2 * M k + 2 : ℕ))
    (h1 : ∀ᶠ k in atTop, |((n k : ℝ) + m k) - ((2 * M k + 2 + (2 * b k + 1) : ℕ) +
      ((2 * M k + 2 : ℕ) : ℝ))| ≤ 6)
    (h2 : ∀ᶠ k in atTop, |(n k : ℝ) * m k - ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ) *
      (2 * M k + 2 : ℕ)| ≤ 3 * ((n k : ℝ) + m k) + 9) (t : ℝ) :
    (∀ᶠ k in atTop, 0 < TJ (m k) (n k) t) ∧
    Tendsto (fun k => PP (M k) (b k) (TJ (m k) (n k) t)) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)))) := by
  obtain ⟨P, Q, e, ε, h⟩ := mk_EPar hM hC hR
  obtain ⟨hpos, hlim⟩ := scale_lim h hm hn h1 h2 t
  refine ⟨hpos, ?_⟩
  have h3 :=
      mono_lim (D := fun k s => PP (M k) (b k) (Real.exp (Real.log ((P k + Q k) ^ 2) + ε k * s)))
    (fun k s s' hs => PP_mono _ _ (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hs (h.hε0 k).le])))
    (G := fun s => Real.exp (-∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2)))
    (Real.continuous_exp.comp hcont.neg)
    (fun s => PP_edge hq hq_ode hai h s (hi1 s) (hi2 s)) hlim
  refine h3.congr' ?_
  filter_upwards [hpos] with k hk
  have := (h.hε0 k).ne'
  rw [mul_div_cancel₀ _ this, add_sub_cancel, Real.exp_log hk]

private theorem PP_eq (M b : ℕ) (T : ℝ) : PP M b T =
    PL (2 * M + 3) (2 * M + 3 + (2 * b + 1)) T * PL (2 * M + 2) (2 * M + 2 + (2 * b + 1)) T := rfl

/-- **The limit law of the largest eigenvalue.** -/
private theorem PL_lim {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hai : Tendsto (fun s => q s * airyG s) atTop (𝓝 1))
    (hi1 : ∀ s, IntegrableOn q (Set.Ioi s))
    (hi2 : ∀ s, IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s))
    (hcont : Continuous fun s => ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2))
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {γ : ℝ} (hγ : 1 ≤ γ) (hratio : Tendsto (fun k => (n k : ℝ) / m k) atTop (𝓝 γ)) (t : ℝ) :
    Tendsto (fun k => PL (m k) (n k) (TJ (m k) (n k) t)) atTop
      (𝓝 (Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)))) := by
  set lo : ℕ → ℕ := fun k => min (m k) (n k) with hlo
  set hi : ℕ → ℕ := fun k => max (m k) (n k) with hhi
  have hlt : Tendsto lo atTop atTop := tendsto_atTop.mpr fun c => by
    filter_upwards [hm.eventually_ge_atTop c, hn.eventually_ge_atTop c] with k h1 h2
    exact le_min h1 h2
  have hlohi : ∀ k, lo k ≤ hi k := fun k => min_le_max
  have hsum : ∀ k, (n k : ℝ) + m k = hi k + lo k := fun k => by
    have : n k + m k = hi k + lo k := by simp only [hlo, hhi]; omega
    exact_mod_cast this
  have hpr : ∀ k, (n k : ℝ) * m k = hi k * lo k := fun k => by
    have : n k * m k = hi k * lo k := by
      simp only [hlo, hhi]; rw [mul_comm, max_mul_min]
    exact_mod_cast this
  -- bounded ratio
  have hbd : ∀ᶠ k in atTop, (hi k : ℝ) ≤ (γ + 1) * lo k := by
    filter_upwards [hratio.eventually (gt_mem_nhds (show γ < γ + 1 by linarith)),
      hratio.eventually (lt_mem_nhds (show 1 / 2 < γ by linarith)), hm.eventually_ge_atTop 1]
      with k k1 k2 k3
    have hm0 : (0 : ℝ) < m k := by exact_mod_cast k3
    rw [div_lt_iff₀ hm0] at k1
    rw [lt_div_iff₀ hm0] at k2
    have hn0 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    rcases le_total (m k) (n k) with h | h
    · rw [hhi, hlo]; simp only [max_eq_right h, min_eq_left h]; exact k1.le
    · rw [hhi, hlo]; simp only [max_eq_left h, min_eq_right h]; nlinarith
  have near : ∀ {M b : ℕ → ℕ}, (∀ᶠ k in atTop, 2 * M k + 2 ≤ lo k + 3 ∧ lo k ≤ 2 * M k + 2 + 3 ∧
      2 * M k + 2 + (2 * b k + 1) ≤ hi k + 3 ∧ hi k ≤ 2 * M k + 2 + (2 * b k + 1) + 3) →
      (∀ᶠ k in atTop, 0 < TJ (m k) (n k) t) ∧ Tendsto (fun k =>
          PP (M k) (b k) (TJ (m k) (n k) t)) atTop
        (𝓝 (Real.exp (-∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)))) := by
    intro M b h
    have hM : Tendsto M atTop atTop := by
      refine tendsto_atTop.mpr fun c => ?_
      filter_upwards [h, hlt.eventually_ge_atTop (2 * c + 5)] with k hk k1
      omega
    refine PP_J hq hq_ode hai hi1 hi2 hcont hm hn hM (C :=
        4 * (γ + 1) + 3) (by positivity) ?_ ?_ ?_ t
    · filter_upwards [h, hbd] with k ⟨k1, k2, k3, k4⟩ k5
      have k2' : (lo k : ℝ) ≤ (2 * M k + 2 : ℕ) + 3 := by exact_mod_cast k2
      have k3' : ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ) ≤ hi k + 3 := by exact_mod_cast k3
      have k6 : (2 : ℝ) ≤ (2 * M k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * M k + 2)
      nlinarith
    · filter_upwards [h] with k ⟨k1, k2, k3, k4⟩
      rw [hsum k, abs_le]
      have k1' : ((2 * M k + 2 : ℕ) : ℝ) ≤ lo k + 3 := by exact_mod_cast k1
      have k2' : (lo k : ℝ) ≤ (2 * M k + 2 : ℕ) + 3 := by exact_mod_cast k2
      have k3' : ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ) ≤ hi k + 3 := by exact_mod_cast k3
      have k4' : (hi k : ℝ) ≤ (2 * M k + 2 + (2 * b k + 1) : ℕ) + 3 := by exact_mod_cast k4
      constructor <;> linarith
    · filter_upwards [h] with k ⟨k1, k2, k3, k4⟩
      rw [hsum k, hpr k]
      have k1' : ((2 * M k + 2 : ℕ) : ℝ) ≤ lo k + 3 := by exact_mod_cast k1
      have k2' : (lo k : ℝ) ≤ (2 * M k + 2 : ℕ) + 3 := by exact_mod_cast k2
      have k3' : ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ) ≤ hi k + 3 := by exact_mod_cast k3
      have k4' : (hi k : ℝ) ≤ (2 * M k + 2 + (2 * b k + 1) : ℕ) + 3 := by exact_mod_cast k4
      set A : ℝ := ((2 * M k + 2 + (2 * b k + 1) : ℕ) : ℝ)
      set B : ℝ := ((2 * M k + 2 : ℕ) : ℝ)
      have hA : |(hi k : ℝ) - A| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hB : |(lo k : ℝ) - B| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hh : (0 : ℝ) ≤ hi k := Nat.cast_nonneg _
      have hl : (0 : ℝ) ≤ lo k := Nat.cast_nonneg _
      have e1 : (hi k : ℝ) * lo k - A * B = hi k * (lo k - B) + lo k * (hi k - A) -
          (hi k - A) * (lo k - B) := by ring
      rw [e1]
      refine (abs_sub _ _).trans (le_trans (add_le_add_left (abs_add_le _ _) _) ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hl]
      have m1 := mul_le_mul_of_nonneg_left hB hh
      have m2 := mul_le_mul_of_nonneg_left hA hl
      have m3 : |(hi k : ℝ) - A| * |(lo k : ℝ) - B| ≤ 3 * 3 :=
        mul_le_mul hA hB (abs_nonneg _) (by norm_num)
      linarith
  obtain ⟨hpos, U⟩ := near (M := fun k => lo k / 2 - 2)
    (b := fun k => (hi k - 2 * (lo k / 2 - 2) - 4) / 2) (by
      filter_upwards [hlt.eventually_ge_atTop 10] with k hk
      have := hlohi k
      omega)
  obtain ⟨-, L⟩ := near (M := fun k => lo k / 2) (b := fun k => (hi k - 2 * (lo k / 2)) / 2) (by
      filter_upwards [hlt.eventually_ge_atTop 10] with k hk
      have := hlohi k
      omega)
  have hsym : ∀ k T, 0 ≤ T → PL (m k) (n k) T = PL (lo k) (hi k) T := fun k T hT => by
    rcases le_total (m k) (n k) with h | h
    · simp only [hhi, hlo, max_eq_right h, min_eq_left h]
    · simp only [hhi, hlo, max_eq_left h, min_eq_right h]; exact PL_swap _ _ hT
  have hsqr : Tendsto (fun k => PL (m k) (n k) (TJ (m k) (n k) t) ^ 2) atTop
      (𝓝 (Real.exp (-∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L U ?_ ?_
    · filter_upwards [hpos] with k hk
      have := hlohi k
      rw [PP_eq, hsym k _ hk.le, sq]
      have h1 := PL_anti (m := lo k) (n := hi k) (m' := 2 * (lo k / 2) + 2)
        (n' := 2 * (lo k / 2) + 2 + (2 * ((hi k - 2 * (lo k / 2)) / 2) + 1)) (by omega)
            (by omega) hk.le
      have h2 := PL_anti (m := lo k) (n := hi k) (m' := 2 * (lo k / 2) + 3)
        (n' := 2 * (lo k / 2) + 3 + (2 * ((hi k - 2 * (lo k / 2)) / 2) + 1)) (by omega)
            (by omega) hk.le
      exact mul_le_mul h2 h1 (PL_nonneg _ _ _) (PL_nonneg _ _ _)
    · filter_upwards [hpos, hlt.eventually_ge_atTop 10] with k hk k1
      have := hlohi k
      rw [PP_eq, hsym k _ hk.le, sq]
      have h1 := PL_anti (m' := lo k) (n' := hi k) (m := 2 * (lo k / 2 - 2) + 2)
        (n := 2 * (lo k / 2 - 2) + 2 + (2 * ((hi k - 2 * (lo k / 2 - 2) - 4) / 2) + 1))
        (by omega) (by omega) hk.le
      have h2 := PL_anti (m' := lo k) (n' := hi k) (m := 2 * (lo k / 2 - 2) + 3)
        (n := 2 * (lo k / 2 - 2) + 3 + (2 * ((hi k - 2 * (lo k / 2 - 2) - 4) / 2) + 1))
        (by omega) (by omega) hk.le
      exact mul_le_mul h2 h1 (PL_nonneg _ _ _) (PL_nonneg _ _ _)
  have h3 := (Real.continuous_sqrt.tendsto _).comp hsqr
  rw [show Real.sqrt (Real.exp (-∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2))) =
    Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)) by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at h3
  exact h3.congr fun k => Real.sqrt_sq (PL_nonneg _ _ _)

private theorem tendsto_measure_le_of_close {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (L L' : ∀ k, Ω k → ℝ) {F : ℝ → ℝ} (hF : Continuous F)
    (hL : ∀ t, Tendsto (fun k => P k {ω | L k ω ≤ t}) atTop (𝓝 (ENNReal.ofReal (F t)))) (s : ℝ)
    (hclose : ∀ δ > 0, ∃ B : ∀ k, Set (Ω k), Tendsto (fun k => P k (B k)) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ ω, ω ∉ B k →
        (L' k ω ≤ s → L k ω ≤ s + δ) ∧ (L k ω ≤ s - δ → L' k ω ≤ s)) :
    Tendsto (fun k => P k {ω | L' k ω ≤ s}) atTop (𝓝 (ENNReal.ofReal (F s))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hc : Tendsto (fun δ => ENNReal.ofReal (F (s - δ))) (𝓝 0) (𝓝 (ENNReal.ofReal (F s))) :=
      (ENNReal.continuous_ofReal.comp (hF.comp (by fun_prop))).tendsto' _ _ (by simp)
    obtain ⟨δ, hδa, hδ⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds ha)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    obtain ⟨B, hB, hk⟩ := hclose δ hδ
    have hlim := ENNReal.Tendsto.sub (hL (s - δ)) hB (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hδa), hk] with k h₁ h₂
    refine h₁.trans_le (tsub_le_iff_right.2 ((measure_mono fun ω hω => ?_).trans
      (measure_union_le _ _)))
    by_cases hb : ω ∈ B k
    · exact Or.inr hb
    · exact Or.inl ((h₂ ω hb).2 hω)
  · have hc : Tendsto (fun δ => ENNReal.ofReal (F (s + δ))) (𝓝 0) (𝓝 (ENNReal.ofReal (F s))) :=
      (ENNReal.continuous_ofReal.comp (hF.comp (by fun_prop))).tendsto' _ _ (by simp)
    obtain ⟨δ, hδa, hδ⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds ha)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    obtain ⟨B, hB, hk⟩ := hclose δ hδ
    have hlim := (hL (s + δ)).add hB
    rw [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hδa), hk] with k h₁ h₂
    refine ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _)).trans_lt h₁
    by_cases hb : ω ∈ B k
    · exact Or.inr hb
    · exact Or.inl ((h₂ ω hb).1 hω)

private theorem memLp_sq_gaussian : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) ((4 : ℕ) : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top 4)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (h.integrable_norm_pow (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [← pow_mul, Even.pow_abs (by decide)]

private theorem integral_sq_gaussian : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem trace_deviation {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : ι => gaussianReal 0 1)
        {M | c ≤ |∑ i, M i ^ 2 - (Fintype.card ι : ℝ)|} ≤
      ENNReal.ofReal (Fintype.card ι * Var[fun x => x ^ 2; gaussianReal 0 1] / c ^ 2) := by
  have hp (i : ι) : MemLp (fun M : ι → ℝ => M i ^ 2) 2 (Measure.pi fun _ => gaussianReal 0 1) :=
    memLp_sq_gaussian.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (fun M : ι → ℝ => ∑ i, M i ^ 2) 2 (Measure.pi fun _ => gaussianReal 0 1) :=
    memLp_finsetSum _ fun i _ => hp i
  have hE : ∫ M : ι → ℝ, ∑ i, M i ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) =
      Fintype.card ι := by
    rw [integral_finsetSum _ fun i _ => (hp i).integrable one_le_two]
    have h1 (i : ι) : ∫ M : ι → ℝ, M i ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 1 :=
      (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
        (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans integral_sq_gaussian
    simp [h1]
  have hV := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x ^ 2)
    fun _ => memLp_sq_gaussian
  have hf : (∑ i : ι, fun M : ι → ℝ => M i ^ 2) = fun M => ∑ i, M i ^ 2 := by
    ext M
    simp
  rw [hf] at hV
  have h := meas_ge_le_variance_div_sq hs hc
  rw [hE, hV] at h
  simpa using h

private theorem center_div_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 / ((a + b) * (1 / a + 1 / b) ^ (1 / 3 : ℝ)) =
      a * b * (1 / a + 1 / b) ^ (2 / 3 : ℝ) := by
  have hr : 0 < 1 / a + 1 / b := by positivity
  have h : (1 / a + 1 / b) ^ (2 / 3 : ℝ) * (1 / a + 1 / b) ^ (1 / 3 : ℝ) = 1 / a + 1 / b := by
    rw [← Real.rpow_add hr]
    norm_num
  rw [div_eq_iff (by positivity)]
  calc (a + b) ^ 2 = a * b * (a + b) * (1 / a + 1 / b) := by field_simp; ring
    _ = _ := (congrArg (a * b * (a + b) * ·) h.symm).trans (by ring)

private theorem tendsto_scale {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) (C : ℝ) :
    Tendsto (fun k => (C + (√((n k : ℝ) - 1) + √(m k)) ^ 2 /
      ((√((n k : ℝ) - 1) + √(m k)) * (1 / √((n k : ℝ) - 1) + 1 / √(m k)) ^ (1 / 3 : ℝ))) ^ 2 /
        ((m k : ℝ) * n k)) atTop (𝓝 0) := by
  have hm' : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ha : Tendsto (fun k => √((n k : ℝ) - 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) hn')
  have hb : Tendsto (fun k => √(m k : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hm'
  have hr : Tendsto (fun k => (1 / √((n k : ℝ) - 1) + 1 / √(m k : ℝ)) ^ (2 / 3 : ℝ)) atTop
      (𝓝 0) := by
    have h := (ha.inv_tendsto_atTop.add hb.inv_tendsto_atTop).rpow_const
      (p := (2 / 3 : ℝ)) (Or.inr (by norm_num))
    simpa [one_div, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)] using h
  have hN : Tendsto (fun k => 2 * C ^ 2 / ((m k : ℝ) * n k)) atTop (𝓝 0) :=
    (hm'.atTop_mul_atTop₀ hn').const_div_atTop _
  have hU := hN.add ((hr.pow 2).const_mul 2)
  norm_num at hU
  refine squeeze_zero' (.of_forall fun k => by positivity) ?_ hU
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with k h₁ h₂
  have h₁' : (1 : ℝ) ≤ m k := by exact_mod_cast h₁
  have h₂' : (2 : ℝ) ≤ n k := by exact_mod_cast h₂
  have ha0 : 0 < √((n k : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < √(m k : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [center_div_scale ha0 hb0]
  have ha2 : √((n k : ℝ) - 1) ^ 2 = n k - 1 := Real.sq_sqrt (by linarith)
  have hb2 : √(m k : ℝ) ^ 2 = m k := Real.sq_sqrt (by linarith)
  norm_num only [one_div] at *
  generalize (√((n k : ℝ) - 1))⁻¹ + (√(m k : ℝ))⁻¹ = r at *
  generalize r ^ (2 / 3 : ℝ) = ρ at *
  have hpos : 0 < (m k : ℝ) * n k := by positivity
  rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  have hab : (√((n k : ℝ) - 1) * √(m k : ℝ) * ρ) ^ 2 ≤ ρ ^ 2 * (m k * n k) := by
    rw [mul_pow, mul_pow, ha2, hb2]
    nlinarith [mul_nonneg (sq_nonneg ρ) (by linarith : (0 : ℝ) ≤ m k)]
  nlinarith [sq_nonneg (C - √((n k : ℝ) - 1) * √(m k : ℝ) * ρ)]

private theorem ratio_shift {l T N c σ s δ : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hc : 0 ≤ c) (hδ : 0 < δ)
    (h : |T - N| < N * δ / (|s| + 2 * δ + c / σ)) :
    ((N * l / T - c) / σ ≤ s → (l - c) / σ ≤ s + δ) ∧
      ((l - c) / σ ≤ s - δ → (N * l / T - c) / σ ≤ s) := by
  obtain ⟨y, rfl⟩ : ∃ y, c = y * σ := ⟨c / σ, (div_mul_cancel₀ _ hσ.ne').symm⟩
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left hc hσ
  rw [mul_div_cancel_right₀ _ hσ.ne', lt_div_iff₀ (by positivity)] at h
  have h₀ := abs_nonneg (T - N)
  have hT : 0 < T := by
    have : |T - N| < N / 2 := by
      by_contra! hge
      nlinarith [mul_nonneg h₀ (abs_nonneg s), mul_nonneg h₀ hy]
    linarith [neg_abs_le (T - N)]
  have hkey : |(T - N) * (s + y)| ≤ N * δ := by
    rw [abs_mul]
    have : |s + y| ≤ |s| + y := (abs_add_le s y).trans_eq (by rw [abs_of_nonneg hy])
    nlinarith [mul_le_mul_of_nonneg_left this h₀, mul_nonneg h₀ hδ.le]
  obtain ⟨hk₁, hk₂⟩ := abs_le.1 hkey
  constructor
  · intro hl
    rw [div_le_iff₀ hσ, sub_le_iff_le_add, div_le_iff₀ hT] at hl
    rw [div_le_iff₀ hσ, sub_le_iff_le_add]
    refine le_of_mul_le_mul_left ?_ hN
    nlinarith [mul_le_mul_of_nonneg_right hk₂ hσ.le]
  · intro hl
    rw [div_le_iff₀ hσ, sub_le_iff_le_add] at hl
    rw [div_le_iff₀ hσ, sub_le_iff_le_add, div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_right hk₁ hσ.le, mul_le_mul_of_nonneg_left hl hN.le]

/-- **Trace normalization keeps the limit law.** Let `m k, n k → ∞` and let `M` have independent
standard Gaussian entries over `Fin (m k) × Fin (n k)`. Write `λ₁ = sup_{‖v‖ = 1} ‖Mᵀ v‖²` for the
largest eigenvalue of `M Mᵀ`, `μ_k = (√(n - 1) + √m)²` and
`σ_k = (√(n - 1) + √m) (1/√(n - 1) + 1/√m)^{1/3}`. If `F` is continuous and
`P((λ₁ - μ_k) / σ_k ≤ t) → F t` for every `t`, then `P((L' - μ_k) / σ_k ≤ s) → F s` for the
trace-normalized eigenvalue `L' = m n λ₁ / Σᵢⱼ Mᵢⱼ²`.

This is the step from Johnstone's theorem to Theorem 2 of N. Patterson, A. L. Price and D. Reich,
"Population structure and eigenanalysis", PLoS Genet. 2 (2006), e190. -/
private theorem tendsto_of_unnormalized
    (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hL : ∀ t, Tendsto (fun k =>
        (Measure.pi fun _ : Fin (m k) × Fin (n k) => gaussianReal 0 1)
          {M | ((⨆ v : {v : EuclideanSpace ℝ (Fin (m k)) // ‖v‖ = 1},
                ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2) -
              (Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) ^ 2) /
            ((Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) *
              (1 / Real.sqrt ((n k : ℝ) - 1) + 1 / Real.sqrt (m k)) ^ (1 / 3 : ℝ)) ≤ t})
        atTop (𝓝 (ENNReal.ofReal (F t))))
    (s : ℝ) :
    Tendsto (fun k =>
        (Measure.pi fun _ : Fin (m k) × Fin (n k) => gaussianReal 0 1)
          {M | ((((m k : ℝ) * (n k : ℝ) *
            (⨆ v : {v : EuclideanSpace ℝ (Fin (m k)) // ‖v‖ = 1},
              ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2)) /
            (∑ i, ∑ j, M (i, j) ^ 2)) -
              (Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) ^ 2) /
            ((Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) *
              (1 / Real.sqrt ((n k : ℝ) - 1) + 1 / Real.sqrt (m k)) ^ (1 / 3 : ℝ)) ≤ s})
        atTop (𝓝 (ENNReal.ofReal (F s))) := by
  refine tendsto_measure_le_of_close _ _ _ hF hL s fun δ hδ => ?_
  let R : ℕ → ℝ := fun k => |s| + 2 * δ + (√((n k : ℝ) - 1) + √(m k)) ^ 2 /
    ((√((n k : ℝ) - 1) + √(m k)) * (1 / √((n k : ℝ) - 1) + 1 / √(m k)) ^ (1 / 3 : ℝ))
  have hR (k : ℕ) : 0 < R k := by positivity
  refine ⟨fun k => {M | (m k : ℝ) * n k * δ / R k ≤ |∑ i, M i ^ 2 - (m k : ℝ) * n k|}, ?_, ?_⟩
  · have hlim := ENNReal.tendsto_ofReal ((tendsto_scale hm hn (|s| + 2 * δ)).const_mul
      (Var[fun x => x ^ 2; gaussianReal 0 1] / δ ^ 2))
    rw [mul_zero, ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with k h₁ h₂
    have h₁' : (0 : ℝ) < m k := by exact_mod_cast h₁
    have h₂' : (0 : ℝ) < n k := by exact_mod_cast h₂
    have hRk := hR k
    have h := trace_deviation (ι := Fin (m k) × Fin (n k))
      (c := (m k : ℝ) * n k * δ / R k) (by positivity)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change _ = _ * (R k ^ 2 / _)
    field_simp
  · filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with k h₁ h₂ M hM
    have h₁' : (1 : ℝ) ≤ m k := by exact_mod_cast h₁
    have h₂' : (2 : ℝ) ≤ n k := by exact_mod_cast h₂
    have ha0 : 0 < √((n k : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
    have hb0 : 0 < √(m k : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hM' : |∑ i, M i ^ 2 - (m k : ℝ) * n k| < (m k : ℝ) * n k * δ / R k := not_le.1 hM
    rw [Fintype.sum_prod_type] at hM'
    exact ratio_shift (by positivity) (by positivity) (by positivity) hδ hM'

private theorem abs_le_exp_of_airy {q : ℝ → ℝ}
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) :
    ∀ᶠ x in atTop, 1 ≤ x ∧ |q x| ≤ 2 * Real.exp (-x) := by
  filter_upwards [hq_airy.abs.eventually (gt_mem_nhds (show |(1 : ℝ)| < 2 by norm_num)),
    eventually_ge_atTop (9 / 4 : ℝ)] with x hx h
  refine ⟨by linarith, ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have h3 : x ≤ 2 / 3 * x ^ (3 / 2 : ℝ) := by
    have h4 : 3 / 2 ≤ √x := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    nlinarith
  have hw : Real.exp x ≤ 2 * √Real.pi * x ^ (1 / 4 : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) :=
    calc Real.exp x ≤ 1 * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) := by
          rw [one_mul]
          exact Real.exp_le_exp.2 h3
      _ ≤ _ := by
          gcongr
          nlinarith
  rw [abs_mul, abs_of_pos ((Real.exp_pos x).trans_le hw)] at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos x)]
  exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hx.le

private theorem integrableOn_of_abs_le_exp {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ x in atTop, |f x| ≤ 4 * Real.exp (-x)) (s : ℝ) : IntegrableOn f (Set.Ioi s) := by
  refine integrable_of_isBigO_exp_neg one_pos hf.continuousOn (.of_bound 4 ?_)
  filter_upwards [h] with x hx
  simpa [abs_of_pos (Real.exp_pos _)] using hx

private theorem continuous_integral_Ioi {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ s, IntegrableOn f (Set.Ioi s)) : Continuous fun s => ∫ x in Set.Ioi s, f x := by
  have he : (fun s => ∫ x in Set.Ioi s, f x) =
      fun s => (∫ x in Set.Ioi 0, f x) - ∫ x in (0 : ℝ)..s, f x := by
    funext s
    rw [← intervalIntegral.integral_interval_add_Ioi (h 0) (h s)]
    ring
  rw [he]
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0)

private theorem tracyWidom_decay {q : ℝ → ℝ} (hq : Continuous q)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) :
    (∀ s, IntegrableOn q (Set.Ioi s)) ∧ (∀ s, IntegrableOn (fun x => x * q x ^ 2) (Set.Ioi s)) ∧
      ∀ s, IntegrableOn (fun x => q x ^ 2) (Set.Ioi s) := by
  have hq_exp := abs_le_exp_of_airy hq_airy
  have hsq : ∀ᶠ x in atTop, x * q x ^ 2 ≤ 4 * Real.exp (-x) ∧ q x ^ 2 ≤ x * q x ^ 2 := by
    filter_upwards [hq_exp] with x hx
    have h1 : q x ^ 2 ≤ (2 * Real.exp (-x)) ^ 2 := sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2
    have h2 : x * Real.exp (-x) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
      linarith [Real.add_one_le_exp x]
    refine ⟨?_, le_mul_of_one_le_left (sq_nonneg _) hx.1⟩
    calc x * q x ^ 2 ≤ x * (2 * Real.exp (-x)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hx.1])
      _ = 4 * Real.exp (-x) * (x * Real.exp (-x)) := by ring
      _ ≤ 4 * Real.exp (-x) := mul_le_of_le_one_right (by positivity) h2
  have hi₁ := integrableOn_of_abs_le_exp hq (hq_exp.mono fun x hx =>
    hx.2.trans (by linarith [Real.exp_pos (-x)]))
  have hi₂ := integrableOn_of_abs_le_exp (f := fun x => x * q x ^ 2) (by fun_prop) (by
    filter_upwards [hsq] with x hx
    rw [abs_of_nonneg ((sq_nonneg _).trans hx.2)]
    exact hx.1)
  have hi₃ := integrableOn_of_abs_le_exp (f := fun x => q x ^ 2) (by fun_prop) (by
    filter_upwards [hsq] with x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hx.2.trans hx.1)
  exact ⟨hi₁, hi₂, hi₃⟩

private theorem tracyWidom_parts {q : ℝ → ℝ} (hq : Continuous q)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) :
    (∀ s, IntegrableOn q (Set.Ioi s)) ∧
      ∀ s, IntegrableOn (fun x => (x - s) * q x ^ 2) (Set.Ioi s) := by
  obtain ⟨hi₁, hi₂, hi₃⟩ := tracyWidom_decay hq hq_airy
  refine ⟨hi₁, fun s => ((hi₂ s).sub ((hi₃ s).const_mul s)).congr (.of_forall fun x => ?_)⟩
  simp only [Pi.sub_apply]
  ring

private theorem tracyWidom_exponent {q : ℝ → ℝ} (hq : Continuous q)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) :
    (∀ s, IntegrableOn (fun x => q x + (x - s) * q x ^ 2) (Set.Ioi s)) ∧
      Continuous fun s => ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2) := by
  obtain ⟨hi₁, hi₂, hi₃⟩ := tracyWidom_decay hq hq_airy
  have he (s : ℝ) : (fun x => q x + (x - s) * q x ^ 2) =
      fun x => (q x + x * q x ^ 2) - s * q x ^ 2 := by
    funext x
    ring
  have hsum (s : ℝ) : IntegrableOn (fun x => q x + x * q x ^ 2) (Set.Ioi s) :=
    (hi₁ s).add (hi₂ s)
  refine ⟨fun s => he s ▸ (hsum s).sub ((hi₃ s).const_mul s), ?_⟩
  have hint (s : ℝ) : ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2) =
      (∫ x in Set.Ioi s, (q x + x * q x ^ 2)) - s * ∫ x in Set.Ioi s, q x ^ 2 := by
    rw [he s, integral_sub (hsum s) ((hi₃ s).const_mul s), integral_const_mul]
  simp_rw [hint]
  exact (continuous_integral_Ioi (by fun_prop) hsum).sub
    (continuous_id.mul (continuous_integral_Ioi (by fun_prop) hi₃))

/-- The centered and scaled largest eigenvalue has the limit law `F₁`. -/
private theorem unnormalized_lim (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1))
    (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (γ : ℝ) (hγ : 1 ≤ γ) (hratio : Tendsto (fun k => (n k : ℝ) / m k) atTop (𝓝 γ)) (t : ℝ) :
    Tendsto (fun k =>
        (Measure.pi fun _ : Fin (m k) × Fin (n k) => gaussianReal 0 1)
          {M | ((⨆ v : {v : EuclideanSpace ℝ (Fin (m k)) // ‖v‖ = 1},
                ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2) -
              (Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) ^ 2) /
            ((Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) *
              (1 / Real.sqrt ((n k : ℝ) - 1) + 1 / Real.sqrt (m k)) ^ (1 / 3 : ℝ)) ≤ t})
        atTop (𝓝 (ENNReal.ofReal
          (Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2))))) := by
  have hc : Continuous q := hq.continuous
  obtain ⟨hint, hcont⟩ := tracyWidom_exponent hc hq_airy
  obtain ⟨hi1, hi2⟩ := tracyWidom_parts hc hq_airy
  have h := ENNReal.tendsto_ofReal
    (PL_lim hq hq_ode hq_airy hi1 hi2 hcont hm hn hγ hratio t)
  refine h.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with k k1 k2
  have k1' : (1 : ℝ) ≤ m k := by exact_mod_cast k1
  have k2' : (2 : ℝ) ≤ n k := by exact_mod_cast k2
  have hx : 0 < Real.sqrt ((n k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hy : 0 < Real.sqrt (m k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [PL, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq]
  rw [div_le_iff₀ (by positivity), sub_le_iff_le_add', TJ, lmx]

end WantedExt.Biology.TraceNormalizedWishartWanted

@[expose] public section

namespace WantedExt.Biology.TraceNormalizedWishartWanted

open Filter MeasureTheory ProbabilityTheory Topology

/--
**Tracy–Widom limit of the trace-normalized largest Wishart eigenvalue.** Let `q` be the
Hastings–McLeod solution of Painlevé II (`q'' = s q + 2 q³` with
`q(s) · 2 √π s^{1/4} e^{(2/3) s^{3/2}} → 1` as `s → ∞`), as in Johnstone's Tracy–Widom limit
(`MathlibExt.Probability.TracyWidomWanted.johnstone_largest_eigenvalue_tracyWidom`). Let
`m k, n k → ∞` with `n k / m k → γ ≥ 1`, and let `M` have independent standard Gaussian entries
(`Measure.pi` of `gaussianReal 0 1` over `Fin (m k) × Fin (n k)`). Write `λ₁` for the largest
eigenvalue of `X = M Mᵀ`, as `sup_{‖v‖ = 1} ‖Mᵀ v‖²`, and `L' = m n λ₁ / Σᵢ λᵢ` with the trace
`Σᵢ λᵢ = Σᵢⱼ Mᵢⱼ²`. Then for every `s`, the function `x ↦ q x + (x - s) q x ²` is integrable on
`(s, ∞)` and `P((L' - μ_k) / σ_k ≤ s) → F₁(s) = exp (-(1/2) ∫ₛ^∞ (q x + (x - s) q x ²) dx)` with
Johnstone's `μ_k = (√(n - 1) + √m)²` and `σ_k = (√(n - 1) + √m) (1/√(n - 1) + 1/√m)^{1/3}`.

The case `γ = 1` is included: Patterson, Price and Reich state the limit for `γ > 1`, and the
page's argument covers `γ = 1` as well. The corresponding limit for the unnormalized eigenvalue
is Johnstone's theorem applied to `Mᵀ`; it is the input of the proof, not a conclusion here.

Source: N. Patterson, A. L. Price and D. Reich, "Population structure and eigenanalysis",
PLoS Genet. 2 (2006), e190, Theorem 2, https://doi.org/10.1371/journal.pgen.0020190;
I. M. Johnstone, Ann. Statist. 29 (2001), 295–327, Theorem 1.1; Tracy–Widom (1996) for `F₁`;
Hastings–McLeod (1980) for `q`.
-/
public theorem trace_normalized_largest_eigenvalue_tracyWidom
    (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1))
    (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (γ : ℝ) (hγ : 1 ≤ γ) (hratio : Tendsto (fun k => (n k : ℝ) / m k) atTop (𝓝 γ))
    (s : ℝ) :
    IntegrableOn (fun x => q x + (x - s) * q x ^ 2) (Set.Ioi s) ∧
      Tendsto (fun k =>
        (Measure.pi fun _ : Fin (m k) × Fin (n k) => gaussianReal 0 1)
          {M | ((((m k : ℝ) * (n k : ℝ) *
            (⨆ v : {v : EuclideanSpace ℝ (Fin (m k)) // ‖v‖ = 1},
              ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2)) /
            (∑ i, ∑ j, M (i, j) ^ 2)) -
              (Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) ^ 2) /
            ((Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) *
              (1 / Real.sqrt ((n k : ℝ) - 1) + 1 / Real.sqrt (m k)) ^ (1 / 3 : ℝ)) ≤ s})
        atTop
        (𝓝 (ENNReal.ofReal
          (Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2))))) := by
  refine ⟨(tracyWidom_exponent hq.continuous hq_airy).1 s, ?_⟩
  have hcont := (tracyWidom_exponent hq.continuous hq_airy).2
  exact tendsto_of_unnormalized m n hm hn
    (fun t => Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, (q x + (x - t) * q x ^ 2)))
    (Real.continuous_exp.comp (continuous_const.mul hcont))
    (fun t => unnormalized_lim q hq hq_ode hq_airy m n hm hn γ hγ hratio t) s

end WantedExt.Biology.TraceNormalizedWishartWanted
