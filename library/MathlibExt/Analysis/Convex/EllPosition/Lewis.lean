/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Determinant
public import MathlibExt.Analysis.Convex.EllPosition.Body
public import MathlibExt.Analysis.Convex.EllPosition.Gaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lewis' lemma: the `ℓ`-position

For a symmetric convex body `K` in a finite-dimensional real inner product space `E` and a
linear map `A`, let `ℓ(A) = (∫ gauge K (A x)² dγ(x))^{1/2}`, where `γ` is the standard Gaussian
measure. This file proves:

* `ℓ` is a seminorm on `E →L[ℝ] E`, bounded above and below by multiples of the operator norm;
* **Lewis' lemma**: `ℓ` attains its minimum on the maps of determinant one, and at a minimizer
  `A` every linear map `S` satisfies `tr S · ℓ(A) ≤ n · ℓ(A S)`, `n = dim E`.

## References

* D. R. Lewis, *Ellipsoids defined by Banach ideal norms*,
  Mathematika 26 (1979) (not read; unverified).
* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989, Chapter 3 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Filter Topology Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section L2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An elementary inequality: if `X ≤ (1 + λ) a + (1 + λ⁻¹) b` for every `λ > 0`, then
`X ≤ (√a + √b)²`. -/
private theorem le_sq_sqrt_add_sqrt_of_forall {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ (1 + l) * a + (1 + l⁻¹) * b) :
    X ≤ (√a + √b) ^ 2 := by
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  have hsq : (√a + √b) ^ 2 = a + b + 2 * (√a * √b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := ε / (2 * (√a + √b) + 1) with hδ
  have hden : 0 < 2 * (√a + √b) + 1 := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have hl : 0 < (√b + δ) / (√a + δ) := by positivity
  have key := h _ hl
  have ha' : a / (√a + δ) ≤ √a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt ha, mul_nonneg hsa hδpos.le]
  have hb' : b / (√b + δ) ≤ √b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt hb, mul_nonneg hsb hδpos.le]
  have h1 : a * ((√b + δ) / (√a + δ)) ≤ √a * (√b + δ) := by
    rw [show a * ((√b + δ) / (√a + δ)) = a / (√a + δ) * (√b + δ) by ring]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h2 : b * ((√b + δ) / (√a + δ))⁻¹ ≤ √b * (√a + δ) := by
    rw [show b * ((√b + δ) / (√a + δ))⁻¹ = b / (√b + δ) * (√a + δ) by rw [inv_div]; ring]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have hε' : δ * (√a + √b) < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  calc X ≤ (1 + (√b + δ) / (√a + δ)) * a + (1 + ((√b + δ) / (√a + δ))⁻¹) * b := key
    _ = a + b + a * ((√b + δ) / (√a + δ)) + b * ((√b + δ) / (√a + δ))⁻¹ := by ring
    _ ≤ a + b + √a * (√b + δ) + √b * (√a + δ) := by linarith
    _ = (√a + √b) ^ 2 + δ * (√a + √b) := by rw [hsq]; ring
    _ < (√a + √b) ^ 2 + ε := by linarith

/-- **The triangle inequality in $L^2$, in a dominated form.** Let $\mu$ be a measure on a
measurable space and $f, g, h$ real functions such that $f^2$, $g^2$ and $h^2$ are integrable with
respect to $\mu$ and $|h| \le |f| + |g|$ holds $\mu$-almost everywhere. Then $\bigl(\int h^2 \,
d\mu\bigr)^{1/2} \le \bigl(\int f^2 \, d\mu\bigr)^{1/2} + \bigl(\int g^2 \, d\mu\bigr)^{1/2}$. -/
theorem _root_.MeasureTheory.sqrt_integral_sq_le_add {f g h : α → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hh : Integrable (fun x ↦ h x ^ 2) μ) (hle : ∀ᵐ x ∂μ, |h x| ≤ |f x| + |g x|) :
    √(∫ x, h x ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) := by
  have ha : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hb : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt (le_sq_sqrt_add_sqrt_of_forall ha hb fun l hl ↦ ?_)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul _)
    (hg.const_mul _)]
  refine integral_mono_ae hh ((hf.const_mul _).add (hg.const_mul _)) ?_
  filter_upwards [hle] with x hlex
  have h1 : h x ^ 2 ≤ (|f x| + |g x|) ^ 2 := by
    rw [← sq_abs (h x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlex 2
  have h2 : 2 * (|f x| * |g x|) ≤ l * |f x| ^ 2 + l⁻¹ * |g x| ^ 2 := by
    have hl' : 0 < l⁻¹ := inv_pos.2 hl
    have : 0 ≤ l⁻¹ * (l * |f x| - |g x|) ^ 2 := by positivity
    have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    nlinarith [this, hll]
  rw [← sq_abs (f x), ← sq_abs (g x)]
  nlinarith [h1, h2]

end L2

section EllGauss

/-- **The $\ell$-norm with respect to the standard Gaussian measure.** Let $E$ be a
finite-dimensional real inner product space with an arbitrary $\sigma$-algebra, $\gamma$ the
standard Gaussian measure on $E$ (the image of the standard Gaussian measure on $\mathbb{R}^n$,
where $n = \dim E$, under the map $(c_1, \dots, c_n) \mapsto c_1 e_1 + \dots + c_n e_n$ for an
orthonormal basis $e_1, \dots, e_n$ of $E$ fixed once and for all; an image measure is taken to be
$0$ when the map is not almost everywhere measurable; for the Borel $\sigma$-algebra, $\gamma$ is
the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$), and $K \subseteq E$
any set. For a continuous linear map $A : E \to E$ this is $\ell^\gamma_K(A) = \bigl(\int_E \lVert
Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the
gauge of $K$ (taken to be $0$ when no dilate $tK$ with $t > 0$ contains $y$, so that for
$K = \emptyset$ the gauge is identically $0$). The integral is a Bochner integral, so the value is
$0$ when the integrand is not integrable. For the Borel $\sigma$-algebra the value is $\sqrt{2\pi}$
times the $\ell$-norm $\bigl(\int_E \lVert Ax\rVert_K^2 \, e^{-\pi\lVert x\rVert^2} \,
dx\bigr)^{1/2}$, where $dx$ is the Lebesgue measure above. When $K$ is a symmetric convex body,
$\lVert\cdot\rVert_K$ is a norm on $E$, and $\ell^\gamma_K(A)$ is the $\ell$-norm of $A$ viewed as
an operator from the Euclidean space $E$ into the normed space $(E, \lVert\cdot\rVert_K)$.

Source: G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University
Press, 1989, Chapter 3 (not read; unverified). -/
noncomputable def ellGauss (K : Set E) (A : E →L[ℝ] E) : ℝ :=
  √(∫ x, gauge K (A x) ^ 2 ∂(stdGaussian E))

variable {K : Set E}

omit [BorelSpace E] in
/-- **Nonnegativity of the Gaussian $\ell$-norm.** Let $E$ be a finite-dimensional real inner
product space with an arbitrary $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the
image of the standard Gaussian measure on $\mathbb{R}^n$, where $n = \dim E$, under the map
$(c_1, \dots, c_n) \mapsto c_1 e_1 + \dots + c_n e_n$ for an orthonormal basis $e_1, \dots, e_n$ of
$E$ fixed once and for all; an image measure is taken to be $0$ when the map is not almost
everywhere measurable; for the Borel $\sigma$-algebra, $\gamma$ is the probability measure with
density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the Lebesgue measure that gives the
unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ any set. For every continuous
linear map $A : E \to E$, $\bigl(\int_E \lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2} \ge 0$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$ when no dilate
$tK$ with $t > 0$ contains $y$). -/
theorem ellGauss_nonneg (A : E →L[ℝ] E) : 0 ≤ ellGauss K A := Real.sqrt_nonneg _

namespace IsSymmBody

variable (hK : IsSymmBody K)
include hK

/-- **Gaussian integrability of the squared gauge.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$), and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. For every continuous linear map $A : E \to E$, the
function $x \mapsto \lVert Ax\rVert_K^2$ is integrable with respect to $\gamma$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$ when no dilate
$tK$ with $t > 0$ contains $y$). -/
theorem integrable_gauge_comp_sq (A : E →L[ℝ] E) :
    Integrable (fun x ↦ gauge K (A x) ^ 2) (stdGaussian E) := by
  obtain ⟨r, hr, hball⟩ := hK.exists_ball_subset
  refine (integrable_norm_sq_stdGaussian.const_mul ((‖A‖ / r) ^ 2)).mono'
    ((hK.continuous_gauge.comp A.continuous).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1 : gauge K (A x) ≤ ‖A‖ / r * ‖x‖ := by
    calc gauge K (A x) ≤ ‖A x‖ / r := gauge_le_norm_div hr hball _
      _ ≤ ‖A‖ * ‖x‖ / r := by gcongr; exact A.le_opNorm x
      _ = ‖A‖ / r * ‖x‖ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc gauge K (A x) ^ 2 ≤ (‖A‖ / r * ‖x‖) ^ 2 := pow_le_pow_left₀ (gauge_nonneg _) h1 2
    _ = (‖A‖ / r) ^ 2 * ‖x‖ ^ 2 := by ring

/-- **Triangle inequality for the Gaussian $\ell$-norm.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$), and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. For a linear map $A : E \to E$ write $\ell(A) =
\bigl(\int_E \lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2}$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$. Then
$\ell(A + B) \le \ell(A) + \ell(B)$ for all continuous linear maps $A, B$. -/
theorem ellGauss_add_le (A B : E →L[ℝ] E) :
    ellGauss K (A + B) ≤ ellGauss K A + ellGauss K B :=
  sqrt_integral_sq_le_add (hK.integrable_gauge_comp_sq A) (hK.integrable_gauge_comp_sq B)
    (hK.integrable_gauge_comp_sq (A + B)) <| ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (gauge_nonneg _), abs_of_nonneg (gauge_nonneg _),
        abs_of_nonneg (gauge_nonneg _)]
      exact hK.gauge_add_le (A x) (B x)

omit [BorelSpace E] in
/-- **Absolute homogeneity of the Gaussian $\ell$-norm.** Let $E$ be a finite-dimensional real inner
product space with an arbitrary $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the
image of the standard Gaussian measure on $\mathbb{R}^n$, where $n = \dim E$, under the map
$(c_1, \dots, c_n) \mapsto c_1 e_1 + \dots + c_n e_n$ for an orthonormal basis $e_1, \dots, e_n$ of
$E$ fixed once and for all; an image measure is taken to be $0$ when the map is not almost
everywhere measurable; for the Borel $\sigma$-algebra, $\gamma$ is the probability measure with
density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the Lebesgue measure that gives the
unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ a symmetric convex body, that is,
a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its interior. For a
linear map $A : E \to E$ write $\ell(A) = \bigl(\int_E \lVert Ax\rVert_K^2 \,
d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$.
Then $\ell(cA) = |c| \, \ell(A)$ for every real $c$ and every continuous linear map $A$. -/
theorem ellGauss_smul (c : ℝ) (A : E →L[ℝ] E) : ellGauss K (c • A) = |c| * ellGauss K A := by
  unfold ellGauss
  have h : ∀ x, gauge K ((c • A) x) ^ 2 = |c| ^ 2 * gauge K (A x) ^ 2 := fun x ↦ by
    rw [show (c • A) x = c • A x from rfl, hK.gauge_smul, mul_pow]
  simp_rw [h, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

omit [BorelSpace E] in
/-- **Gaussian $\ell$-norm of a negated map.** Let $E$ be a finite-dimensional real inner product
space with an arbitrary $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the image
of the standard Gaussian measure on $\mathbb{R}^n$, where $n = \dim E$, under the map
$(c_1, \dots, c_n) \mapsto c_1 e_1 + \dots + c_n e_n$ for an orthonormal basis $e_1, \dots, e_n$ of
$E$ fixed once and for all; an image measure is taken to be $0$ when the map is not almost
everywhere measurable; for the Borel $\sigma$-algebra, $\gamma$ is the probability measure with
density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the Lebesgue measure that gives the
unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ a symmetric convex body, that is,
a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its interior. For a
linear map $A : E \to E$ write $\ell(A) = \bigl(\int_E \lVert Ax\rVert_K^2 \,
d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$.
Then $\ell(-A) = \ell(A)$ for every continuous linear map $A$. -/
theorem ellGauss_neg (A : E →L[ℝ] E) : ellGauss K (-A) = ellGauss K A := by
  rw [← neg_one_smul ℝ A, hK.ellGauss_smul, abs_neg, abs_one, one_mul]

/-- **Upper bound of the Gaussian $\ell$-norm by the operator norm.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra, $\gamma$ the standard
Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ a symmetric convex
body, that is, a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its
interior. For a linear map $A : E \to E$ write $\ell(A) = \bigl(\int_E \lVert Ax\rVert_K^2 \,
d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$.
There is $C > 0$ with $\ell(A) \le C \lVert A\rVert$ for every continuous linear map $A$, where
$\lVert A\rVert$ is the operator norm. -/
theorem exists_ellGauss_le : ∃ C > 0, ∀ A : E →L[ℝ] E, ellGauss K A ≤ C * ‖A‖ := by
  obtain ⟨r, hr, hball⟩ := hK.exists_ball_subset
  set M := ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E)
  refine ⟨√M / r + 1, by positivity, fun A ↦ ?_⟩
  have hM : 0 ≤ M := integral_nonneg fun x ↦ sq_nonneg _
  have hle : ellGauss K A ≤ ‖A‖ / r * √M := by
    unfold ellGauss
    rw [show ‖A‖ / r * √M = √((‖A‖ / r) ^ 2 * M) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_const_mul]
    refine integral_mono (hK.integrable_gauge_comp_sq A)
      (integrable_norm_sq_stdGaussian.const_mul _) fun x ↦ ?_
    have h1 : gauge K (A x) ≤ ‖A‖ / r * ‖x‖ := by
      calc gauge K (A x) ≤ ‖A x‖ / r := gauge_le_norm_div hr hball _
        _ ≤ ‖A‖ * ‖x‖ / r := by gcongr; exact A.le_opNorm x
        _ = ‖A‖ / r * ‖x‖ := by ring
    calc gauge K (A x) ^ 2 ≤ (‖A‖ / r * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (gauge_nonneg _) h1 2
      _ = (‖A‖ / r) ^ 2 * ‖x‖ ^ 2 := by ring
  calc ellGauss K A ≤ ‖A‖ / r * √M := hle
    _ = √M / r * ‖A‖ := by ring
    _ ≤ (√M / r + 1) * ‖A‖ := by nlinarith [norm_nonneg A]

/-- **Lower bound of the Gaussian $\ell$-norm by the operator norm.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra, $\gamma$ the standard
Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ a symmetric convex
body, that is, a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its
interior. For a linear map $A : E \to E$ write $\ell(A) = \bigl(\int_E \lVert Ax\rVert_K^2 \,
d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$.
There is $C > 0$ with $\lVert A\rVert \le C \, \ell(A)$ for every continuous linear map $A$, where
$\lVert A\rVert$ is the operator norm. -/
theorem exists_le_ellGauss : ∃ C > 0, ∀ A : E →L[ℝ] E, ‖A‖ ≤ C * ellGauss K A := by
  obtain ⟨R, hR, hsub⟩ := hK.exists_subset_closedBall
  refine ⟨R, hR, fun A ↦ ?_⟩
  rw [← ContinuousLinearMap.adjoint.norm_map A]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [ellGauss_nonneg (K := K) A])
    fun v ↦ ?_
  have hsq : ‖ContinuousLinearMap.adjoint A v‖ ^ 2 ≤ (R * ellGauss K A * ‖v‖) ^ 2 := by
    rw [← integral_inner_sq_stdGaussian]
    have hrw : ∀ x, ⟪ContinuousLinearMap.adjoint A v, x⟫ = ⟪v, A x⟫ := fun x ↦ by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp_rw [hrw]
    have hint : Integrable (fun x ↦ ⟪v, A x⟫ ^ 2) (stdGaussian E) := by
      simpa only [hrw] using integrable_inner_sq_stdGaussian (ContinuousLinearMap.adjoint A v)
    calc ∫ x, ⟪v, A x⟫ ^ 2 ∂(stdGaussian E)
        ≤ ∫ x, (R * ‖v‖) ^ 2 * gauge K (A x) ^ 2 ∂(stdGaussian E) := by
          refine integral_mono hint ((hK.integrable_gauge_comp_sq A).const_mul _)
            fun x ↦ ?_
          have h1 : |⟪v, A x⟫| ≤ ‖v‖ * ‖A x‖ := abs_real_inner_le_norm _ _
          have h2 : ‖A x‖ ≤ R * gauge K (A x) := by
            have := hK.norm_div_le_gauge hR hsub (A x)
            rwa [div_le_iff₀ hR, mul_comm] at this
          calc ⟪v, A x⟫ ^ 2 = |⟪v, A x⟫| ^ 2 := (sq_abs _).symm
            _ ≤ (‖v‖ * (R * gauge K (A x))) ^ 2 := by
                gcongr
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            _ = (R * ‖v‖) ^ 2 * gauge K (A x) ^ 2 := by ring
      _ = (R * ellGauss K A * ‖v‖) ^ 2 := by
          rw [integral_const_mul, mul_pow, mul_pow, mul_pow, ellGauss,
            Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]
          ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [ellGauss_nonneg (K := K) A])
    two_ne_zero).1 hsq

/-- **Continuity of the Gaussian $\ell$-norm.** Let $E$ be a finite-dimensional real inner product
space with its Borel $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$), and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. For a linear map $A : E \to E$ write $\ell(A) =
\bigl(\int_E \lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2}$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$. Then $A \mapsto \ell(A)$ is
continuous on the space of continuous linear maps $E \to E$ with the operator norm. -/
theorem continuous_ellGauss : Continuous (ellGauss K) := by
  obtain ⟨C, hC, hle⟩ := hK.exists_ellGauss_le
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun A B ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC.le, abs_le]
  have h1 : ellGauss K A ≤ ellGauss K B + ellGauss K (A - B) := by
    have := hK.ellGauss_add_le B (A - B)
    rwa [add_sub_cancel] at this
  have h2 : ellGauss K B ≤ ellGauss K A + ellGauss K (A - B) := by
    have := hK.ellGauss_add_le A (-(A - B))
    rwa [hK.ellGauss_neg, show A + -(A - B) = B by abel] at this
  have h3 := hle (A - B)
  constructor <;> linarith


/-- **Positivity of the Gaussian $\ell$-norm on maps of determinant one.** Let $E$ be a real inner
product space of finite dimension $n \ge 1$ with its Borel $\sigma$-algebra, $\gamma$ the standard
Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$), and $K \subseteq E$ a symmetric convex
body, that is, a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its
interior. For a linear map $A : E \to E$ write $\ell(A) = \bigl(\int_E \lVert Ax\rVert_K^2 \,
d\gamma(x)\bigr)^{1/2}$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$.
Then $\ell(A) > 0$ for every continuous linear map $A$ with $\det A = 1$. -/
theorem ellGauss_pos_of_det (hn : 1 ≤ finrank ℝ E) {A : E →L[ℝ] E} (hA : A.det = 1) :
    0 < ellGauss K A := by
  obtain ⟨C, hC, hle⟩ := hK.exists_le_ellGauss
  rcases (ellGauss_nonneg (K := K) A).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 : ‖A‖ ≤ 0 := by have := hle A; rwa [← h, mul_zero] at this
    have hA0 : A = 0 := norm_le_zero_iff.1 h1
    rw [hA0] at hA
    change LinearMap.det (0 : E →ₗ[ℝ] E) = 1 at hA
    rw [LinearMap.det_zero, zero_pow (by omega)] at hA
    exact zero_ne_one hA

/-- **Existence of an $\ell$-position.** Let $E$ be a finite-dimensional real inner product space
with its Borel $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$ (the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to
the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$), and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. For a linear map $A : E \to E$ write $\ell(A) =
\bigl(\int_E \lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2}$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$. There is a continuous linear map
$A$ with $\det A = 1$ such that $\ell(A) \le \ell(B)$ for every continuous linear map $B$ with
$\det B = 1$. -/
theorem exists_det_eq_one_isMin :
    ∃ A : E →L[ℝ] E, A.det = 1 ∧ ∀ B : E →L[ℝ] E, B.det = 1 → ellGauss K A ≤ ellGauss K B := by
  obtain ⟨C, hC, hle⟩ := hK.exists_le_ellGauss
  set S : Set (E →L[ℝ] E) := {B | B.det = 1 ∧ ellGauss K B ≤ ellGauss K 1} with hSdef
  have hS_closed : IsClosed S :=
    (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter
      (isClosed_le hK.continuous_ellGauss continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E))
      (r := C * ellGauss K 1)).subset ?_
    intro B hB
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hle B).trans (mul_le_mul_of_nonneg_left hB.2 hC.le)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have h1 : (1 : E →L[ℝ] E) ∈ S := ⟨by simp [ContinuousLinearMap.det], le_rfl⟩
  obtain ⟨A, hA, hmin⟩ := hS_compact.exists_isMinOn ⟨1, h1⟩ hK.continuous_ellGauss.continuousOn
  refine ⟨A, hA.1, fun B hB ↦ ?_⟩
  by_cases hBS : ellGauss K B ≤ ellGauss K 1
  · exact isMinOn_iff.1 hmin B ⟨hB, hBS⟩
  · exact hA.2.trans (le_of_not_ge hBS)

end IsSymmBody

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Derivative of the determinant at the identity.** Let $E$ be a finite-dimensional real inner
product space. For a continuous linear map $S : E \to E$, the function
$\varepsilon \mapsto \det(I + \varepsilon S)$ on $\mathbb{R}$ has derivative $\operatorname{tr} S$
at $\varepsilon = 0$. -/
theorem hasDerivAt_det_one_add_smul (S : E →L[ℝ] E) :
    HasDerivAt (fun ε : ℝ ↦ (1 + ε • S).det) (LinearMap.trace ℝ E S) 0 := by
  classical
  let b := Module.finBasis ℝ E
  set M := LinearMap.toMatrix b b (S : E →ₗ[ℝ] E) with hM
  set q := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det.divX.divX with hq
  have hform : (fun ε : ℝ ↦ (1 + ε • S).det) =
      fun ε ↦ 1 + M.trace * ε + q.eval ε * ε ^ 2 := by
    funext ε
    rw [← Matrix.det_one_add_smul]
    simp only [ContinuousLinearMap.det]
    rw [← LinearMap.det_toMatrix b]
    congr 1
    simp [M, map_add, map_smul, LinearMap.toMatrix_one]
  rw [hform, LinearMap.trace_eq_matrix_trace ℝ b]
  have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + M.trace * ε) M.trace 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul M.trace).const_add 1
  have h2 : HasDerivAt (fun ε : ℝ ↦ q.eval ε * ε ^ 2) 0 0 := by
    simpa using (q.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
  simpa using h1.fun_add h2

/-- A function vanishing at `0`, nonnegative to the right of `0` and differentiable at `0` has
nonnegative derivative there. -/
private theorem nonneg_of_hasDerivAt_of_eventually_nonneg {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 0) (h0 : g 0 = 0) (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ g ε) : 0 ≤ g' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx ↦ ne_of_gt hx))
  refine ge_of_tendsto ht ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg hε (le_of_lt hε0)

namespace IsSymmBody

variable (hK : IsSymmBody K)
include hK

/-- **First-order condition at an $\ell$-position.** Let $E$ be a real inner product space of finite
dimension $n \ge 1$ with its Borel $\sigma$-algebra, $\gamma$ the standard Gaussian measure on $E$
(the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$,
with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$),
and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. For a linear map $A : E \to E$ write $\ell(A) =
\bigl(\int_E \lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2}$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$. Let $A$ be a continuous linear
map with $\det A = 1$ and $\ell(A) \le \ell(B)$ for every continuous linear map $B$ with
$\det B = 1$. Then $\operatorname{tr}(S) \, \ell(A) \le n \, \ell(AS)$ for every continuous linear
map $S : E \to E$. -/
theorem trace_mul_ellGauss_le (hn : 1 ≤ finrank ℝ E) {A : E →L[ℝ] E} (hA : A.det = 1)
    (hmin : ∀ B : E →L[ℝ] E, B.det = 1 → ellGauss K A ≤ ellGauss K B) (S : E →L[ℝ] E) :
    LinearMap.trace ℝ E S * ellGauss K A ≤ finrank ℝ E * ellGauss K (A ∘L S) := by
  set n := finrank ℝ E with hndef
  set L := ellGauss K A with hLdef
  set c := ellGauss K (A ∘L S) with hcdef
  have hL : 0 < L := hK.ellGauss_pos_of_det hn hA
  set p : ℝ → ℝ := fun ε ↦ (1 + ε • S).det with hpdef
  have hp0 : p 0 = 1 := by simp [p, ContinuousLinearMap.det]
  have hpcont : Continuous p := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hkey : ∀ ε : ℝ, 0 < ε → 0 < p ε → p ε * L ^ n ≤ (L + ε * c) ^ n := by
    intro ε hε hpε
    set s : ℝ := (p ε) ^ (-(1 / (n : ℝ))) with hsdef
    have hs : 0 < s := Real.rpow_pos_of_pos hpε _
    have hn0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
    have hsn : s ^ n = (p ε)⁻¹ := by
      rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hpε.le,
        show -(1 / (n : ℝ)) * n = -1 by field_simp, Real.rpow_neg_one]
    have hdet : (s • (A ∘L (1 + ε • S))).det = 1 := by
      have e1 : ((s • (A ∘L (1 + ε • S)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          s • ((A : E →ₗ[ℝ] E) ∘ₗ ((1 + ε • S : E →L[ℝ] E) : E →ₗ[ℝ] E)) := rfl
      change LinearMap.det _ = 1
      rw [e1, LinearMap.det_smul, LinearMap.det_comp]
      change s ^ n * (A.det * p ε) = 1
      rw [hA, one_mul, hsn, inv_mul_cancel₀ hpε.ne']
    have h1 := hmin _ hdet
    rw [hK.ellGauss_smul, abs_of_pos hs] at h1
    have h2 : ellGauss K (A ∘L (1 + ε • S)) ≤ L + ε * c := by
      have e2 : A ∘L (1 + ε • S) = A + ε • (A ∘L S) := by ext x; simp
      rw [e2]
      calc _ ≤ ellGauss K A + ellGauss K (ε • (A ∘L S)) := hK.ellGauss_add_le _ _
        _ = L + ε * c := by rw [hK.ellGauss_smul, abs_of_pos hε]
    have h3 : L ≤ s * (L + ε * c) := h1.trans (mul_le_mul_of_nonneg_left h2 hs.le)
    have h4 : L / s ≤ L + ε * c := by
      rw [div_le_iff₀ hs]; linarith [mul_comm s (L + ε * c)]
    have h5 : (L / s) ^ n ≤ (L + ε * c) ^ n := pow_le_pow_left₀ (div_nonneg hL.le hs.le) h4 n
    calc p ε * L ^ n = (L / s) ^ n := by rw [div_pow, hsn, div_inv_eq_mul, mul_comm]
      _ ≤ _ := h5
  set g : ℝ → ℝ := fun ε ↦ (L + ε * c) ^ n - p ε * L ^ n with hgdef
  have hg0 : g 0 = 0 := by simp [g, hp0]
  have hgderiv : HasDerivAt g (n * L ^ (n - 1) * c - LinearMap.trace ℝ E S * L ^ n) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (L + ε * c) ^ n) (n * L ^ (n - 1) * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add L).fun_pow n
    exact h1.sub ((hasDerivAt_det_one_add_smul S).mul_const (L ^ n))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ g ε := by
    have hpos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < p ε :=
      (hpcont.tendsto 0).eventually (lt_mem_nhds (by rw [hp0]; exact one_pos))
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with ε hε hε0
    exact sub_nonneg.2 (hkey ε hε0 hε)
  have hd := nonneg_of_hasDerivAt_of_eventually_nonneg hgderiv hg0 hev
  have hLpow : 0 < L ^ (n - 1) := pow_pos hL _
  have hpow : L ^ n = L ^ (n - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow] at hd
  have h6 : L ^ (n - 1) * (LinearMap.trace ℝ E S * L) ≤ L ^ (n - 1) * (n * c) := by nlinarith
  exact le_of_mul_le_mul_left h6 hLpow

end IsSymmBody

end EllGauss

end MathlibExt.ConvexGeometry
