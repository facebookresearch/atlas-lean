/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.Topology.Algebra.ConstMulAction
public import MathlibExt.Analysis.Convex.EllPosition.Lewis
public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `ℓ`-norm against `exp (-π ‖x‖²) dx` and against the standard Gaussian

The measure `exp (-π ‖x‖²) dx` is the image of the standard Gaussian measure `γ` under
`z ↦ z / √(2π)`. Consequently `ellNorm L B = (∫ gauge L (B z)² dγ(z))^{1/2} / √(2π)`.
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open MathlibExt.GeometryOfNumbers (ellNorm)
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The weight $e^{-\pi\lVert x\rVert^2}$ as a rescaled Gaussian.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra and $\gamma$ the
standard Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$); $dx$ denotes that Lebesgue measure.
For every function $f : E \to \mathbb{R}$, $\int_E f(x)\, e^{-\pi\lVert x\rVert^2} \, dx = \int_E
f\bigl(z/\sqrt{2\pi}\bigr) \, d\gamma(z)$. Both sides are Bochner integrals, which are $0$ for a
non-integrable integrand, and the identity holds for every $f$, integrable or not: the measure
$e^{-\pi\lVert x\rVert^2}\,dx$ is the image of $\gamma$ under $z \mapsto z/\sqrt{2\pi}$. -/
theorem integral_mul_exp_neg_pi_eq (f : E → ℝ) :
    ∫ x, f x * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ∫ z, f ((√(2 * Real.pi))⁻¹ • z) ∂(stdGaussian E) := by
  set c : ℝ := (√(2 * Real.pi))⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hc2 : c ^ 2 = 1 / (2 * Real.pi) := by
    rw [hcdef, inv_pow, Real.sq_sqrt (by positivity), one_div]
  let g : E → ℝ≥0 := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2)).toNNReal
  have hg : Measurable g := (by fun_prop : Continuous fun x : E ↦
    Real.exp (-Real.pi * ‖x‖ ^ 2)).measurable.real_toNNReal
  let ν : Measure E := volume.withDensity fun x ↦ (g x : ℝ≥0∞)
  have hfin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal
      (GeometryOfNumbers.integrable_exp_neg_mul_sq_norm (E := E) Real.pi_pos).2
  have hmeas : Measurable fun z : E ↦ c • z := by fun_prop
  have hfin' : IsProbabilityMeasure ((stdGaussian E).map fun z ↦ c • z) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hν : ν = (stdGaussian E).map fun z ↦ c • z := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_smul, charFun_stdGaussian, charFun_apply,
      integral_withDensity_eq_integral_smul hg]
    have h1 : ∀ x : E, g x • cexp (⟪x, t⟫ * I) =
        cexp (-(Real.pi : ℂ) * ‖x‖ ^ 2 + I * ⟪t, x⟫) := by
      intro x
      rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
      push_cast
      ring_nf
    simp_rw [h1]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using Real.pi_pos),
      div_self (by exact_mod_cast Real.pi_pos.ne'), Complex.one_cpow, one_mul]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    push_cast
    rw [mul_pow, show ((c : ℂ)) ^ 2 = 1 / (2 * (Real.pi : ℂ)) by exact_mod_cast hc2,
      Complex.I_sq]
    field_simp
    ring
  have hL : ∫ x, f x * Real.exp (-Real.pi * ‖x‖ ^ 2) = ∫ x, f x ∂ν := by
    rw [integral_withDensity_eq_integral_smul hg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change f x * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ((Real.exp (-Real.pi * ‖x‖ ^ 2)).toNNReal : ℝ) * f x
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  rw [hL, hν]
  have hmp : MeasurePreserving (fun z : E ↦ c • z) (stdGaussian E)
      ((stdGaussian E).map fun z ↦ c • z) := ⟨hmeas, rfl⟩
  exact (hmp.integral_comp (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding f).symm

/-- **Conversion between the two normalizations of the $\ell$-norm.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra and $\gamma$ the
standard Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$); $dx$ denotes that Lebesgue measure.
For a set $L \subseteq E$ and a linear map $B : E \to E$, let $\ell_L(B) = \bigl(\int_E \lVert
Bx\rVert_L^2 \, e^{-\pi\lVert x\rVert^2} \, dx\bigr)^{1/2}$ be the $\ell$-norm of $B$ with respect
to $L$, where $\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ is the gauge of $L$ ($0$ when no such
$t$ exists). Then $\ell_L(B) = (2\pi)^{-1/2} \bigl(\int_E \lVert Bz\rVert_L^2 \,
d\gamma(z)\bigr)^{1/2}$. Both integrals are Bochner integrals, equal to $0$ when the integrand is
not integrable, and the identity holds in that case too. -/
theorem ellNorm_eq (L : Set E) (B : E →L[ℝ] E) :
    ellNorm L B = (√(2 * Real.pi))⁻¹ * √(∫ z, gauge L (B z) ^ 2 ∂(stdGaussian E)) := by
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  unfold ellNorm
  rw [integral_mul_exp_neg_pi_eq (fun x ↦ gauge L (B x) ^ 2)]
  have h : ∀ z, gauge L (B ((√(2 * Real.pi))⁻¹ • z)) ^ 2 =
      ((√(2 * Real.pi))⁻¹) ^ 2 * gauge L (B z) ^ 2 := fun z ↦ by
    rw [map_smul, gauge_smul_of_nonneg hc, smul_eq_mul, mul_pow]
  simp_rw [h, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

end MathlibExt.ConvexGeometry
