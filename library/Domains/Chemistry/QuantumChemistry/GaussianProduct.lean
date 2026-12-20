/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian product theorem

The product of two spherical Gaussians in `ℝ³` with positive exponents `α` and `β` and centres
`A` and `B` is a single Gaussian with exponent `α + β` centred at the exponent-weighted mean
`P = (α + β)⁻¹ • (α • A + β • B)`, times the constant `exp (-(α * β / (α + β)) * ‖A - B‖ ^ 2)`.
Integrating this identity gives the overlap of two unnormalized `s`-type Gaussians.
The proof completes the square coordinate by coordinate, then translates by `P` and applies
Mathlib's Gaussian integral over a finite-dimensional inner product space.

Source: [W. Klopper, *SCF methods, basis sets, and integrals. Lecture IV: Integrals*
(slides "The Gaussian-product theorem" and "The overlap integral",
pp. 3–4)][klopper2024esqcintegrals].
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.QuantumChemistry.GaussianProduct

open MeasureTheory Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Gaussian product theorem.** Let $\alpha, \beta > 0$ and $A, B \in \mathbb{R}^3$, write
$P = (\alpha A + \beta B)/(\alpha + \beta)$ and $\mu = \alpha\beta/(\alpha + \beta)$, and let
$\lVert \cdot \rVert$ be the Euclidean norm. Then for every $r \in \mathbb{R}^3$,
$$e^{-\alpha \lVert r - A \rVert^2} e^{-\beta \lVert r - B \rVert^2}
= e^{-\mu \lVert A - B \rVert^2} e^{-(\alpha + \beta) \lVert r - P \rVert^2},$$
and the integral of the left-hand side over $\mathbb{R}^3$ with respect to Lebesgue measure is
$$\int_{\mathbb{R}^3} e^{-\alpha \lVert r - A \rVert^2} e^{-\beta \lVert r - B \rVert^2} \, dr
= \Bigl(\frac{\pi}{\alpha + \beta}\Bigr)^{3/2} e^{-\mu \lVert A - B \rVert^2}.$$

Source: [W. Klopper, *SCF methods, basis sets, and integrals. Lecture IV: Integrals*
(slides "The Gaussian-product theorem" and "The overlap integral",
pp. 3–4)][klopper2024esqcintegrals]. -/
theorem gaussian_product {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (A B : ℝ³) :
    (∀ r : ℝ³, exp (-α * ‖r - A‖ ^ 2) * exp (-β * ‖r - B‖ ^ 2) =
      exp (-(α * β / (α + β)) * ‖A - B‖ ^ 2) *
        exp (-(α + β) * ‖r - (α + β)⁻¹ • (α • A + β • B)‖ ^ 2)) ∧
    ∫ r : ℝ³, exp (-α * ‖r - A‖ ^ 2) * exp (-β * ‖r - B‖ ^ 2) =
      (π / (α + β)) ^ (3 / 2 : ℝ) * exp (-(α * β / (α + β)) * ‖A - B‖ ^ 2) := by
  have hpt (r : ℝ³) : exp (-α * ‖r - A‖ ^ 2) * exp (-β * ‖r - B‖ ^ 2) =
      exp (-(α * β / (α + β)) * ‖A - B‖ ^ 2) *
        exp (-(α + β) * ‖r - (α + β)⁻¹ • (α • A + β • B)‖ ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  refine ⟨hpt, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun r : ℝ³ ↦ exp (-(α + β) * ‖r‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (add_pos hα hβ), finrank_euclideanSpace_fin,
    mul_comm]
  norm_num

end Domains.Chemistry.QuantumChemistry.GaussianProduct
