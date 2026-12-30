/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# The gradient and steepest ascent

Let $f$ be real-valued and differentiable at $x$ in a real Hilbert space. If $g=\nabla f(x)$ is
nonzero, the shortfall of the directional derivative in a unit direction $u$ from its maximum is
$\lVert g\rVert/2$ times the squared distance from $u$ to $g/\lVert g\rVert$. If $g=0$, every unit
directional derivative is zero.
-/

public section

open Set
open scoped Gradient RealInnerProductSpace

namespace SteepestDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x u : E}

/-- **Directional derivative deficit.**
Suppose $f$ is differentiable at $x$ in a real Hilbert space and $u$ is a unit vector. Let
$v=\nabla f(x)$, and let $D_u f(x)$ denote the derivative at zero of $t\mapsto f(x+tu)$. Then
$\|v\|-D_u f(x)=\tfrac12\|v\|\,\|u-\|v\|^{-1}v\|^2$. The normalized vector is taken to be
zero when $v=0$, so the formula includes critical points.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, pp. 41–42.
The source identifies the largest unit directional derivative when the gradient is nonzero in
Euclidean space. The exact deficit identity in a real Hilbert space is derived here. -/
theorem norm_gradient_sub_lineDeriv_eq (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    ‖∇ f x‖ - lineDeriv ℝ f x u = (‖∇ f x‖ / 2) * ‖u - ‖∇ f x‖⁻¹ • ∇ f x‖ ^ 2 := by
  rw [hf.lineDeriv_eq_fderiv, ← inner_gradient_left]
  by_cases hv : ∇ f x = 0
  · simp [hv]
  · have hn := norm_ne_zero_iff.mpr hv
    have hunit : ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    rw [norm_sub_sq_real, hu, hunit, real_inner_smul_right, real_inner_comm u (∇ f x)]
    field_simp
    ring

/-- **When a unit direction attains the gradient norm.**
Let $f$ be differentiable at $x$ in a real Hilbert space and let $u$ have norm at most one. The
directional derivative $D_u f(x)$ equals $\|\nabla f(x)\|$ exactly when the gradient is zero or
$u$ is the gradient divided by its norm. Here $D_u f(x)$ differentiates $f(x+tu)$ at $t=0$.
Unit directions $u$, with $\|u\| = 1$, are a special case.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42.
The source gives the attaining direction in Euclidean space for nonzero gradient. The
characterization including zero gradient in a real Hilbert space is derived here. -/
theorem lineDeriv_eq_norm_gradient_iff (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ ≤ 1) :
    lineDeriv ℝ f x u = ‖∇ f x‖ ↔ ∇ f x = 0 ∨ u = ‖∇ f x‖⁻¹ • ∇ f x := by
  rw [hf.lineDeriv_eq_fderiv, ← inner_gradient_left]
  constructor
  · intro he
    by_cases hv : ∇ f x = 0
    · exact Or.inl hv
    · right
      have hn : ‖∇ f x‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hunit : ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
      have hin : ⟪u, ‖∇ f x‖⁻¹ • ∇ f x⟫ = 1 := by
        rw [real_inner_smul_right, real_inner_comm (∇ f x) u, he, inv_mul_cancel₀ hn]
      have hsq : ‖u - ‖∇ f x‖⁻¹ • ∇ f x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hunit, hin]
        nlinarith [norm_nonneg u]
      have h0 : ‖u - ‖∇ f x‖⁻¹ • ∇ f x‖ = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hsq (sq_nonneg _))
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · rintro (hv | he)
    · simp [hv]
    · rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖∇ f x‖ 0 with h | h
      · simp [h]
      · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- **Steepest ascent.**
Let $f$ be real-valued on a real Hilbert space, with $v=\nabla f(x)\ne0$. For
unit directions $u$, the largest derivative at zero of $t\mapsto f(x+tu)$ is $\|v\|$.
The vector $v/\|v\|$ has norm one and its directional derivative is $\|v\|$.
Differentiability of $f$ at $x$ need not be assumed: the gradient of a function that is not
differentiable at $x$ is zero by convention, so $v\ne0$ forces it.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42,
concluding discussion before Definition 8.3.10. The source's setting, a function
$f:\mathbb R^n\to\mathbb R$ differentiable at $x$ (`EuclideanSpace ℝ (Fin n)`), is a special
case. -/
theorem isGreatest_unit_lineDeriv (hv : ∇ f x ≠ 0) :
    IsGreatest ((lineDeriv ℝ f x) '' {u | ‖u‖ = 1}) ‖∇ f x‖ ∧
    ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 ∧ lineDeriv ℝ f x (‖∇ f x‖⁻¹ • ∇ f x) = ‖∇ f x‖ := by
  have hf : DifferentiableAt ℝ f x := by
    by_contra h
    exact hv (by simp [gradient, fderiv_zero_of_not_differentiableAt h])
  have hunit : ‖‖∇ f x‖⁻¹ • ∇ f x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hmax := (lineDeriv_eq_norm_gradient_iff hf hunit.le).mpr (Or.inr rfl)
  refine ⟨⟨⟨_, hunit, hmax⟩, ?_⟩, hunit, hmax⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [hf.lineDeriv_eq_fderiv, ← inner_gradient_left]
  change ‖u‖ = 1 at hu
  exact (real_inner_le_norm _ _).trans_eq (by rw [hu, mul_one])

end SteepestDirection
