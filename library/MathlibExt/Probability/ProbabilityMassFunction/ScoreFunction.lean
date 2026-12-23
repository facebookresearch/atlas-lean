/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The score function of a differentiable family of probability mass functions

Let $Y$ be a finite type and $\theta \mapsto p_\theta$ a family of probability mass functions on
$Y$, indexed by a real Hilbert space. At a parameter $\theta$ where every $p_\theta(y)$ is positive
and differentiable in $\theta$, the gradient of an expectation $\sum_y p_\theta(y) f(y)$ is the
expectation of $f(y)$ times the score $\nabla_\theta \log p_\theta(y)$, and the score has mean zero.

## Main statements

* The gradient of an expectation is the expectation of the function times the score.
* The score has mean zero.
-/

@[expose] public section

namespace PMF

open Finset InnerProductSpace
open scoped Gradient

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype Y]

private theorem sum_toReal_eq_one (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

-- The gradient of `θ ↦ ∑ y, p_θ(y) f(y)` at `θ`, written with the score `∇ log p_θ(y)`.
theorem hasGradientAt_sum_toReal_mul (p : E → PMF Y) (f : Y → ℝ) {θ : E}
    (hpos : ∀ y, 0 < p θ y) (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => ∑ y, (p θ' y).toReal * f y)
      (∑ y, ((p θ y).toReal * f y) • ∇ (fun θ' => Real.log (p θ' y).toReal) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ y ∈ (univ : Finset Y), HasFDerivAt (fun θ' => (p θ' y).toReal * f y)
      (f y • fderiv ℝ (fun θ' => (p θ' y).toReal) θ) θ := fun y _ =>
    (hdiff y).hasFDerivAt.mul_const (f y)
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  have hp : (p θ y).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hpos y).ne' ((p θ).apply_ne_top y)).ne'
  have hlog := ((hdiff y).hasFDerivAt.log hp).fderiv
  simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, gradient,
    LinearIsometryEquiv.apply_symm_apply, hlog, smul_smul]
  rw [mul_right_comm, mul_inv_cancel₀ hp, one_mul]

/-- **Gradient of an expectation through the score function.** Let $Y$ be a finite type, $E$ a real
Hilbert space and $\theta \mapsto p_\theta$ a family of probability mass functions on $Y$ indexed
by $E$, and let $f : Y \to \mathbb{R}$. At a point $\theta \in E$ where $p_\theta(y) > 0$ and
$\theta' \mapsto p_{\theta'}(y)$ is differentiable for every $y \in Y$,

$$\nabla_\theta \sum_{y \in Y} p_\theta(y)\, f(y) = \sum_{y \in Y} p_\theta(y)\, f(y)\,
  \nabla_\theta \log p_\theta(y),$$

where $\log$ is the natural logarithm: the gradient of the expectation of $f$ under $p_\theta$ is
the expectation of $f$ times the score $\nabla_\theta \log p_\theta$. The identity is derived here.
-/
theorem gradient_sum_toReal_mul (p : E → PMF Y) (f : Y → ℝ) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∇ (fun θ' => ∑ y, (p θ' y).toReal * f y) θ =
      ∑ y, ((p θ y).toReal * f y) • ∇ (fun θ' => Real.log (p θ' y).toReal) θ :=
  (hasGradientAt_sum_toReal_mul p f hpos hdiff).gradient

/-- **The score function has mean zero.** Let $Y$ be a finite type, $E$ a real Hilbert space and
$\theta \mapsto p_\theta$ a family of probability mass functions on $Y$ indexed by $E$. At a point
$\theta \in E$ where $p_\theta(y) > 0$ and $\theta' \mapsto p_{\theta'}(y)$ is differentiable for
every $y \in Y$,

$$\sum_{y \in Y} p_\theta(y)\, \nabla_\theta \log p_\theta(y) = 0,$$

where $\log$ is the natural logarithm: the score $\nabla_\theta \log p_\theta$ has mean zero under
$p_\theta$. The identity is derived here. -/
theorem sum_toReal_smul_gradient_log_eq_zero (p : E → PMF Y) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∑ y, (p θ y).toReal • ∇ (fun θ' => Real.log (p θ' y).toReal) θ = 0 := by
  have h := gradient_sum_toReal_mul p (fun _ => 1) hpos hdiff
  simp only [mul_one, sum_toReal_eq_one, gradient_fun_const] at h
  exact h.symm

end PMF
