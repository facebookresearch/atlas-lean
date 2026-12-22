/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ConwayKnotShared
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# An explicit solution tracing the unit circle

For the planar vector field `F(x, y) = (y + (x² + y² - 1) x, -x + (x² + y² - 1) y)`, the curve
`γ(t) = (sin t, cos t)` runs over the unit circle and solves `γ' = F ∘ γ`, with
`γ'(t) = (cos t, -sin t)`.

## Main results

* `MathlibExt.Analysis.ODE.UnitCircleSolution.unitCircle_solution`: the image of `γ` is the unit
  circle, and `γ'(t) = F(γ(t)) = (cos t, -sin t)` for every `t`.

## Implementation notes

On the unit circle the factor `x² + y² - 1` vanishes, so `F(sin t, cos t) = (cos t, -sin t)`,
which is the derivative of `γ`. A point `(x, y)` of the circle is `γ(t)` for `t` the argument of
the complex number `y + i x`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.UnitCircleSolution

open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)

/-- **An explicit solution tracing the unit circle.** Let $F : \mathbb{R}^2 \to \mathbb{R}^2$ be
given by $F(x, y) = (y + (x^2 + y^2 - 1) x,\ -x + (x^2 + y^2 - 1) y)$, and let
$\gamma : \mathbb{R} \to \mathbb{R}^2$ be the curve $\gamma(t) = (\sin t, \cos t)$. The image of
$\gamma$ is the unit circle $\{(x, y) : x^2 + y^2 = 1\}$, and for every $t \in \mathbb{R}$ the
curve $\gamma$ has derivative $\gamma'(t) = F(\gamma(t)) = (\cos t, -\sin t)$ at $t$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4, Example 8.4.2,
pp. 374–375, and Example 8.4.5, p. 377) (not read; unverified)][lebl2026diffyqs]. -/
theorem unitCircle_solution :
    let F : ℝ × ℝ → ℝ × ℝ := fun p =>
      (p.2 + (p.1 ^ 2 + p.2 ^ 2 - 1) * p.1, -p.1 + (p.1 ^ 2 + p.2 ^ 2 - 1) * p.2)
    let γ : ℝ → ℝ × ℝ := fun t => (Real.sin t, Real.cos t)
    Set.range γ = circle1 ∧
      ∀ t : ℝ, HasDerivAt γ (F (γ t)) t ∧ F (γ t) = (Real.cos t, -Real.sin t) := by
  intro F γ
  have hF : ∀ t : ℝ, F (γ t) = (Real.cos t, -Real.sin t) := fun t => by
    simp only [F, γ, Real.sin_sq_add_cos_sq, sub_self, zero_mul, add_zero]
  refine ⟨Set.Subset.antisymm ?_ ?_, fun t => ⟨?_, hF t⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact Real.sin_sq_add_cos_sq t
  · rintro ⟨x, y⟩ (h : x ^ 2 + y ^ 2 = 1)
    set z : ℂ := ⟨y, x⟩ with hz
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linear_combination h
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    refine ⟨Complex.arg z, ?_⟩
    change (Real.sin (Complex.arg z), Real.cos (Complex.arg z)) = (x, y)
    rw [Complex.sin_arg, Complex.cos_arg hz0, hnorm, div_one, div_one, hz]
  · rw [hF t]
    exact (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)

end MathlibExt.Analysis.ODE.UnitCircleSolution
