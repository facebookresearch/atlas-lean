/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Scalar line integrals with respect to arc length

The norm of the velocity removes the sign of a parameter derivative. Consequently reversing the
traversal leaves a scalar line integral unchanged, unlike the integral of a one-form.
-/

@[expose] public section

open Set MeasureTheory Function

namespace ScalarLineIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scalar line integral with arc-length weight.** For a real function $w$ on a real normed
space $E$, a curve $\gamma:\mathbb R\to E$ and $a,b\in\mathbb R$, define the weighted line
integral to be $\int_a^b w(\gamma(t))\,\|\gamma'(t)\|\,dt$. This uses the Lebesgue interval
integral, negated when the limits are reversed; it is zero for equal limits or a nonintegrable
integrand. A missing derivative is assigned zero. For fixed increasing limits the weight is
paired with the speed, not with an oriented velocity vector.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Definition
9.2.14, p. 78. The source assumes a regular Euclidean path and a continuous weight on its
image; the total normed-space convention above is used here. -/
noncomputable def weighted (w : E → ℝ) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, w (γ t) * ‖deriv γ t‖

/-- **Weighted integral on a straight segment.** For any $x,y$ in a real normed space and any
real-valued weight $w$, the scalar line integral on $0\le t\le1$ along $\gamma(t)=(1-t)x+ty$
equals $\|y-x\|\int_0^1 w(\gamma(t))\,dt$. Both integrals are Lebesgue interval integrals, zero
for a nonintegrable integrand; the formula also applies to $x=y$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Definition
9.2.14, p. 78. The segment formula, including constant paths and the general weight convention,
is derived here. -/
theorem weighted_segment (w : E → ℝ) (x y : E) :
    weighted w (AffineMap.lineMap x y) 0 1 =
      ‖y - x‖ * ∫ t in (0 : ℝ)..1, w (AffineMap.lineMap x y t) := by
  unfold weighted
  simp_rw [AffineMap.hasDerivAt_lineMap.deriv, mul_comm (w _) ‖y - x‖]
  exact intervalIntegral.integral_const_mul _ _

/-- **Change of parameter for scalar line integrals.** Suppose $a\le b$ and $c\le d$ are real,
$w:E\to\mathbb R$ is a weight on a real normed space, $\gamma:\mathbb R\to E$ is a curve, and
$h:\mathbb R\to\mathbb R$ maps $(c,d)$ bijectively onto $(a,b)$. Outside a countable exceptional
set of parameters in $(c,d)$, suppose $h$ is differentiable at $t$ and $\gamma$ is differentiable
at $h(t)$. Then the integral of $w$ against speed along $\gamma\circ h$ from $c$ to $d$ equals
that along $\gamma$ from $a$ to $b$, with no orientation sign. On both sides nonintegrable
integrands have integral zero and nonexistent velocities are assigned zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Proposition
9.2.15, pp. 78–79. The source uses a continuous weight, piecewise regular Euclidean curves and
piecewise smooth reparametrizations. The countable-exception, Lebesgue-integral version is
derived here. -/
theorem weighted_comp_of_bijOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (w : E → ℝ)
    (γ : ℝ → E) (h : ℝ → ℝ) (hb : BijOn h (Ioo c d) (Ioo a b)) {N : Set ℝ} (hN : N.Countable)
    (hd : ∀ t ∈ Ioo c d \ N, DifferentiableAt ℝ h t ∧ DifferentiableAt ℝ γ (h t)) :
    weighted w (γ ∘ h) c d = weighted w γ a b := by
  let S := Ioo c d \ N
  have hm : MeasurableSet S := measurableSet_Ioo.diff hN.measurableSet
  have hS : S =ᵐ[volume] Ioo c d := sdiff_null_ae_eq_self (hN.measure_zero _)
  have hJ : h '' S =ᵐ[volume] Ioo a b := by
    rw [show h '' S = Ioo a b \ h '' (Ioo c d ∩ N) by
      dsimp only [S]
      rw [hb.injOn.image_sdiff, hb.image_eq]]
    exact sdiff_null_ae_eq_self (((hN.mono inter_subset_right).image h).measure_zero _)
  let F (u : ℝ) := w (γ u) * ‖deriv γ u‖
  have hchange := integral_image_eq_integral_abs_deriv_smul hm
    (fun t (ht : t ∈ S) => (hd t ht).1.hasDerivAt.hasDerivWithinAt)
    (hb.injOn.mono sdiff_subset) F
  unfold weighted
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set (hS.trans Ioo_ae_eq_Ioc),
    ← setIntegral_congr_set (hJ.trans Ioo_ae_eq_Ioc)]
  rw [show (∫ t in h '' S, w (γ t) * ‖deriv γ t‖) = ∫ t in h '' S, F t from rfl, hchange]
  apply setIntegral_congr_fun hm
  intro t ht
  have hmul := ((hd t ht).2.hasDerivAt.scomp t (hd t ht).1.hasDerivAt).deriv
  simp only [comp_apply, F, hmul, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  ring

end ScalarLineIntegral
