/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.Diffusion.KolmogorovEquations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Dupuit–Boussinesq equation for a moving water table

Local water balance and the depth-integrated Darcy flux determine the water-table equation.

## i. Overview

In the Dupuit approximation, groundwater flow is horizontal and the hydraulic head is the
water-table height throughout the saturated column above a horizontal impermeable base.
For an isotropic medium, `FluidDynamics.PorousMedia.darcyFlux_isotropic` gives the sign of
the flux in terms of the head gradient. Here the depth-integrated law is an assumption,
not a consequence of the three-dimensional formula alone.

## ii. Key results

- `Aquifer.column` multiplies the horizontal head gradient by the saturated thickness.
- `Aquifer.law` gives the equation in divergence form and expands the spatial product.

## iii. Table of contents

- A. Horizontal coordinates and column flux
- B. Local balance

## iv. References

The hydraulic-head convention and the source of the balance equation are given with
`Aquifer.law`.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Probability.FokkerPlanck

namespace Aquifer

/-! ## A. Horizontal coordinates and column flux -/

/-- The two horizontal coordinates, in the convention of `MathlibExt.Probability.FokkerPlanck.grad`.
Time is a separate variable. -/
abbrev Plane := Fin 2 → ℝ

/-- For a fixed-time head field $h$, the vector $h\nabla_x h$. Multiplication by $-K$, where
$K$ is the hydraulic conductivity, gives the depth-integrated Darcy flux.

Source: [M. L. Kavvas, T. Tu, A. Ercan and J. Polsinelli, *Fractional governing equations of
transient groundwater flow in unconfined aquifers with multi-fractional dimensions in
fractional time* (§3, p. 5, (18) and (20) for the discharge)][kavvas2020fractional]
(not read; unverified). -/
noncomputable def column (h : Plane → ℝ) (x : Plane) : Plane := h x • grad h x

/-! ## B. Local balance -/

/-- **Dupuit–Boussinesq water-table equation.** Consider incompressible flow in a homogeneous,
isotropic, unconfined aquifer over a horizontal impermeable base. On an open horizontal set
$U\subseteq\mathbb R^2$ and an open time interval $I$, let $h>0$ be the water-table height
above the base. It suffices that $h$ be $C^2$ in space at each time and $C^1$ in time at each
position. Thus joint continuity of the indicated derivatives on $U\times I$ is more than
needed. All spatial operators below act at fixed time.

Let the saturated conductivity $K>0$ and specific yield $S>0$ be constant. A rise $\Delta h$
stores $S\Delta h$ per unit horizontal area. Assume the Dupuit flux $Q=-Kh\nabla_x h$ and
the source-free balance $S\partial_t h+\nabla_x\cdot Q=0$ only on $U\times I$. At every
point of that domain,

$$
S\partial_t h=K\nabla_x\cdot(h\nabla_x h),\qquad
\nabla_x\cdot(h\nabla_x h)=\sum_i (\partial_i h)^2+h\nabla_x\cdot\nabla_x h.
$$

The first identity uses the head convention of `FluidDynamics.PorousMedia.darcyFlux_isotropic`
and the constant-factor rule `MathlibExt.Probability.FokkerPlanck.pderiv_const_mul`.
The second is derived here from `MathlibExt.Probability.FokkerPlanck.pderiv_mul`. The
underscored hypotheses retain the physical signs, time interval and time regularity of the
model; the substitution itself only needs the local laws and spatial regularity.

Source: [M. L. Kavvas, T. Tu, A. Ercan and J. Polsinelli, *Fractional governing equations of
transient groundwater flow in unconfined aquifers with multi-fractional dimensions in
fractional time* (§2, pp. 3–5, (3), (7)–(8) and (16) for the geometry, storage and balance;
§3, p. 5, (18) and (20) for the discharge; §4, p. 6, (23) for the ordinary, integer-order
equation)][kavvas2020fractional] (not read; unverified). -/
theorem law {U : Set Plane} {I : Set ℝ} (hu : IsOpen U) (_hi : IsOpen I) (_int : I.OrdConnected)
    (h : ℝ → Plane → ℝ) (_hp : ∀ t ∈ I, ∀ x ∈ U, 0 < h t x)
    (space : ∀ t ∈ I, ContDiffOn ℝ 2 (h t) U)
    (_time : ∀ x ∈ U, ContDiffOn ℝ 1 (fun s ↦ h s x) I)
    (K S : ℝ) (_hk : 0 < K) (_hs : 0 < S) (Q : ℝ → Plane → Plane)
    (darcy : ∀ t ∈ I, ∀ x ∈ U, Q t x = (-K * h t x) • grad (h t) x)
    (balance : ∀ t ∈ I, ∀ x ∈ U, S * deriv (fun s ↦ h s x) t + divergence (Q t) x = 0) :
    ∀ t ∈ I, ∀ x ∈ U,
      S * deriv (fun s ↦ h s x) t = K * divergence (column (h t)) x ∧
      divergence (column (h t)) x =
        (∑ i, (grad (h t) x i) ^ 2) + h t x * divergence (grad (h t)) x := by
  intro t ht x hx
  have nh := hu.mem_nhds hx
  have h₂ := (space t ht).contDiffAt nh
  have dh := h₂.differentiableAt (by norm_num)
  have dp (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ grad (h t) y i) x := by
    have df := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact df.clm_apply (differentiableAt_const (Pi.single i 1))
  have flux (i : Fin 2) : pderiv i (fun y ↦ Q t y i) x =
      -K * pderiv i (fun y ↦ column (h t) y i) x := by
    have dc : DifferentiableAt ℝ (fun y ↦ column (h t) y i) x := dh.mul (dp i)
    have e : (fun y ↦ Q t y i) =ᶠ[𝓝 x] fun y ↦ -K * column (h t) y i := by
      filter_upwards [nh] with y hy
      simp [darcy t ht y hy, column, mul_assoc]
    rw [← pderiv_const_mul dc]
    unfold pderiv
    rw [e.fderiv_eq]
  constructor
  · have b := balance t ht x hx
    have div : divergence (Q t) x = -K * divergence (column (h t)) x := by
      simp only [divergence, flux, Finset.mul_sum]
    rw [div, neg_mul, ← sub_eq_add_neg] at b
    exact sub_eq_zero.mp b
  · rw [divergence, divergence, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_two]
    exact pderiv_mul dh (dp i) i

end Aquifer
