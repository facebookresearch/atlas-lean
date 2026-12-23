/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The thermal fermion cylinder kernel

The positive plane fermion kernel pulled back by the exponential coordinate map.

## i. Overview

The Euclidean cylinder has imaginary-time period `β > 0`, with velocity, ħ and k_B
equal to one. Its coordinate map is `f(z) = exp(2πz/β)`. The chosen half-Jacobian is
`√(2π/β) exp(πz/β)`, rather than a pointwise principal square root of `f'(z)`.
Pull back the positive plane fermion contraction by these two half-Jacobians.
The results identify the coordinate derivative, hyperbolic kernel,
imaginary-time antiperiodicity and analytic limits.

This is an explicit analytic-kernel model. A thermal trace, full KMS state and
lattice-to-CFT convergence require separate constructions. The circumference `β`
is not the off-critical temperature parameter of the two-dimensional classical
Ising lattice. An energy-field operator correlator also needs a specific two-chiral
vacuum model; this module's claim concerns the fermion kernel.

## ii. Key results

* For `β > 0`, the half-Jacobian squares to the complex derivative of the coordinate map.
* The pulled-back kernel is `a / (2 sinh(a(z-w)/2))`, where `a = 2π/β`, and changes
  sign after one imaginary-time period.
* At fixed separated complex points, the kernel tends to `1/(z-w)` as `β → ∞`.
* For `β > 0`, the equal-time kernel is positive at positive separation. Reweighting it
  by `exp(πx/β)` gives the long-distance limit `2π/β`.

## iii. Table of contents

* A. The cylinder map and fermion kernel.
* B. The Jacobian and fermion boundary condition.
* C. The complex zero-temperature limit.
* D. The equal-time kernel and its long-distance decay.

## iv. References

* [P. Ginsparg, *Applied Conformal Field Theory*
  (§3.2, p. 30; §7.1, (7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. His negative
  plane kernel becomes the positive kernel used here under `χ = iψ`.
  The source's cylinder has circumference `2π`. This module derives the rescaling
  to circumference `β`, the exponential half-weight branch, the hyperbolic form
  and both analytic limits from that contraction and transformation law.

Related work credits the LeanVOA project of Fedor K. Popov and Leonardo Rastelli,
including the free-fermion CAR/locality development in `VOA/Examples/FreeFermion.lean`
at commit `b38cd3d8adb991088a070cd1621d0fb2a6f0eee3`. No LeanVOA code is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.ThermalFermion

open Filter
open scoped Topology

/-! ## A. The cylinder map and fermion kernel -/

/-- For every real circumference parameter $\beta$, define $a_\beta=2\pi/\beta$, with $a_0=0$ under
totalized real division.

Source: The circumference rescaling and totalized parameter convention are prescribed here. -/
noncomputable def thermalScale (β : ℝ) : ℝ := 2 * Real.pi / β

/-- For $\beta\in\mathbb R$ and $z\in\mathbb C$, define $f_\beta(z)=\exp(a_\beta z)$, where
$a_\beta=2\pi/\beta$ with $a_0=0$.

Source: the exponential cylinder-to-plane map for circumference $2\pi$ is given in [P.
Ginsparg, *Applied Conformal Field Theory* (§7.1, (7.1), p. 81)][ginsparg1988appliedcft]. The
rescaling to $\beta$ is defined here. -/
noncomputable def cylinderCoordinate (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((thermalScale β : ℂ) * z)

/-- For real $\beta$ and complex $z$, define $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$, with
$a_\beta=2\pi/\beta$ and $a_0=0$. The square root is real and is zero for nonpositive inputs,
so $J_\beta=0$ when $\beta\le0$. For $\beta>0$, this is the chosen continuous square root of
the complex derivative of $f_\beta(z)=\exp(a_\beta z)$.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§7.1, (7.1)–(7.3), p.
81)][ginsparg1988appliedcft] supplies the primary-field law and half-integer-spin boundary
condition at circumference $2\pi$. The rescaling to $\beta$ and exponential half-weight
convention are derived here. -/
noncomputable def halfJacobian (β : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (thermalScale β) : ℂ) * Complex.exp ((thermalScale β : ℂ) * z / 2)

/-- For real $\beta$ and complex $z,w$, define
$K_\beta(z,w)=J_\beta(z)J_\beta(w)/(f_\beta(z)-f_\beta(w))$, where $a_\beta=2\pi/\beta$ with
$a_0=0$, $f_\beta(z)=\exp(a_\beta z)$ and $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$. The
real square root is zero on nonpositive inputs, and complex division is totalized at zero. This
pulls back the positive plane kernel; the sign convention is $\chi=i\psi$.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
noncomputable def thermalContraction (β : ℝ) (z w : ℂ) : ℂ :=
  halfJacobian β z * halfJacobian β w *
    (cylinderCoordinate β z - cylinderCoordinate β w)⁻¹

/-- For real $\beta,x$, define $g_\beta(x)=\operatorname{Re}K_\beta(x,0)$, where, for complex
$z,w$, $K_\beta(z,w)=J_\beta(z)J_\beta(w)/(f_\beta(z)-f_\beta(w))$, $f_\beta(z)=\exp(a_\beta
z)$ and $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$. Here $a_\beta=2\pi/\beta$ with $a_0=0$,
the real square root is zero on nonpositive inputs, and complex division is totalized at zero.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
noncomputable def equalTimeContraction (β x : ℝ) : ℝ :=
  (thermalContraction β (x : ℂ) 0).re

/-! ## B. The Jacobian and fermion boundary condition -/

private lemma thermalScale_pos {β : ℝ} (hβ : 0 < β) : 0 < thermalScale β :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) hβ

/-- For every $\beta\in\mathbb R$ and $z\in\mathbb C$, the function
$f_\beta(\zeta)=\exp(a_\beta\zeta)$ has complex derivative $a_\beta f_\beta(z)$ at $z$, where
$a_\beta=2\pi/\beta$ with $a_0=0$.

Source: Derived here by differentiating the exponential coordinate map stated in this
description. -/
lemma hasDerivAt_cylinderCoordinate (β : ℝ) (z : ℂ) :
    HasDerivAt (cylinderCoordinate β) ((thermalScale β : ℂ) * cylinderCoordinate β z) z := by
  have h := ((hasDerivAt_id z).const_mul (thermalScale β : ℂ)).cexp
  change HasDerivAt (cylinderCoordinate β) _ z at h
  refine h.congr_deriv ?_
  dsimp [cylinderCoordinate, id]
  ring

/-- For every real $\beta$ and complex $z$, $f_\beta'(z)=a_\beta f_\beta(z)$, where
$f_\beta(\zeta)=\exp(a_\beta\zeta)$ and $a_\beta=2\pi/\beta$ with $a_0=0$.

Source: Derived here by differentiating the exponential coordinate map stated in this
description. -/
lemma deriv_cylinderCoordinate (β : ℝ) (z : ℂ) :
    deriv (cylinderCoordinate β) z = (thermalScale β : ℂ) * cylinderCoordinate β z :=
  (hasDerivAt_cylinderCoordinate β z).deriv

/-- For real $\beta>0$ and complex $z$, $J_\beta(z)^2=f_\beta'(z)$, where $a_\beta=2\pi/\beta$,
$f_\beta(z)=\exp(a_\beta z)$ and $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$ uses the positive
real square root.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
lemma halfJacobian_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    halfJacobian β z ^ 2 = deriv (cylinderCoordinate β) z := by
  rw [deriv_cylinderCoordinate]
  dsimp [halfJacobian, cylinderCoordinate]
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (thermalScale_pos hβ).le,
    ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma thermalScale_mul_period {β : ℝ} (hβ : β ≠ 0) :
    (thermalScale β : ℂ) * (β : ℂ) = 2 * Real.pi := by
  rw [thermalScale]
  push_cast
  field_simp [hβ]

/-- For real $\beta\ne0$ and complex $z$, $f_\beta(z+i\beta)=f_\beta(z)$, where
$f_\beta(\zeta)=\exp(2\pi\zeta/\beta)$.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§7.1, (7.1)–(7.3), p.
81)][ginsparg1988appliedcft] supplies the primary-field law and half-integer-spin boundary
condition at circumference $2\pi$. The rescaling to $\beta$ and exponential half-weight
convention are derived here. -/
lemma cylinderCoordinate_periodic {β : ℝ} (hβ : β ≠ 0) (z : ℂ) :
    cylinderCoordinate β (z + β * Complex.I) = cylinderCoordinate β z := by
  have hperiod := thermalScale_mul_period hβ
  dsimp [cylinderCoordinate]
  rw [mul_add, ← mul_assoc, hperiod, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- For real $\beta\ne0$ and complex $z$, $J_\beta(z+i\beta)=-J_\beta(z)$, where
$a_\beta=2\pi/\beta$ and $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$ uses the real square
root, defined as zero on nonpositive inputs.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§7.1, (7.1)–(7.3), p.
81)][ginsparg1988appliedcft] supplies the primary-field law and half-integer-spin boundary
condition at circumference $2\pi$. The rescaling to $\beta$ and exponential half-weight
convention are derived here. -/
lemma halfJacobian_antiperiodic {β : ℝ} (hβ : β ≠ 0) (z : ℂ) :
    halfJacobian β (z + β * Complex.I) = -halfJacobian β z := by
  have hperiod := thermalScale_mul_period hβ
  have hsplit : (thermalScale β : ℂ) * (z + β * Complex.I) / 2 =
      (thermalScale β : ℂ) * z / 2 + Real.pi * Complex.I := by
    rw [mul_add, ← mul_assoc, hperiod]
    ring
  dsimp [halfJacobian]
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- For real $\beta\ne0$ and complex $z,w$, $K_\beta(z+i\beta,w)=-K_\beta(z,w)$. Here
$a_\beta=2\pi/\beta$, $f_\beta(z)=\exp(a_\beta z)$, $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta
z/2)$ and $K_\beta(z,w)=J_\beta(z)J_\beta(w)/(f_\beta(z)-f_\beta(w))$. The real square root is
zero on nonpositive inputs and complex division is totalized at zero.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
theorem thermalContraction_antiperiodic {β : ℝ} (hβ : β ≠ 0) (z w : ℂ) :
    thermalContraction β (z + β * Complex.I) w = -thermalContraction β z w := by
  rw [thermalContraction, cylinderCoordinate_periodic hβ, halfJacobian_antiperiodic hβ]
  simp only [thermalContraction, neg_mul]

private lemma coordinate_difference (β : ℝ) (z w : ℂ) :
    cylinderCoordinate β z - cylinderCoordinate β w =
      (Complex.exp ((thermalScale β : ℂ) * z / 2) *
        Complex.exp ((thermalScale β : ℂ) * w / 2)) *
        (2 * Complex.sinh ((thermalScale β : ℂ) * (z - w) / 2)) := by
  rw [Complex.two_sinh, mul_sub]
  simp only [← Complex.exp_add]
  dsimp [cylinderCoordinate]
  congr 1 <;> congr 1 <;> ring

private lemma halfJacobian_mul {β : ℝ} (hβ : 0 < β) (z w : ℂ) :
    halfJacobian β z * halfJacobian β w =
      (Complex.exp ((thermalScale β : ℂ) * z / 2) *
        Complex.exp ((thermalScale β : ℂ) * w / 2)) * (thermalScale β : ℂ) := by
  dsimp [halfJacobian]
  calc
    _ = (Complex.exp ((thermalScale β : ℂ) * z / 2) *
        Complex.exp ((thermalScale β : ℂ) * w / 2)) *
        (Real.sqrt (thermalScale β) : ℂ) ^ 2 := by ring
    _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt (thermalScale_pos hβ).le]

/-- For real $\beta>0$ and complex $z,w$, $K_\beta(z,w)=a_\beta/(2\sinh(a_\beta(z-w)/2))$, where
$a_\beta=2\pi/\beta$ and $K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$
with $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$. Both divisions are totalized at zero
denominators; physical separated-point correlators use distinct exponential images. The
positive plane-kernel convention uses $\chi=i\psi$.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
theorem thermalContraction_eq_sinh {β : ℝ} (hβ : 0 < β) (z w : ℂ) :
    thermalContraction β z w = (thermalScale β : ℂ) /
      (2 * Complex.sinh ((thermalScale β : ℂ) * (z - w) / 2)) := by
  let c := Complex.exp ((thermalScale β : ℂ) * z / 2) *
    Complex.exp ((thermalScale β : ℂ) * w / 2)
  have hc : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hnum : halfJacobian β z * halfJacobian β w = c * (thermalScale β : ℂ) :=
    halfJacobian_mul hβ z w
  rw [thermalContraction, hnum, coordinate_difference, ← div_eq_mul_inv]
  exact mul_div_mul_left _ _ hc

/-- For real $\beta>0$ and complex $z,w$, $K_\beta(z,w)=a_\beta\exp(a_\beta(z+w)/2)/(\exp(a_\beta
z)-\exp(a_\beta w))$, where $a_\beta=2\pi/\beta$ and
$K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$ with
$J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$. Complex division is totalized at zero.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
lemma thermalContraction_eq_exp {β : ℝ} (hβ : 0 < β) (z w : ℂ) :
    thermalContraction β z w = (thermalScale β : ℂ) *
      Complex.exp ((thermalScale β : ℂ) * (z + w) / 2) /
        (Complex.exp ((thermalScale β : ℂ) * z) -
          Complex.exp ((thermalScale β : ℂ) * w)) := by
  rw [thermalContraction, halfJacobian_mul hβ, ← Complex.exp_add, div_eq_mul_inv]
  have harg : (thermalScale β : ℂ) * z / 2 + (thermalScale β : ℂ) * w / 2 =
      (thermalScale β : ℂ) * (z + w) / 2 := by ring
  simp only [div_eq_mul_inv] at harg ⊢
  rw [harg]
  dsimp [cylinderCoordinate]
  ring

/-! ## C. The complex zero-temperature limit -/

private lemma thermalScale_tendsto_zero : Tendsto thermalScale atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => (2 * Real.pi) * β⁻¹) atTop
      (𝓝 ((2 * Real.pi) * 0)) := tendsto_const_nhds.mul tendsto_inv_atTop_zero
  change Tendsto (fun β : ℝ => 2 * Real.pi / β) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero] using h

private lemma hasDerivAt_exp_difference (z w : ℂ) :
    HasDerivAt (fun a : ℂ => Complex.exp (a * z) - Complex.exp (a * w)) (z - w) 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).mul_const z).cexp).sub
    (((hasDerivAt_id (0 : ℂ)).mul_const w).cexp)
  change HasDerivAt (fun a : ℂ => Complex.exp (a * z) - Complex.exp (a * w)) _ 0 at h
  refine h.congr_deriv ?_
  simp only [id_eq, zero_mul, Complex.exp_zero, one_mul]

/-- For fixed complex points $z\ne w$, $K_\beta(z,w)\to1/(z-w)$ as the real parameter
$\beta\to+\infty$. Here $a_\beta=2\pi/\beta$ with $a_0=0$,
$J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$ and
$K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$. The real square root is
zero on nonpositive inputs and complex division is totalized at zero. The limit is the positive
plane kernel under $\chi=i\psi$.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
theorem thermalContraction_zero_temperature {z w : ℂ} (hzw : z ≠ w) :
    Tendsto (fun β : ℝ => thermalContraction β z w) atTop (𝓝 ((z - w)⁻¹)) := by
  have ha : Tendsto (fun β : ℝ => (thermalScale β : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp thermalScale_tendsto_zero
    change Tendsto (fun β : ℝ => (thermalScale β : ℂ)) atTop (𝓝 (0 : ℂ)) at h
    exact h
  have hne : ∀ᶠ β : ℝ in atTop, (thermalScale β : ℂ) ∈ ({0} : Set ℂ)ᶜ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    change (thermalScale β : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (thermalScale_pos hβ))
  have hane : Tendsto (fun β : ℝ => (thermalScale β : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    exact (ha.inf (tendsto_principal.mpr hne)).mono_left (le_inf le_rfl le_rfl)
  have hs : Tendsto (fun a : ℂ => a⁻¹ *
      (Complex.exp (a * z) - Complex.exp (a * w))) (𝓝[≠] 0) (𝓝 (z - w)) := by
    simpa only [zero_add, zero_mul, Complex.exp_zero, sub_self, sub_zero, smul_eq_mul]
      using (hasDerivAt_exp_difference z w).tendsto_slope_zero
  have hd := hs.comp hane
  have he : Tendsto (fun β : ℝ => (thermalScale β : ℂ) * (z + w) / 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (ha.mul_const (z + w)).div_const (2 : ℂ)
  have hn := (Complex.continuous_exp.tendsto 0).comp he
  have h := hn.div hd (sub_ne_zero.mpr hzw)
  change Tendsto (fun β : ℝ =>
    Complex.exp ((thermalScale β : ℂ) * (z + w) / 2) /
      ((thermalScale β : ℂ)⁻¹ * (Complex.exp ((thermalScale β : ℂ) * z) -
        Complex.exp ((thermalScale β : ℂ) * w)))) atTop
    (𝓝 (Complex.exp 0 / (z - w))) at h
  simp only [Complex.exp_zero, one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [thermalContraction_eq_exp hβ]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-! ## D. The equal-time kernel and its long-distance decay -/

/-- For real $\beta>0$ and $x\in\mathbb R$, $g_\beta(x)=a_\beta\exp(a_\beta x/2)/(\exp(a_\beta
x)-1)$, where $a_\beta=2\pi/\beta$ and $g_\beta(x)=\operatorname{Re}K_\beta(x,0)$. Here, for
complex $z,w$, $K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$ and
$J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$. Both real and complex divisions are totalized at
zero.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
lemma equalTimeContraction_eq_exp {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    equalTimeContraction β x = thermalScale β * Real.exp (thermalScale β * x / 2) /
      (Real.exp (thermalScale β * x) - 1) := by
  have hc : thermalContraction β (x : ℂ) 0 =
      ((thermalScale β * Real.exp (thermalScale β * x / 2) /
        (Real.exp (thermalScale β * x) - 1) : ℝ) : ℂ) := by
    rw [thermalContraction_eq_exp hβ]
    push_cast
    simp only [add_zero, mul_zero, Complex.exp_zero]
  unfold equalTimeContraction
  rw [hc]
  rfl

/-- For real $\beta>0$ and real separation $x>0$, $g_\beta(x)>0$, where $a_\beta=2\pi/\beta$,
$J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$, for complex $z,w$,
$K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$, and
$g_\beta(x)=\operatorname{Re}K_\beta(x,0)$. The square root is the positive real one, and
complex division is totalized at zero.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
lemma equalTimeContraction_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    0 < equalTimeContraction β x := by
  rw [equalTimeContraction_eq_exp hβ]
  exact div_pos (mul_pos (thermalScale_pos hβ) (Real.exp_pos _))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (thermalScale_pos hβ) hx)))

private lemma equalTimeContraction_reweighted {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    Real.exp (thermalScale β * x / 2) * equalTimeContraction β x =
      thermalScale β / (1 - Real.exp (-(thermalScale β * x))) := by
  have he : Real.exp (thermalScale β * x) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hd : Real.exp (thermalScale β * x) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (mul_pos (thermalScale_pos hβ) hx)))
  have hsq : Real.exp (thermalScale β * x / 2) ^ 2 =
      Real.exp (thermalScale β * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hinv : 1 - (Real.exp (thermalScale β * x))⁻¹ =
      (Real.exp (thermalScale β * x) - 1) / Real.exp (thermalScale β * x) := by
    field_simp [he]
  rw [equalTimeContraction_eq_exp hβ, Real.exp_neg, hinv]
  calc
    _ = thermalScale β * Real.exp (thermalScale β * x / 2) ^ 2 /
        (Real.exp (thermalScale β * x) - 1) := by ring
    _ = _ := by
      rw [hsq]
      field_simp [he, hd]

/-- For real $\beta>0$, $\exp(\pi x/\beta)g_\beta(x)\to2\pi/\beta$ as real $x\to+\infty$. Here
$a_\beta=2\pi/\beta$, $J_\beta(z)=\sqrt{a_\beta}\exp(a_\beta z/2)$, for complex $z,w$,
$K_\beta(z,w)=J_\beta(z)J_\beta(w)/(\exp(a_\beta z)-\exp(a_\beta w))$, and
$g_\beta(x)=\operatorname{Re}K_\beta(x,0)$, using the positive real square root and totalized
complex division. The nonzero limit fixes both the decay exponent and its leading prefactor.

Source: the negative plane contraction and the primary-field transformation for circumference
$2\pi$ are given in [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30; §7.1,
(7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. The conversion $\chi=i\psi$, rescaling to
circumference $\beta$, exponential half-weight branch and the stated analytic identities or
limits are derived here. -/
theorem equalTimeContraction_long_distance {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.exp (thermalScale β * x / 2) *
      equalTimeContraction β x) atTop (𝓝 (thermalScale β)) := by
  have ha : Tendsto (fun x : ℝ => thermalScale β * x) atTop atTop :=
    tendsto_id.const_mul_atTop (thermalScale_pos hβ)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  have hd : Tendsto (fun x : ℝ => 1 - Real.exp (-(thermalScale β * x))) atTop
      (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub he
  have h := (tendsto_const_nhds (x := thermalScale β)).div hd (by norm_num : (1 : ℝ) - 0 ≠ 0)
  change Tendsto (fun x : ℝ => thermalScale β /
    (1 - Real.exp (-(thermalScale β * x)))) atTop (𝓝 (thermalScale β / (1 - 0))) at h
  simp only [sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (equalTimeContraction_reweighted hβ hx).symm

end ConformalFieldTheory.ThermalFermion
