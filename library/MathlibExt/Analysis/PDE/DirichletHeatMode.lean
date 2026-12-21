/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.DirichletSineEigenfunctions

/-!
# Single-mode solution of the Dirichlet heat equation

For any real diffusivity and positive interval length, the first sine mode with exponential
time decay solves the heat equation with zero endpoint values and its sine profile as initial
data. The spatial calculation rescales the first Dirichlet sine eigenfunction on $[0,1]$.

## References

* Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11,
  §4.6.2, the separated solution $u_n(x,t)$ at $n=1$,
  https://www.jirka.org/diffyqs/html/heateq_section.html#heateq_section-4.
-/

public section

namespace MathlibExt.Analysis.PDE

open MathlibExt.Analysis.ODE.GreensOperator (sineBasisFun)
open MathlibExt.Analysis.ODE.DirichletSineEigenfunctions

/-- **Single-mode solution of the Dirichlet heat equation.** For any real diffusivity $\kappa$
(Lebl assumes $\kappa > 0$; the algebraic identity for arbitrary real $\kappa$ is derived here)
and length $\ell > 0$, let $u(t,x) = e^{-\kappa\pi^2 t/\ell^2}\sin(\pi x/\ell)$.
The ordinary derivatives of the time and space slices satisfy $u_t = \kappa u_{xx}$ for
$t \ge 0$ and $x \in [0,\ell]$, including the endpoints, using the formula on all of $\mathbb R^2$.
For $t \ge 0$ both boundary values $u(t,0)$ and $u(t,\ell)$ vanish, and for $x \in [0,\ell]$
the initial value is $u(0,x) = \sin(\pi x/\ell)$. Taking $\ell=1$ gives the unit-interval mode.
This is the $n=1$ separated solution in Jiří Lebl, *Notes on Diffy Qs: Differential Equations
for Engineers*, version 6.11, §4.6.2. -/
theorem dirichlet_heat_single_mode (κ ℓ : ℝ) (hℓ : 0 < ℓ) :
    let u := fun t x : ℝ => Real.exp ((-κ * Real.pi ^ 2 / ℓ ^ 2) * t) * Real.sin (Real.pi * x / ℓ)
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc 0 ℓ, deriv (fun s => u s x) t = κ * iteratedDeriv 2 (u t) x) ∧
      (∀ t : ℝ, 0 ≤ t → u t 0 = 0 ∧ u t ℓ = 0) ∧
      (∀ x ∈ Set.Icc 0 ℓ, u 0 x = Real.sin (Real.pi * x / ℓ)) := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · intro t _ x _
    have ht : HasDerivAt (fun s : ℝ => (-κ * Real.pi ^ 2 / ℓ ^ 2) * s)
        (-κ * Real.pi ^ 2 / ℓ ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-κ * Real.pi ^ 2 / ℓ ^ 2)
    have hspace : u t = fun y =>
        Real.exp ((-κ * Real.pi ^ 2 / ℓ ^ 2) * t) / Real.sqrt 2 * sineBasisFun 1 (ℓ⁻¹ * y) := by
      funext y
      have harg : Real.pi * y / ℓ = Real.pi * (ℓ⁻¹ * y) := by ring
      have hsqrt : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      simp [u, sineBasisFun, harg, ← mul_assoc, div_mul_cancel₀ _ hsqrt]
    have hsmooth : ContDiff ℝ 2 (sineBasisFun 1) := (dirichletSine_contDiff 1).of_le le_top
    have hxx : iteratedDeriv 2 (u t) x = -(Real.pi / ℓ) ^ 2 * u t x := by
      rw [hspace, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hsmooth]
      simp [dirichletSine_iteratedDeriv_two, dirichletLaplacianEigenvalue, div_eq_mul_inv]; ring
    calc
      deriv (fun s => u s x) t = (-κ * Real.pi ^ 2 / ℓ ^ 2) * u t x := by
        dsimp only [u]
        rw [(ht.exp.mul_const (Real.sin (Real.pi * x / ℓ))).deriv]
        ring
      _ = κ * iteratedDeriv 2 (u t) x := by
        rw [hxx, div_pow]
        ring
  · intro t _
    exact ⟨by simp [u], by simp [u, mul_div_cancel_right₀ _ hℓ.ne', Real.sin_pi]⟩
  · intro x _
    simp [u]

end MathlibExt.Analysis.PDE
