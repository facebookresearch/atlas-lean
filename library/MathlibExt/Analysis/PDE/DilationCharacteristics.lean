/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dilation characteristics of transport in the plane

For the transport operator $u\mapsto u_t+xu_x$ on the $(x,t)$-plane, the characteristics are the
curves $\tau\mapsto(se^\tau,\tau)$. Along such a curve the derivative of a differentiable function
is the transport operator applied to it, and a function whose derivative vanishes along every such
curve is constant on each of them.

## Main results

* `MathlibExt.Analysis.PDE.hasDerivAt_comp_dilation`: for differentiable $u$, the derivative of
  $u(se^\tau,\tau)$ is $u_t+xu_x$ at $(se^\tau,\tau)$.
* `MathlibExt.Analysis.PDE.eq_comp_dilation_zero`: a function with derivative zero along every
  dilation characteristic satisfies $w(x,t)=w(xe^{-t},0)$.

## Implementation notes

A point $(x,t)$ of the plane is a vector `![x, t] : Fin 2 → ℝ`, with $x$ the coordinate `0` and $t$
the coordinate `1`, and $u_x$, $u_t$ are main's `MetaMathlibExt.partialDeriv u 0` and
`MetaMathlibExt.partialDeriv u 1`. The proofs are Mathlib's chain rule and
`is_const_of_deriv_eq_zero`.
-/

public section

open MetaMathlibExt Real

namespace MathlibExt.Analysis.PDE

/-- **Derivative along a dilation characteristic.** Let $u$ be differentiable on the
$(x,t)$-plane and let $s\in\mathbb R$. The derivative of $\tau\mapsto u(se^\tau,\tau)$ at $\tau$ is
$u_t+xu_x$ at the point $(x,t)=(se^\tau,\tau)$.

Source: derived here, from Mathlib's chain rule `HasFDerivAt.comp_hasDerivAt` and main's
`MetaMathlibExt.partialDeriv_eq_fderiv_apply`. -/
theorem hasDerivAt_comp_dilation {u : (Fin 2 → ℝ) → ℝ} (hu : Differentiable ℝ u) (s τ : ℝ) :
    HasDerivAt (fun τ => u ![s * exp τ, τ])
      (partialDeriv u 1 ![s * exp τ, τ] + s * exp τ * partialDeriv u 0 ![s * exp τ, τ]) τ := by
  have hγ : HasDerivAt (fun τ : ℝ => (![s * exp τ, τ] : Fin 2 → ℝ)) ![s * exp τ, 1] τ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (hasDerivAt_exp τ).const_mul s
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hasDerivAt_id' τ
  have h := (hu ![s * exp τ, τ]).hasFDerivAt.comp_hasDerivAt τ hγ
  have hv : (![s * exp τ, 1] : Fin 2 → ℝ) =
      (s * exp τ) • Pi.single 0 1 + (1 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    ← partialDeriv_eq_fderiv_apply u 0 _ (hu _), ← partialDeriv_eq_fderiv_apply u 1 _ (hu _)] at h
  simp only [Function.comp_def] at h
  convert h using 1
  ring

/-- **Constancy along dilation characteristics.** Let $w$ be a function on the $(x,t)$-plane such
that, for every $s\in\mathbb R$, the function $\tau\mapsto w(se^\tau,\tau)$ has derivative zero at
every $\tau$. Then $w(x,t)=w(xe^{-t},0)$ for all $x$ and $t$.

Source: this is a corollary of Mathlib's `is_const_of_deriv_eq_zero`. -/
theorem eq_comp_dilation_zero {w : (Fin 2 → ℝ) → ℝ}
    (hw : ∀ s τ : ℝ, HasDerivAt (fun τ => w ![s * exp τ, τ]) 0 τ) (x t : ℝ) :
    w ![x, t] = w ![x * exp (-t), 0] := by
  have hc := is_const_of_deriv_eq_zero (fun τ => (hw (x * exp (-t)) τ).differentiableAt)
    (fun τ => (hw (x * exp (-t)) τ).deriv) t 0
  rwa [exp_zero, mul_one, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at hc

end MathlibExt.Analysis.PDE
