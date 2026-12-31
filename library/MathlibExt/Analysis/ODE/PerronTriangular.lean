/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perron's triangular system

Two derivatives describe different features of the system. The time derivative of the phase
gives the oscillating part of the second diagonal coefficient. At fixed positive time, the
derivative of the vector field with respect to the state removes the quadratic forcing at zero.
-/

namespace MathlibExt.Analysis.ODE

/-- **Phase in Perron's triangular system.** Write `h(t) = t sin(log t)` for the time-dependent
term in the second exponent of the unperturbed propagator. The real logarithm is the natural
logarithm. The formula defines a total real function in Lean and is used at positive times.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §3.7, p. 101, Perron example after Corollary 3.27)][teschl2012ode].
The propagator contains this expression. The name for it is introduced here. -/
@[expose] public noncomputable def perronPhase (t : ℝ) : ℝ :=
  t * Real.sin (Real.log t)

/-- **Perron's triangular system.** For a real parameter `α`, positive time `t` and state
`(u,v)` in the Euclidean plane, this is the vector field of the system

$$
u' = -\alpha u, \qquad v' = [-2\alpha + \sin(\log t) + \cos(\log t)] v + u^2.
$$

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §3.7, p. 101, Perron example after Corollary 3.27)][teschl2012ode],
the displayed matrix and nonlinear perturbation. -/
@[expose] public noncomputable def perronTriangularField (α : ℝ) (t : Set.Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-α * x 0, (-2 * α + Real.sin (Real.log t) + Real.cos (Real.log t)) * x 1 + x 0 ^ 2]

/-- **Linearization of Perron's triangular system at zero.** Let `α` be real and `t > 0`.
For `h(t) = t sin(log t)` the time derivative is `h′(t) = sin(log t) + cos(log t)`.
At this fixed time the field sends `(u,v)` to `(−αu, (−2α + h′(t))v + u²)`.
Its Fréchet derivative in the Euclidean state at the origin acts on any increment `(u,v)`
by `(−αu, (−2α + h′(t))v)`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §3.7, p. 101, Perron example after Corollary 3.27)][teschl2012ode]
gives the linear part and the perturbation. Both derivative statements are verified here. -/
public theorem perronTriangularField_linearization (α : ℝ) (t : Set.Ioi (0 : ℝ)) :
    HasDerivAt perronPhase (Real.sin (Real.log t) + Real.cos (Real.log t)) (t : ℝ) ∧
      HasFDerivAt (perronTriangularField α t) (fderiv ℝ (perronTriangularField α t) 0) 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (perronTriangularField α t) 0 x =
        !₂[-α * x 0, (-2 * α + Real.sin (Real.log t) + Real.cos (Real.log t)) * x 1] := by
  constructor
  · have ht : (t : ℝ) ≠ 0 := t.property.ne'
    refine ((hasDerivAt_id' (t : ℝ)).fun_mul (Real.hasDerivAt_log ht).sin).congr_deriv ?_
    rw [one_mul, mul_left_comm (t : ℝ), mul_inv_cancel₀ ht, mul_one]
  let E := EuclideanSpace ℝ (Fin 2)
  have hu := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : E) 0
  have hv := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : E) 1
  have hs : HasFDerivAt (fun x : E => x 0 ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using hu.pow 2
  have hx := hu.const_mul (-α)
  have hy := (hv.const_mul (-2 * α + Real.sin (Real.log t) + Real.cos (Real.log t))).add hs
  rw [add_zero] at hy
  have hd : DifferentiableAt ℝ (perronTriangularField α t) 0 := by
    rw [differentiableAt_piLp 2, Fin.forall_fin_two]
    exact ⟨hx.differentiableAt, hy.differentiableAt⟩
  refine ⟨hd.hasFDerivAt, fun x => ?_⟩
  have hproj (i : Fin 2) :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (perronTriangularField α t 0) i).comp 0 hd.hasFDerivAt
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  exact ⟨DFunLike.congr_fun ((hproj 0).unique hx) x,
    DFunLike.congr_fun ((hproj 1).unique hy) x⟩

end MathlibExt.Analysis.ODE
