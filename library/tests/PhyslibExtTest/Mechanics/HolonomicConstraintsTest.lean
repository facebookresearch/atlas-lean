/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import PhyslibExt.Mechanics.HolonomicConstraints

/-!
# Holonomic constraint level checks

Concrete consumers of `PhyslibExt.Mechanics.HolonomicConstraints` for the constraint
$g(x) = x_0^2 - 1$ in one variable: it is $C^2$, its Jacobian $2 x_0$ and the second-derivative
term $2 v_0^2$ are evaluated, the pair $(q, v) = (1, 0)$ is consistent while $(1, 1)$ violates the
velocity level, and at $(q, v) = (1, 1)$ the acceleration $-1$ satisfies the acceleration level
while $0$ does not.

## i. Overview

These are elaboration and non-vacuity checks, not new results.
-/

namespace PhyslibExtTest.Mechanics.HolonomicConstraints

open PhyslibExt.Mechanics.HolonomicConstraints MetaMathlibExt
open scoped Matrix

/-- The map $x \mapsto x_0^2 - 1$ is $C^2$. -/
private theorem contDiff_sq_sub_one :
    ContDiff ℝ 2 (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1) :=
  contDiff_pi.2 fun _ => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).sub contDiff_const

/-- The Jacobian of $x \mapsto x_0^2 - 1$ is the $1 \times 1$ matrix $2 q_0$. -/
private theorem jacobianMatrix_sq_sub_one (q : Fin 1 → ℝ) :
    jacobianMatrix (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1) q = fun _ _ => 2 * q 0 := by
  funext i j
  rw [jacobianMatrix_apply]
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have : HasDerivAt (fun t : ℝ => (q + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0 ^ 2 - 1)
      (2 * q 0) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).pow 2).sub_const 1
    simpa [Pi.single_apply] using h
  simpa using this.deriv

/-- The second derivative of $x \mapsto x_0^2 - 1$ on the pair $(v, v)$ is $2 v_0^2$. -/
private theorem fderiv_fderiv_sq_sub_one (q v : Fin 1 → ℝ) :
    fderiv ℝ (fderiv ℝ fun x : Fin 1 → ℝ => x 0 ^ 2 - 1) q v v = 2 * v 0 ^ 2 := by
  have h1 : fderiv ℝ (fun x : Fin 1 → ℝ => x 0 ^ 2 - 1) =
      fun x => (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 := by
    funext x
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).pow 2).sub_const 1
    rw [h.fderiv]
    ext v
    simp
  rw [h1]
  have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) q).const_mul 2).smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  rw [h2.fderiv]
  simp
  ring

-- At the position `1` with velocity `0` the pair is consistent.
example : IsConsistent (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1) contDiff_sq_sub_one
    ![1] ![0] := by
  refine ⟨?_, ?_⟩
  · funext i
    simp
  · rw [VelocityConstraint, jacobianMatrix_sq_sub_one]
    funext i
    simp [Matrix.mulVec, dotProduct]

-- At the position `1` the velocity `1` leaves the constraint set: `G(q) v = 2 ≠ 0`.
example : ¬ VelocityConstraint (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1)
    contDiff_sq_sub_one ![1] ![1] := by
  rw [VelocityConstraint, jacobianMatrix_sq_sub_one]
  intro h
  have := congrFun h 0
  simp [Matrix.mulVec, dotProduct] at this

-- At `(q, v) = (1, 1)` the acceleration `-1` satisfies the acceleration level:
-- `G(q) a + D²g(q)[v, v] = 2 * (-1) + 2 * 1 ^ 2 = 0`.
example : AccelerationConstraint (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1)
    contDiff_sq_sub_one ![1] ![1] ![-1] := by
  rw [AccelerationConstraint, jacobianMatrix_sq_sub_one]
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, fderiv_fderiv_sq_sub_one]
  simp [Matrix.mulVec, dotProduct]

-- ... and the acceleration `0` does not: the left side is `2 * 1 ^ 2 = 2`.
example : ¬ AccelerationConstraint (fun x : Fin 1 → ℝ => fun _ : Fin 1 => x 0 ^ 2 - 1)
    contDiff_sq_sub_one ![1] ![1] ![0] := by
  rw [AccelerationConstraint, jacobianMatrix_sq_sub_one]
  intro h
  have := congrFun h 0
  simp only [Pi.add_apply, Pi.zero_apply, fderiv_fderiv_sq_sub_one] at this
  simp [Matrix.mulVec, dotProduct] at this

end PhyslibExtTest.Mechanics.HolonomicConstraints
