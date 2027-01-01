/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.ReactionWheelArray
public import PhyslibExt.Mechanics.RigidMotionPorts
import PhyslibExt.Mechanics.AttitudePorts
import MathlibExt.Analysis.Calculus.DotProductGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Inertia and angular momentum of a spacecraft with reaction wheels

The axial momenta include the body rotation as well as the relative wheel spins.

## i. Overview

The inertia of the locked spacecraft already includes the axial inertias. Subtracting them
before adding the absolute wheel momenta avoids counting the body rotation twice.

## ii. Key results

`PhyslibExt.Physics.ArrayData.coupledArray` constructs the momentum history from the body and
wheel rates and uses `PhyslibExt.Physics.reactionWheelArray_dynamics` for the balance laws.

## iii. Table of contents

- A. Inertia and spin
- B. Coupled equations
- C. Rigid bus and fixed-axis motion

## iv. References

- `PhyslibExt.Mechanics.ReactionWheelArray`, `PhyslibExt.Mechanics.RigidMotionPorts` and
  `PhyslibExt.Mechanics.AttitudePorts` for the array, rigid-body and scalar balance laws.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace PhyslibExt.Physics

/-! ## A. Inertia and spin -/

/-- An array of at least three axisymmetric wheels with fixed unit body axes and positive
axial inertias. Removing their axial inertia tensors from the locked spacecraft inertia must
leave a symmetric positive-definite tensor. The axes need not be distinct or span space. -/
public structure ArrayData (m : ℕ) where
  /-- The number of wheels is at least three. -/
  enough : 3 ≤ m
  /-- Spin axes in body coordinates. -/
  axes : Fin m → Fin 3 → ℝ
  /-- Each axis has unit length. -/
  unit : ∀ i, axes i ⬝ᵥ axes i = 1
  /-- Axial rotor inertias. -/
  I : Fin m → ℝ
  /-- Each axial inertia is positive. -/
  pos : ∀ i, 0 < I i
  /-- Inertia tensor with the wheels locked. -/
  total : Matrix (Fin 3) (Fin 3) ℝ
  /-- The inertia remaining after removing the axial contributions is positive definite. -/
  bus_pos : (total - ∑ i, I i • vecMulVec (axes i) (axes i)).PosDef

namespace ArrayData

variable {m : ℕ} (A : ArrayData m)

/-- The bus inertia, obtained by subtracting each axial inertia times its axis outer product
from the locked inertia. -/
@[expose] public def J := A.total - ∑ i, A.I i • vecMulVec (A.axes i) (A.axes i)

/-- The `3 × m` matrix whose columns are the spin axes in body coordinates. -/
@[expose] public def axis := Matrix.of fun j i => A.axes i j

/-- Absolute axial momentum of wheel `i`: its inertia times the sum of the projection of body
rate `w` on its axis and its spin `r i` relative to the body. -/
@[expose] public def axial (w : Fin 3 → ℝ) (r : Fin m → ℝ) (i : Fin m) : ℝ :=
  A.I i * (A.axes i ⬝ᵥ w + r i)

private lemma momentum (w : Fin 3 → ℝ) (r : Fin m → ℝ) :
    A.J *ᵥ w + A.axis *ᵥ A.axial w r = A.total *ᵥ w + A.axis *ᵥ (fun i => A.I i * r i) := by
  rw [J, sub_mulVec, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_assoc]
  congr 1
  ext j
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Pi.add_apply, Finset.sum_apply]
  change ∑ i, A.axes i j * (A.I i * (A.axes i ⬝ᵥ w + r i)) =
    ∑ i, A.axes i j * (A.I i * r i) + ∑ i, A.I i * (A.axes i j * (A.axes i ⬝ᵥ w))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma axial_derivative (w : ℝ → Fin 3 → ℝ) (r : ℝ → Fin m → ℝ)
    (hw : Differentiable ℝ w) (hr : Differentiable ℝ r) (t : ℝ) :
    HasDerivAt (fun s => A.axial (w s) (r s)) (A.axial (deriv w t) (deriv r t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := hasDerivWithinAt_univ.mp
    (Real.hasDerivWithinAt_dotProduct (A.axes i) (hw t).hasDerivAt.hasDerivWithinAt)
  exact (h.add (hasDerivAt_pi.mp (hr t).hasDerivAt i)).const_mul (A.I i)

/-! ## B. Coupled equations -/

/-- On real time, let `w` and `r` be differentiable histories of the body angular velocity and the
wheel spins relative to the body. Return the body momentum history both as bus plus absolute
rotor momentum and as locked spacecraft plus relative rotor momentum. The derivative of the
axial momenta is the wheel torque `u` obtained by applying
`axial` to the rate derivatives. For any external body torque, Newton–Euler balance is equivalent
both to the coupled bus equation and to its solution for angular acceleration using `J⁻¹`.

Assume the rotation `R` from body to inertial coordinates satisfies `(R v)' = R (w × v)` for
all constant `v` at every real time. The inertial momentum derivative is the rotation of the
body balance's left side. Under balance with identically zero external torque, this derivative
vanishes and the inertial momentum is constant. At any instant of balance with zero wheel
torque, the wheel contribution to the bus torque is `-w × (axis h)`, which may vanish. -/
public def coupledArray (w : ℝ → Fin 3 → ℝ) (r : ℝ → Fin m → ℝ)
    (hw : Differentiable ℝ w) (hr : Differentiable ℝ r)
    (external : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ), HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (w t ⨯₃ v)) t) :
    let h := fun t => A.axial (w t) (r t)
    let u := fun t => A.axial (deriv w t) (deriv r t)
    {H : ℝ → Fin 3 → ℝ //
      (∀ t, H t = A.J *ᵥ w t + A.axis *ᵥ h t) ∧
      (∀ t, H t = A.total *ᵥ w t + A.axis *ᵥ (fun i => A.I i * r t i)) ∧
      (∀ t, deriv h t = u t) ∧
      (∀ t, deriv H t + w t ⨯₃ H t = external t ↔
        A.J *ᵥ deriv w t + w t ⨯₃ H t = -(A.axis *ᵥ u t) + external t) ∧
      (∀ t, deriv H t + w t ⨯₃ H t = external t ↔
        deriv w t = A.J⁻¹ *ᵥ ((-(A.axis *ᵥ u t) + external t - w t ⨯₃ (A.axis *ᵥ h t)) -
          w t ⨯₃ (A.J *ᵥ w t))) ∧
      (∀ t, HasDerivAt (fun s => (R s).1 *ᵥ H s) ((R t).1 *ᵥ (deriv H t + w t ⨯₃ H t)) t) ∧
      ((∀ t, deriv H t + w t ⨯₃ H t = external t) → (∀ t, external t = 0) →
        (∀ t, HasDerivAt (fun s => (R s).1 *ᵥ H s) 0 t) ∧
        (∀ s t, (R s).1 *ᵥ H s = (R t).1 *ᵥ H t)) ∧
      (∀ t, deriv H t + w t ⨯₃ H t = external t → u t = 0 →
        A.J *ᵥ deriv w t + w t ⨯₃ (A.J *ᵥ w t) = external t - w t ⨯₃ (A.axis *ᵥ h t))} := by
  let h := fun t => A.axial (w t) (r t)
  let u := fun t => A.axial (deriv w t) (deriv r t)
  have hd : ∀ t, HasDerivAt h (u t) t := A.axial_derivative w r hw hr
  obtain ⟨eq, transport, cons, bias⟩ :=
    reactionWheelArray_dynamics m A.axes A.J w h u external hw hd R hR
  let H := fun t => A.J *ᵥ w t + A.axis *ᵥ h t
  have e (t) : deriv H t + w t ⨯₃ H t = external t ↔
      A.J *ᵥ deriv w t + w t ⨯₃ H t = -(A.axis *ᵥ u t) + external t :=
    (eq t).trans (and_iff_left (hd t).deriv)
  refine ⟨H, fun _ => rfl, fun t => A.momentum _ _, fun t => (hd t).deriv, e, ?_, transport,
    cons, fun t he hz => bias t ((e t).mp he) hz⟩
  intro t
  rw [e, ← Mechanics.RigidMotionPorts.euler_solve_iff (show A.J.PosDef from A.bus_pos)]
  simp only [H, h, u, map_add, ← add_assoc, eq_sub_iff_add_eq]

/-! ## C. Rigid bus and fixed-axis motion -/

open Time Mechanics.RigidMotionPorts Units.EngineeringFrames in
/-- For a rigid bus with inertia `J` and center of mass at the body origin, assume the
orientation is entrywise `C²` on an open set of times. At any time there, the bus momentum
balance with motor and gyroscopic torques subtracted from the external torque is equivalent
to the array equation, for relative wheel rates `r` and their instantaneous derivatives `dr`.
This specializes `Mechanics.RigidMotionPorts.deriv_comAngularMomentum_eq_iff_euler`
to the effective bus torque. -/
public lemma rigid_bus_balance (M : RigidBodyMotion 3) {U : Set Time} (hU : IsOpen U)
    (hR : ∀ i j, ContDiffOn ℝ 2 (fun s => (M.orientation s).1 i j) U) (hc : M.centerOfMass = 0)
    (hJ : M.inertiaTensorAbout M.centerOfMass = A.J) {t : Time} (ht : t ∈ U)
    (r dr : Fin m → ℝ) (external : Fin 3 → ℝ) :
    let w := M.bodyAngularVelocity t
    let dw := ∂ₜ M.bodyAngularVelocity t
    let h := A.axial w r
    let u := A.axial dw dr
    ∂ₜ (comAngularMomentum M) t = bodyToInertialVec (M.orientation t)
        (-(A.axis *ᵥ u) + external - w ⨯₃ (A.axis *ᵥ h)) ↔
      A.J *ᵥ dw + w ⨯₃ (A.J *ᵥ w + A.axis *ᵥ h) = -(A.axis *ᵥ u) + external := by
  dsimp only
  rw [deriv_comAngularMomentum_eq_iff_euler M hU hR hc ht,
    inertialToBodyVec_bodyToInertialVec, hJ, eq_sub_iff_add_eq, map_add, add_assoc]

/-- For differentiable scalar rate `w` about wheel axis `i` and relative spins `r`, assume the
coupled equation with zero external torque on `[0,T]`. With `K` the locked inertia about that
axis and `p` the projection of relative wheel momentum, `K w + p` is constant there and the
change in `w` is minus the change in `p` divided by `K`. -/
public lemma fixed_axis_exchange (i : Fin m) (w : ℝ → ℝ) (r : ℝ → Fin m → ℝ)
    (hw : Differentiable ℝ w) (hr : Differentiable ℝ r) (T : ℝ) :
    let e := A.axes i
    let K := e ⬝ᵥ (A.total *ᵥ e)
    let p := fun t => e ⬝ᵥ (A.axis *ᵥ fun j => A.I j * r t j)
    (∀ t ∈ Set.Icc 0 T, A.J *ᵥ (deriv w t • e) + (w t • e) ⨯₃
      (A.J *ᵥ (w t • e) + A.axis *ᵥ A.axial (w t • e) (r t)) =
        -(A.axis *ᵥ A.axial (deriv w t • e) (deriv r t))) →
    ∀ t ∈ Set.Icc 0 T, K * w t + p t = K * w 0 + p 0 ∧ w t - w 0 = -(p t - p 0) / K := by
  intro e K p hbody
  have he : e ≠ 0 := by
    intro h
    have hu : e ⬝ᵥ e = 1 := A.unit i
    simp [h] at hu
  have htotal : A.total.PosDef := by
    have hsum : (∑ j, A.I j • vecMulVec (A.axes j) (A.axes j)).PosSemidef := by
      refine posSemidef_sum _ fun j _ => ?_
      simpa using (posSemidef_vecMulVec_self_star (A.axes j)).smul (A.pos j).le
    simpa using A.bus_pos.add_posSemidef hsum
  have hK : 0 < K := by simpa [K] using htotal.dotProduct_mulVec_pos he
  let dp := fun t => e ⬝ᵥ (A.axis *ᵥ fun j => A.I j * deriv r t j)
  have hp (t : ℝ) : HasDerivAt p (dp t) t := by
    simp only [p, dp, dotProduct_mulVec]
    apply hasDerivWithinAt_univ.mp
    apply Real.hasDerivWithinAt_dotProduct
    apply HasDerivAt.hasDerivWithinAt
    exact hasDerivAt_pi.mpr fun j => (hasDerivAt_pi.mp (hr t).hasDerivAt j).const_mul _
  refine Mechanics.AttitudePorts.wheel_momentum_exchange (T := T) (τ := fun _ => 0) hK
    (fun t _ => (hw t).hasDerivAt) (fun t _ => hp t) ?_ (fun _ _ => rfl)
  intro t ht
  -- The cross product has zero projection along the rotation axis.
  have hb := hbody t ht
  rw [← add_eq_zero_iff_eq_neg, add_right_comm, A.momentum] at hb
  have hproj := congrArg (fun v => e ⬝ᵥ v) hb
  simp only [dotProduct_add, map_smul, LinearMap.smul_apply, dotProduct_smul, dot_self_cross,
    mul_zero, add_zero, dotProduct_zero, mulVec_smul, smul_eq_mul] at hproj
  rw [zero_sub, ← add_eq_zero_iff_eq_neg, mul_comm]
  exact hproj

end ArrayData
end PhyslibExt.Physics
