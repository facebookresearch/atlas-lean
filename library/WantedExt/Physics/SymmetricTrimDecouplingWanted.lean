/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Mechanics.FlightPlant
public import Mathlib.Analysis.Calculus.FDeriv.Prod

open scoped Matrix
open Manifold

namespace WantedExt.Physics

/-- Reflection fixes the first `k` coordinates and negates the remaining coordinates. -/
public def flightSplitReflection {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else -1) *ᵥ x

/-- A symmetric trim of a rigid aircraft decouples its longitudinal and lateral-directional
linearized dynamics. The state order is `(u, w, q, θ, v, p, r, φ)` and the control order is
`(elevator, throttle, aileron, rudder)`, in body axes with `x` forward, `y` right and `z` down.
Force components are `(X, Y, Z)`; moment components are `(L, M, N)`, so reflection acts on
moments and angular velocity as axial vectors.

The body-fixed mass functional is reflection-invariant. On an open, reflection-invariant domain the
force and moment maps are differentiable and transform respectively as `(X,-Y,Z)` and `(-L,M,-N)`.
Mass and gravitational acceleration are positive, inertia about the centre of mass is positive
definite, and `cos θ ≠ 0` throughout the domain. At each domain point `hbody` supplies a motion of
the same body whose orientation and centre-of-mass coordinates are twice continuously differentiable
at time zero. There it satisfies the six-degree-of-freedom body equations with the specified body
velocity, angular velocity and body-frame gravity; the derivatives of the two velocities agree with
the corresponding components of `f`. The attitude components obey the roll/pitch kinematics in
`hattitude`. The trim lies in the domain, `v = p = r = φ = 0`, aileron and rudder are zero, `f = 0`,
and `f` is differentiable there.

The state Jacobian `A` and input Jacobian `B` have zero cross-subsystem blocks, and the first
force and moment derivatives have the same split. The inertia tensor has zero `xy` and `yz`
entries; its `xz` entry is unrestricted and enters only the roll/yaw block. These are first-order
claims and impose no independence on higher-order terms.

Source: D. A. Caughey, *Dynamical Equations for Flight Vehicles*, Cornell MAE 5070, Chapter 4,
§§4.1–4.3, equations (4.25)–(4.28) and (4.31)–(4.32), for the symmetry-plane inertia identities and
the longitudinal/lateral small-perturbation equations in stability axes. The notes do not state the
abstract field-realisation theorem. <https://courses.cit.cornell.edu/mae5070/DynamicEquations.pdf>

Source: J. How, *16.61 Aerospace Dynamics*, MIT OpenCourseWare (2003), Lecture AC-3, slides AC 3–2
and AC 3–3, for the lateral state, input matrices and modes, not a proof of the full reflection
theorem. <https://ocw.mit.edu/courses/16-61-aerospace-dynamics-spring-2003/1f0a14b69fb824f3892ddb008b037b80_lecture18.pdf> -/
public theorem_wanted symmetricTrim_decoupling
    (R : RigidBody 3) (hm : 0 < R.mass)
    (hI : (R.inertiaTensorAbout R.centerOfMass).PosDef)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b)
    (U : Set ((Fin 8 → ℝ) × (Fin 4 → ℝ))) (hU : IsOpen U)
    (hreflect : ∀ z ∈ U, (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) ∈ U)
    (hchart : ∀ z ∈ U, Real.cos (z.1 3) ≠ 0)
    (F T : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 3 → ℝ)
    (hF : DifferentiableOn ℝ F U) (hT : DifferentiableOn ℝ T U)
    (hforce : ∀ z ∈ U,
      F (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) =
        ![(F z) 0, -(F z) 1, (F z) 2])
    (hmoment : ∀ z ∈ U,
      T (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) =
        ![-(T z) 0, (T z) 1, -(T z) 2])
    (g : ℝ) (hg : 0 < g)
    (f : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 8 → ℝ)
    (hbody : ∀ z ∈ U, ∃ N : RigidBodyMotion 3,
      N.toRigidBody = R ∧
      (∀ i j, ContDiffAt ℝ 2 (fun t => (N.orientation t).1 i j) (0 : Time)) ∧
      (∀ j, ContDiffAt ℝ 2 (fun t => N.comTrajectory t j) (0 : Time)) ∧
      Mechanics.FlightPlant.bodyVelocity N 0 = ![z.1 0, z.1 4, z.1 1] ∧
      N.bodyAngularVelocity 0 = ![z.1 5, z.1 2, z.1 6] ∧
      Units.EngineeringFrames.inertialToBodyVec (N.orientation 0) ![0, 0, g] =
        ![-g * Real.sin (z.1 3),
          g * Real.sin (z.1 7) * Real.cos (z.1 3),
          g * Real.cos (z.1 7) * Real.cos (z.1 3)] ∧
      HasDerivAt (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩)
        ![(f z) 0, (f z) 4, (f z) 1] 0 ∧
      HasDerivAt (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) ![(f z) 5, (f z) 2, (f z) 6] 0 ∧
      Mechanics.FlightPlant.SixDofBodyEquations N ![0, 0, g] (F z) (T z) 0)
    (hattitude : ∀ z ∈ U,
      (f z) 3 = z.1 2 * Real.cos (z.1 7) - z.1 6 * Real.sin (z.1 7) ∧
      (f z) 7 = z.1 5 +
        (z.1 2 * Real.sin (z.1 7) + z.1 6 * Real.cos (z.1 7)) * Real.tan (z.1 3))
    (x₀ : Fin 8 → ℝ) (c₀ : Fin 4 → ℝ) (hvalid : (x₀, c₀) ∈ U)
    (hstate : ∀ i : Fin 8, 4 ≤ i.val → x₀ i = 0)
    (hcontrol : ∀ j : Fin 4, 2 ≤ j.val → c₀ j = 0)
    (htrim : f (x₀, c₀) = 0) (hf : DifferentiableAt ℝ f (x₀, c₀)) :
    let A : Matrix (Fin 8) (Fin 8) ℝ :=
      fun i j => (fderiv ℝ f (x₀, c₀) (Pi.single j 1, 0)) i
    let B : Matrix (Fin 8) (Fin 4) ℝ :=
      fun i j => (fderiv ℝ f (x₀, c₀) (0, Pi.single j 1)) i
    let I := R.inertiaTensorAbout R.centerOfMass
    (∀ i j : Fin 8, ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4)) → A i j = 0) ∧
    (∀ (i : Fin 8) (j : Fin 4),
      ((i.val < 4 ∧ 2 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 2)) → B i j = 0) ∧
    (∀ (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ),
      (∀ i : Fin 8, i.val < 4 → dx i = 0) →
      (∀ j : Fin 4, j.val < 2 → dc j = 0) →
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 0 = 0 ∧
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 2 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 1 = 0) ∧
    (∀ (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ),
      (∀ i : Fin 8, 4 ≤ i.val → dx i = 0) →
      (∀ j : Fin 4, 2 ≤ j.val → dc j = 0) →
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 1 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 0 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 2 = 0) ∧
    I 0 1 = 0 ∧ I 1 2 = 0 ∧
    I = !![I 0 0, 0, I 0 2; 0, I 1 1, 0; I 0 2, 0, I 2 2]

end WantedExt.Physics
