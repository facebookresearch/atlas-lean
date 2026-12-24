/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.FlightPlant
public import Mathlib.Analysis.Calculus.FDeriv.Prod


/-!
# Symmetric trim decoupling

## i. Overview

`WantedExt.Physics.flightSplitReflection` fixes the longitudinal coordinates and reverses the
lateral-directional coordinates. `WantedExt.Physics.symmetricTrim_decoupling` proves the
Jacobian split, the force and moment derivative identities, and the symmetry-plane inertia form
under the mass symmetry, field realisation, domain, differentiability, kinematics and trim
hypotheses in its statement.

## ii. Key results

- `WantedExt.Physics.flightSplitReflection`
- `WantedExt.Physics.symmetricTrim_decoupling`

## iii. References

Source: D. A. Caughey, *Dynamical Equations for Flight Vehicles*, Cornell MAE 5070, Chapter 4,
§§4.1–4.3, equations (4.25)–(4.28) and (4.31)–(4.32), for the symmetry-plane inertia identities and
the longitudinal/lateral small-perturbation equations in stability axes. The notes do not state the
abstract field-realisation theorem. <https://courses.cit.cornell.edu/mae5070/DynamicEquations.pdf>

Source: J. How, *16.61 Aerospace Dynamics*, MIT OpenCourseWare (2003), Lecture AC-3, slides AC 3–2
and AC 3–3, for the lateral state, input matrices and modes, not a proof of the full reflection
theorem. <https://ocw.mit.edu/courses/16-61-aerospace-dynamics-spring-2003/1f0a14b69fb824f3892ddb008b037b80_lecture18.pdf>

## iv. Table of contents

- Reflection and derivative helpers
- Mass symmetry and realised rigid-body equations
- Symmetric trim decoupling
-/

public section

open scoped Matrix
open Manifold

namespace WantedExt.Physics

/-- Reflection fixes the first `k` coordinates and negates the remaining coordinates. -/
public def flightSplitReflection {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else -1) *ᵥ x

private noncomputable def signMap {n : ℕ} (s : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin (Matrix.diagonal s)).toContinuousLinearMap

private lemma signMap_apply {n : ℕ} (s : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    signMap s x i = s i * x i := by
  simp [signMap, Matrix.mulVec_diagonal]

private lemma reflection_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    flightSplitReflection k x i = (if i.val < k then 1 else -1) * x i := by
  exact Matrix.mulVec_diagonal _ x i

private noncomputable def splitMap {n : ℕ} (k : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  signMap (fun i => if i.val < k then 1 else -1)

private lemma splitMap_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    splitMap k x = flightSplitReflection k x := rfl

private noncomputable def stateControlMap :
    ((Fin 8 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 8 → ℝ) × (Fin 4 → ℝ)) :=
  (splitMap 4).prodMap (splitMap 2)

private lemma derivative_equivariance
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : E →L[ℝ] E) (P : G →L[ℝ] G) (f : E → G) (x : E)
    (hx : S x = x) (hf : DifferentiableAt ℝ f x)
    (heq : (fun z => f (S z)) =ᶠ[nhds x] (fun z => P (f z))) (v : E) :
    fderiv ℝ f x (S v) = P (fderiv ℝ f x v) := by
  have hfS : HasFDerivAt f (fderiv ℝ f x) (S x) := hx.symm ▸ hf.hasFDerivAt
  have hleft := hfS.comp x S.hasFDerivAt
  have hright := P.hasFDerivAt.comp x hf.hasFDerivAt
  have h := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  exact congrArg (fun L : E →L[ℝ] G => L v) h

private lemma mass_odd (R : RigidBody 3)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b)
    (a : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯)
    (ha : ∀ y : Space 3, a (⟨![y 0, -y 1, y 2]⟩ : Space 3) = -a y) :
    R.ρ a = 0 := by
  have h := hmass a (-a) (fun y => by simp [ha y])
  rw [map_neg] at h
  linarith

private lemma inertia_reflection (R : RigidBody 3)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b) :
    let I := R.inertiaTensorAbout R.centerOfMass
    I 0 1 = 0 ∧ I 1 2 = 0 ∧
      I = !![I 0 0, 0, I 0 2; 0, I 1 1, 0; I 0 2, 0, I 2 2] := by
  have hcoord := mass_odd R hmass (Space.cmap (fun y : Space 3 => y 1) (by fun_prop))
    (fun y => by simp [Space.cmap_apply])
  have hc : R.centerOfMass 1 = 0 := by
    change (1 / R.mass) • R.ρ (Space.cmap (fun y : Space 3 => y 1) (by fun_prop)) = 0
    rw [hcoord, smul_zero]
  have h01 : R.inertiaTensorAbout R.centerOfMass 0 1 = 0 := by
    rw [RigidBody.inertiaTensorAbout_apply]
    apply mass_odd R hmass
    intro y
    simp [Space.cmap_apply, hc]
  have h12 : R.inertiaTensorAbout R.centerOfMass 1 2 = 0 := by
    rw [RigidBody.inertiaTensorAbout_apply]
    apply mass_odd R hmass
    intro y
    simp [Space.cmap_apply, hc]
  refine ⟨h01, h12, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h12, R.inertiaTensorAbout_symmetric R.centerOfMass 1 0,
      R.inertiaTensorAbout_symmetric R.centerOfMass 2 0,
      R.inertiaTensorAbout_symmetric R.centerOfMass 2 1]

private lemma realised_equations (R : RigidBody 3) (N : RigidBodyMotion 3)
    (hN : N.toRigidBody = R) (x a : Fin 8 → ℝ) (FB MB : Fin 3 → ℝ) (g : ℝ)
    (hV : Mechanics.FlightPlant.bodyVelocity N 0 = ![x 0, x 4, x 1])
    (hW : N.bodyAngularVelocity 0 = ![x 5, x 2, x 6])
    (hG : Units.EngineeringFrames.inertialToBodyVec (N.orientation 0) ![0, 0, g] =
      ![-g * Real.sin (x 3), g * Real.sin (x 7) * Real.cos (x 3),
        g * Real.cos (x 7) * Real.cos (x 3)])
    (hDV : HasDerivAt (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩)
      ![a 0, a 4, a 1] 0)
    (hDW : HasDerivAt (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) ![a 5, a 2, a 6] 0)
    (hEq : Mechanics.FlightPlant.SixDofBodyEquations N ![0, 0, g] FB MB 0) :
    ![a 0, a 4, a 1] = R.mass⁻¹ • FB +
      ![-g * Real.sin (x 3), g * Real.sin (x 7) * Real.cos (x 3),
        g * Real.cos (x 7) * Real.cos (x 3)] - ![x 5, x 2, x 6] ⨯₃ ![x 0, x 4, x 1] ∧
    R.inertiaTensorAbout R.centerOfMass *ᵥ ![a 5, a 2, a 6] +
      ![x 5, x 2, x 6] ⨯₃ (R.inertiaTensorAbout R.centerOfMass *ᵥ ![x 5, x 2, x 6]) = MB := by
  have hDV' : Time.deriv (Mechanics.FlightPlant.bodyVelocity N) 0 = ![a 0, a 4, a 1] :=
    Time.deriv_comp_toRealCLE_of_hasDerivAt
      (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩) 0 _
      (by simpa [Time.toRealCLE] using hDV)
  have hDW' : Time.deriv N.bodyAngularVelocity 0 = ![a 5, a 2, a 6] :=
    Time.deriv_comp_toRealCLE_of_hasDerivAt (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) 0 _
      (by simpa [Time.toRealCLE] using hDW)
  rcases hEq with ⟨ht, hr⟩
  rw [hDV', hV, hW, hG] at ht
  rw [hDW', hW] at hr
  change ![a 0, a 4, a 1] = N.toRigidBody.mass⁻¹ • FB + _ - _ at ht
  change N.toRigidBody.inertiaTensorAbout N.toRigidBody.centerOfMass *ᵥ _ +
    _ ⨯₃ (N.toRigidBody.inertiaTensorAbout N.toRigidBody.centerOfMass *ᵥ _) = MB at hr
  rw [hN] at ht hr
  exact ⟨ht, hr⟩

private lemma derivative_zero_of_sign
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (D : E →L[ℝ] (Fin n → ℝ)) (S : E →L[ℝ] E) (s : Fin n → ℝ)
    (hcomm : ∀ v, D (S v) = signMap s (D v))
    (v : E) (i : Fin n) (e : ℝ) (hv : S v = e • v)
    (hi : s i = -e) (he : e ≠ 0) : D v i = 0 := by
  have h := congrFun (hcomm v) i
  rw [hv, map_smul, signMap_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul, hi] at h
  have hzero : e * D v i = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left he

private lemma reflection_of_support {n : ℕ} (k : ℕ) (v : Fin n → ℝ)
    (h : ∀ i : Fin n, i.val < k → v i = 0) : flightSplitReflection k v = -v := by
  ext i
  by_cases hi : i.val < k <;> simp [reflection_apply, hi, h]

private lemma reflection_of_support' {n : ℕ} (k : ℕ) (v : Fin n → ℝ)
    (h : ∀ i : Fin n, k ≤ i.val → v i = 0) : flightSplitReflection k v = v := by
  ext i
  by_cases hi : i.val < k
  · simp [reflection_apply, hi]
  · simp [reflection_apply, hi, h i (Nat.le_of_not_gt hi)]

private lemma stateControlMap_apply (z : (Fin 8 → ℝ) × (Fin 4 → ℝ)) :
    stateControlMap z = (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) := rfl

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
public theorem symmetricTrim_decoupling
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
    := by
  have _hm := hm
  have _hchart := hchart
  have _hg := hg
  have _htrim := htrim
  rcases inertia_reflection R hmass with ⟨h01, h12, hshape⟩
  have hmul (v : Fin 3 → ℝ) : R.inertiaTensorAbout R.centerOfMass *ᵥ v =
      ![R.inertiaTensorAbout R.centerOfMass 0 0 * v 0 +
          R.inertiaTensorAbout R.centerOfMass 0 2 * v 2,
        R.inertiaTensorAbout R.centerOfMass 1 1 * v 1,
        R.inertiaTensorAbout R.centerOfMass 0 2 * v 0 +
          R.inertiaTensorAbout R.centerOfMass 2 2 * v 2] := by
    conv_lhs => rw [hshape]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hfield : ∀ z ∈ U,
      ![(f z) 0, (f z) 4, (f z) 1] = R.mass⁻¹ • F z +
        ![-g * Real.sin (z.1 3), g * Real.sin (z.1 7) * Real.cos (z.1 3),
          g * Real.cos (z.1 7) * Real.cos (z.1 3)] -
          ![z.1 5, z.1 2, z.1 6] ⨯₃ ![z.1 0, z.1 4, z.1 1] ∧
      R.inertiaTensorAbout R.centerOfMass *ᵥ ![(f z) 5, (f z) 2, (f z) 6] +
        ![z.1 5, z.1 2, z.1 6] ⨯₃
          (R.inertiaTensorAbout R.centerOfMass *ᵥ ![z.1 5, z.1 2, z.1 6]) = T z := by
    intro z hz
    rcases hbody z hz with ⟨N, hN, _, _, hV, hW, hG, hDV, hDW, hEq⟩
    exact realised_equations R N hN z.1 (f z) (F z) (T z) g hV hW hG hDV hDW hEq
  have hequiv : ∀ z ∈ U,
      f (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) =
        flightSplitReflection 4 (f z) := by
    intro z hz
    let z' := (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2)
    have hz' : z' ∈ U := hreflect z hz
    rcases hfield z hz with ⟨ht, hr⟩
    rcases hfield z' hz' with ⟨ht', hr'⟩
    have hf' : F z' = ![(F z) 0, -(F z) 1, (F z) 2] := hforce z hz
    have hm' : T z' = ![-(T z) 0, (T z) 1, -(T z) 2] := hmoment z hz
    rw [hf'] at ht'
    rw [hm'] at hr'
    have hv : ![(f z') 0, (f z') 4, (f z') 1] = ![(f z) 0, -(f z) 4, (f z) 1] := by
      ext i
      have ht₁ := congrFun ht i
      have ht₂ := congrFun ht' i
      fin_cases i <;>
        simp [z', reflection_apply, cross_apply, Matrix.vecHead, Matrix.vecTail,
          Pi.smul_apply, smul_eq_mul] at ht₁ ht₂ ⊢ <;> linarith
    have hw : ![(f z') 5, (f z') 2, (f z') 6] = ![-(f z) 5, (f z) 2, -(f z) 6] := by
      apply hI.mulVec_injective
      rw [hmul, hmul]
      ext i
      have hr₁ := congrFun hr i
      have hr₂ := congrFun hr' i
      fin_cases i
      · change R.inertiaTensorAbout R.centerOfMass 0 0 * (f z') 5 +
          R.inertiaTensorAbout R.centerOfMass 0 2 * (f z') 6 =
          R.inertiaTensorAbout R.centerOfMass 0 0 * (-(f z) 5) +
            R.inertiaTensorAbout R.centerOfMass 0 2 * (-(f z) 6)
        simp [z', reflection_apply, hmul, cross_apply] at hr₁ hr₂
        linear_combination hr₂ + hr₁
      · change R.inertiaTensorAbout R.centerOfMass 1 1 * (f z') 2 =
          R.inertiaTensorAbout R.centerOfMass 1 1 * (f z) 2
        simp [z', reflection_apply, hmul, cross_apply] at hr₁ hr₂
        linear_combination hr₂ - hr₁
      · change R.inertiaTensorAbout R.centerOfMass 0 2 * (f z') 5 +
          R.inertiaTensorAbout R.centerOfMass 2 2 * (f z') 6 =
          R.inertiaTensorAbout R.centerOfMass 0 2 * (-(f z) 5) +
            R.inertiaTensorAbout R.centerOfMass 2 2 * (-(f z) 6)
        simp [z', reflection_apply, hmul, cross_apply] at hr₁ hr₂
        linear_combination hr₂ + hr₁
    have ha := hattitude z hz
    have ha' := hattitude z' hz'
    simp [z', reflection_apply] at ha'
    ext i
    fin_cases i <;> simp only [reflection_apply] <;> norm_num
    · simpa using congrFun hv 0
    · simpa using congrFun hv 2
    · simpa using congrFun hw 1
    · linarith [ha.1, ha'.1]
    · simpa using congrFun hv 1
    · simpa using congrFun hw 0
    · simpa using congrFun hw 2
    · linear_combination ha'.2 + ha.2
  have hx : stateControlMap (x₀, c₀) = (x₀, c₀) := by
    rw [stateControlMap_apply, reflection_of_support' 4 x₀ hstate,
      reflection_of_support' 2 c₀ hcontrol]
  have hfc : ∀ v, fderiv ℝ f (x₀, c₀) (stateControlMap v) =
      signMap (fun i : Fin 8 => if i.val < 4 then 1 else -1) (fderiv ℝ f (x₀, c₀) v) := by
    intro v
    apply derivative_equivariance stateControlMap (splitMap 4) f (x₀, c₀) hx hf
    filter_upwards [hU.mem_nhds hvalid] with z hz
    simpa only [stateControlMap_apply, splitMap_apply] using hequiv z hz
  have hFc : ∀ v, fderiv ℝ F (x₀, c₀) (stateControlMap v) =
      signMap ![1, -1, 1] (fderiv ℝ F (x₀, c₀) v) := by
    intro v
    apply derivative_equivariance stateControlMap (signMap ![1, -1, 1]) F
      (x₀, c₀) hx ((hF _ hvalid).differentiableAt (hU.mem_nhds hvalid))
    filter_upwards [hU.mem_nhds hvalid] with z hz
    rw [stateControlMap_apply, hforce z hz]
    ext i
    fin_cases i <;> simp [signMap_apply]
  have hTc : ∀ v, fderiv ℝ T (x₀, c₀) (stateControlMap v) =
      signMap ![-1, 1, -1] (fderiv ℝ T (x₀, c₀) v) := by
    intro v
    apply derivative_equivariance stateControlMap (signMap ![-1, 1, -1]) T
      (x₀, c₀) hx ((hT _ hvalid).differentiableAt (hU.mem_nhds hvalid))
    filter_upwards [hU.mem_nhds hvalid] with z hz
    rw [stateControlMap_apply, hmoment z hz]
    ext i
    fin_cases i <;> simp [signMap_apply]
  have hsingle (j : Fin 8) : stateControlMap (Pi.single j 1, 0) =
      (if j.val < 4 then (1 : ℝ) else -1) • (Pi.single j 1, 0) := by
    rw [stateControlMap_apply]
    apply Prod.ext
    · ext k
      simp only [Prod.smul_fst, reflection_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk]
    · simp only [Prod.smul_snd, smul_zero]
      simp [flightSplitReflection]
  have hsingle' (j : Fin 4) : stateControlMap (0, Pi.single j 1) =
      (if j.val < 2 then (1 : ℝ) else -1) • (0, Pi.single j 1) := by
    rw [stateControlMap_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_zero]
      simp [flightSplitReflection]
    · ext k
      simp only [Prod.smul_snd, reflection_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk]
  have hneg (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ)
      (hdx : ∀ i : Fin 8, i.val < 4 → dx i = 0)
      (hdc : ∀ j : Fin 4, j.val < 2 → dc j = 0) :
      stateControlMap (dx, dc) = (-1 : ℝ) • (dx, dc) := by
    rw [stateControlMap_apply, reflection_of_support 4 dx hdx,
      reflection_of_support 2 dc hdc]
    simp
  have hpos (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ)
      (hdx : ∀ i : Fin 8, 4 ≤ i.val → dx i = 0)
      (hdc : ∀ j : Fin 4, 2 ≤ j.val → dc j = 0) :
      stateControlMap (dx, dc) = (1 : ℝ) • (dx, dc) := by
    rw [stateControlMap_apply, reflection_of_support' 4 dx hdx,
      reflection_of_support' 2 dc hdc]
    simp
  refine ⟨?_, ?_, ?_, ?_, h01, h12, hshape⟩
  · intro i j hij
    apply derivative_zero_of_sign (fderiv ℝ f (x₀, c₀)) stateControlMap
      (fun i : Fin 8 => if i.val < 4 then 1 else -1) hfc
      (Pi.single j 1, 0) i (if j.val < 4 then 1 else -1) (hsingle j)
    · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [ite_eq_left hi, ite_eq_right (Nat.not_lt.mpr hj), neg_neg]
      · simp only [ite_eq_right (Nat.not_lt.mpr hi), ite_eq_left hj]
    · split <;> norm_num
  · intro i j hij
    apply derivative_zero_of_sign (fderiv ℝ f (x₀, c₀)) stateControlMap
      (fun i : Fin 8 => if i.val < 4 then 1 else -1) hfc
      (0, Pi.single j 1) i (if j.val < 2 then 1 else -1) (hsingle' j)
    · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [ite_eq_left hi, ite_eq_right (Nat.not_lt.mpr hj), neg_neg]
      · simp only [ite_eq_right (Nat.not_lt.mpr hi), ite_eq_left hj]
    · split <;> norm_num
  · intro dx dc hdx hdc
    have hv := hneg dx dc hdx hdc
    refine ⟨?_, ?_, ?_⟩
    · exact derivative_zero_of_sign (fderiv ℝ F (x₀, c₀)) stateControlMap
        ![1, -1, 1] hFc (dx, dc) 0 (-1) hv (by norm_num) (by norm_num)
    · exact derivative_zero_of_sign (fderiv ℝ F (x₀, c₀)) stateControlMap
        ![1, -1, 1] hFc (dx, dc) 2 (-1) hv (by norm_num) (by norm_num)
    · exact derivative_zero_of_sign (fderiv ℝ T (x₀, c₀)) stateControlMap
        ![-1, 1, -1] hTc (dx, dc) 1 (-1) hv (by norm_num) (by norm_num)
  · intro dx dc hdx hdc
    have hv := hpos dx dc hdx hdc
    refine ⟨?_, ?_, ?_⟩
    · exact derivative_zero_of_sign (fderiv ℝ F (x₀, c₀)) stateControlMap
        ![1, -1, 1] hFc (dx, dc) 1 1 hv (by norm_num) (by norm_num)
    · exact derivative_zero_of_sign (fderiv ℝ T (x₀, c₀)) stateControlMap
        ![-1, 1, -1] hTc (dx, dc) 0 1 hv (by norm_num) (by norm_num)
    · exact derivative_zero_of_sign (fderiv ℝ T (x₀, c₀)) stateControlMap
        ![-1, 1, -1] hTc (dx, dc) 2 1 hv (by norm_num) (by norm_num)


end WantedExt.Physics
