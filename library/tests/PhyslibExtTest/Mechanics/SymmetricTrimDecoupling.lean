/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.SymmetricTrimDecoupling

/-!
# Symmetric trim tests

`PhyslibExtTest.Mechanics.SymmetricTrimDecoupling.linearized_subspaces` derives preservation of
the two perturbation subspaces and the inertia quadratic form.

## Main results

- `PhyslibExtTest.Mechanics.SymmetricTrimDecoupling.linearized_subspaces`
-/

public section

open scoped Matrix
open Manifold

namespace PhyslibExtTest.Mechanics.SymmetricTrimDecoupling

/-- The linearized response preserves both perturbation subspaces, with the corresponding
force and moment derivative identities and the roll/yaw inertia coupling. -/
public theorem linearized_subspaces
    (R : RigidBody 3) (hm : 0 < R.mass)
    (hI : (R.inertiaTensorAbout R.centerOfMass).PosDef)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b)
    (U : Set ((Fin 8 → ℝ) × (Fin 4 → ℝ))) (hU : IsOpen U)
    (hreflect : ∀ z ∈ U, (WantedExt.Physics.flightSplitReflection 4 z.1,
        WantedExt.Physics.flightSplitReflection 2 z.2) ∈ U)
    (hchart : ∀ z ∈ U, Real.cos (z.1 3) ≠ 0)
    (F T : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 3 → ℝ)
    (hF : DifferentiableOn ℝ F U) (hT : DifferentiableOn ℝ T U)
    (hforce : ∀ z ∈ U,
      F (WantedExt.Physics.flightSplitReflection 4 z.1,
        WantedExt.Physics.flightSplitReflection 2 z.2) =
        ![(F z) 0, -(F z) 1, (F z) 2])
    (hmoment : ∀ z ∈ U,
      T (WantedExt.Physics.flightSplitReflection 4 z.1,
        WantedExt.Physics.flightSplitReflection 2 z.2) =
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
    (∀ dx dc,
      (∀ i : Fin 8, i.val < 4 → dx i = 0) →
      (∀ j : Fin 4, j.val < 2 → dc j = 0) →
      (∀ i : Fin 8, i.val < 4 → (A *ᵥ dx + B *ᵥ dc) i = 0) ∧
        (fderiv ℝ F (x₀, c₀) (dx, dc)) 0 = 0 ∧
        (fderiv ℝ F (x₀, c₀) (dx, dc)) 2 = 0 ∧
        (fderiv ℝ T (x₀, c₀) (dx, dc)) 1 = 0) ∧
    (∀ dx dc,
      (∀ i : Fin 8, 4 ≤ i.val → dx i = 0) →
      (∀ j : Fin 4, 2 ≤ j.val → dc j = 0) →
      (∀ i : Fin 8, 4 ≤ i.val → (A *ᵥ dx + B *ᵥ dc) i = 0) ∧
        (fderiv ℝ F (x₀, c₀) (dx, dc)) 1 = 0 ∧
        (fderiv ℝ T (x₀, c₀) (dx, dc)) 0 = 0 ∧
        (fderiv ℝ T (x₀, c₀) (dx, dc)) 2 = 0) ∧
    (∀ p q r : ℝ,
      let I := R.inertiaTensorAbout R.centerOfMass
      ![p, q, r] ⬝ᵥ (I *ᵥ ![p, q, r]) =
        I 0 0 * p ^ 2 + 2 * I 0 2 * p * r + I 1 1 * q ^ 2 + I 2 2 * r ^ 2) := by
  rcases WantedExt.Physics.symmetricTrim_decoupling R hm hI hmass U hU hreflect hchart
    F T hF hT hforce hmoment g hg f hbody hattitude x₀ c₀ hvalid hstate hcontrol htrim hf with
    ⟨hA, hB, hLat, hLong, _, _, hshape⟩
  refine ⟨?_, ?_, ?_⟩
  · intro dx dc hdx hdc
    refine ⟨?_, hLat dx dc hdx hdc⟩
    intro i hi
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hx : ∑ j : Fin 8, (fderiv ℝ f (x₀, c₀) (Pi.single j 1, 0)) i * dx j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < 4
      · simp [hdx j hj]
      · simp [hA i j (Or.inl ⟨hi, Nat.le_of_not_gt hj⟩)]
    have hc : ∑ j : Fin 4, (fderiv ℝ f (x₀, c₀) (0, Pi.single j 1)) i * dc j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < 2
      · simp [hdc j hj]
      · simp [hB i j (Or.inl ⟨hi, Nat.le_of_not_gt hj⟩)]
    rw [hx, hc, add_zero]
  · intro dx dc hdx hdc
    refine ⟨?_, hLong dx dc hdx hdc⟩
    intro i hi
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hx : ∑ j : Fin 8, (fderiv ℝ f (x₀, c₀) (Pi.single j 1, 0)) i * dx j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < 4
      · simp [hA i j (Or.inr ⟨hi, hj⟩)]
      · simp [hdx j (Nat.le_of_not_gt hj)]
    have hc : ∑ j : Fin 4, (fderiv ℝ f (x₀, c₀) (0, Pi.single j 1)) i * dc j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < 2
      · simp [hB i j (Or.inr ⟨hi, hj⟩)]
      · simp [hdc j (Nat.le_of_not_gt hj)]
    rw [hx, hc, add_zero]
  · intro p q r
    dsimp only
    conv_lhs => rw [hshape]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

end PhyslibExtTest.Mechanics.SymmetricTrimDecoupling
