/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.ClassicalMechanics.RigidBody.KineticEnergy
public import PhyslibExt.Units.EngineeringFrames
import Mathlib.Algebra.Order.Star.Real


/-!
# Spatial inertia and rigid-body kinetic energy

Positive mass and positive-definite inertia give a symmetric positive-definite spatial inertia.

## i. Overview

The spatial inertia's angular-first momentum and quadratic energy agree with the rotational and
translational forms. For differentiable orientation and centre-of-mass trajectory with the body
frame centered at the centre of mass, the energy equals the existing rigid-body kinetic energy. The
proof derives strict positivity for both cases of a nonzero twist, computes the angular-first
momentum and energy, and changes the translational velocity to body coordinates without changing
its norm.

## ii. Key results

- `Domains.Physics.spatialInertia_kineticEnergy`: symmetry, positive definiteness, momentum,
  quadratic energy, and the kinetic energy of a differentiable rigid-body motion.

## iii. Table of contents

- A. Spatial inertia and kinetic energy

## iv. References

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
  University Press, 2017, Section 8.2.2, Eqs. (8.32)–(8.34),
  <https://doi.org/10.1017/9781316661239>.
- R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC
  Press, 1994, Chapter 4, Section 4.2.2, pp. 160–164, <https://doi.org/10.1201/9781315136370>.
-/

public section

namespace WantedExt.Physics

open scoped Matrix
open Units.EngineeringFrames

/-! ## A. Spatial inertia and kinetic energy -/

/-- **Spatial inertia and rigid-body kinetic energy.** A rigid body of positive mass with symmetric
positive-definite inertia in a body frame centered at its center of mass has symmetric
positive-definite spatial inertia `G = blkdiag(I, m I₃)`. For every angular-first twist
`V = (ω, v)`, its spatial momentum is `P = G V = (I ω, m v)`, and the translational-plus-rotational
kinetic-energy form is `½ ωᵀ I ω + ½ m ‖v‖₂² = ½ Vᵀ G V`.

At any time when the orientation and the centre-of-mass trajectory are differentiable, take the
body's angular velocity and centre-of-mass velocity in body coordinates; for this twist the common
value is the body's total kinetic energy. For the body's motion this is the existing total kinetic
energy `M.kineticEnergy t`, with `ω = M.bodyAngularVelocity t` and the center-of-mass velocity
converted to body components. Differentiability of the orientation and center-of-mass trajectory at
the evaluation time expresses the source's differentiable rigid motion. The squared Euclidean speed
is `v ⬝ᵥ v`. The six coordinates are indexed by `Fin 3 ⊕ Fin 3`, with angular coordinates first.

Sources: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press, 2017, Section 8.2.2, Eqs. (8.32)–(8.34), <https://doi.org/10.1017/9781316661239>;
R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC
Press, 1994, Chapter 4, Section 4.2.2, pp. 160–164, <https://doi.org/10.1201/9781315136370>. -/
public theorem spatialInertia_kineticEnergy (M : RigidBodyMotion 3)
    (hm : 0 < M.mass) (hc : M.centerOfMass = 0)
    (hI : (M.inertiaTensorAbout M.centerOfMass).PosDef) :
    let m := M.mass
    let I := M.inertiaTensorAbout M.centerOfMass
    let G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
      Matrix.fromBlocks I 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    Gᵀ = G ∧ G.PosDef ∧
    (∀ ω v : Fin 3 → ℝ,
      let V : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ω v
      let P := G *ᵥ V
      P = Sum.elim (I *ᵥ ω) (m • v) ∧
        1 / 2 * (ω ⬝ᵥ (I *ᵥ ω)) + 1 / 2 * m * (v ⬝ᵥ v) =
          1 / 2 * (V ⬝ᵥ (G *ᵥ V))) ∧
    (∀ t : Time,
      DifferentiableAt ℝ (fun s => (M.orientation s).1) t →
      DifferentiableAt ℝ M.comTrajectory t →
      let ω := M.bodyAngularVelocity t
      let v := inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ)
      let V : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ω v
      let K := M.kineticEnergy t
      K = 1 / 2 * (ω ⬝ᵥ (I *ᵥ ω)) + 1 / 2 * m * (v ⬝ᵥ v) ∧
        K = 1 / 2 * (V ⬝ᵥ (G *ᵥ V)))
    := by
  let I := M.inertiaTensorAbout M.centerOfMass
  let G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks I 0 0 (M.mass • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have hD : (M.mass • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hm
  have hIt : Iᵀ = I := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hI.isHermitian
  have hGt : Gᵀ = G := by
    simp only [G, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.transpose_one, hIt]
  have hmul (ω v : Fin 3 → ℝ) :
      G *ᵥ Sum.elim ω v = Sum.elim (I *ᵥ ω) (M.mass • v) := by
    simp [G, Matrix.fromBlocks_mulVec, Function.comp_def, Matrix.smul_mulVec]
  have hquad (ω v : Fin 3 → ℝ) :
      Sum.elim ω v ⬝ᵥ (G *ᵥ Sum.elim ω v) =
        ω ⬝ᵥ (I *ᵥ ω) + M.mass * (v ⬝ᵥ v) := by
    rw [hmul, sumElim_dotProduct_sumElim, dotProduct_smul]
    rfl
  have hG : G.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hGt
    · intro x hx
      simp only [star_trivial]
      have hsplit := Sum.elim_comp_inl_inr x
      have hq := hquad (x ∘ Sum.inl) (x ∘ Sum.inr)
      rw [hsplit] at hq
      rw [hq]
      by_cases ha : x ∘ Sum.inl = 0
      · have hb : x ∘ Sum.inr ≠ 0 := by
          intro hb
          apply hx
          rw [← hsplit, ha, hb]
          ext i
          cases i <;> rfl
        have hp := hD.dotProduct_mulVec_pos hb
        simpa [ha, Matrix.smul_mulVec, dotProduct_smul] using hp
      · have hp := hI.dotProduct_mulVec_pos ha
        have hn := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
        exact add_pos_of_pos_of_nonneg (by simpa using hp)
          (by simpa [Matrix.smul_mulVec, dotProduct_smul] using hn)
  have henergy (ω v : Fin 3 → ℝ) :
      1 / 2 * (ω ⬝ᵥ (I *ᵥ ω)) + 1 / 2 * M.mass * (v ⬝ᵥ v) =
        1 / 2 * (Sum.elim ω v ⬝ᵥ (G *ᵥ Sum.elim ω v)) := by
    rw [hquad]
    ring
  refine ⟨hGt, hG, fun ω v => ⟨hmul ω v, henergy ω v⟩, ?_⟩
  intro t hR _hcom
  have hv := bodyToInertialVec_dotProduct (M.orientation t)
    (inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ))
    (inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ))
  rw [bodyToInertialVec_inertialToBodyVec] at hv
  have hK : M.kineticEnergy t =
      1 / 2 * (M.bodyAngularVelocity t ⬝ᵥ (I *ᵥ M.bodyAngularVelocity t)) +
        1 / 2 * M.mass *
          (inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ) ⬝ᵥ
            inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ)) := by
    rw [M.kineticEnergy_eq_translational_add_bodyAngularVelocity t (ne_of_gt hm) hR hc,
      RigidBody.rotationalKineticEnergy]
    simp only [I, hc, RigidBody.inertiaTensorAbout_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← hv]
    ring
  exact ⟨hK, hK.trans (henergy _ _)⟩

end WantedExt.Physics

public alias Domains.Physics.spatialInertia_kineticEnergy :=
  WantedExt.Physics.spatialInertia_kineticEnergy
