/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.VorticityEquation
import Mathlib.Analysis.Convex.Contractible

/-!
# Vorticity equation checks

The Euclidean curl of the rigid rotation `y ↦ (-y₁, y₀, 0)` is `(0, 0, 2)`, and it agrees with
Physlib's curl. A uniform stream solves Euler's equations with zero pressure and body force; the
source-form theorem then gives it a harmonic potential. The general theorem also accepts the
density `0`, where the pressure drops out (here a nonconstant one), and a negative density.
-/

public section

open Set WantedExt.Physics FluidDynamics.Vorticity

namespace PhyslibExtTest.FluidDynamics.VorticityEquation

/-- The rigid rotation about the third axis, as a continuous linear map. -/
private noncomputable def rotation : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).smulRight (EuclideanSpace.single 1 (1 : ℝ)) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).smulRight (EuclideanSpace.single 0 (1 : ℝ))

private lemma rotation_apply (y : EuclideanSpace ℝ (Fin 3)) :
    rotation y = WithLp.toLp 2 ![-y 1, y 0, 0] := by
  ext i
  fin_cases i <;> simp [rotation]

-- The rigid rotation `y ↦ (-y₁, y₀, 0)` has vorticity `(0, 0, 2)` at every point.
example (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl (fun y => WithLp.toLp 2 ![-y 1, y 0, 0]) x = WithLp.toLp 2 ![0, 0, 2] := by
  have h : (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2 ![-y 1, y 0, 0]) = rotation :=
    funext fun y => (rotation_apply y).symm
  rw [h]
  ext i
  fin_cases i <;>
    simp [euclideanCurl, ContinuousLinearMap.fderiv, rotation_apply, one_add_one_eq_two]

-- Physlib's curl of the rigid rotation agrees with the Euclidean curl.
example (x : Space) :
    Space.curl (rotation ∘ Space.basis.repr) x = euclideanCurl rotation (Space.basis.repr x) :=
  curl_comp_basis_repr rotation rotation.differentiableAt

private lemma isSimplyConnected_univ :
    IsSimplyConnected (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
  have := convex_univ.contractibleSpace (univ_nonempty (α := EuclideanSpace ℝ (Fin 3)))
  inferInstanceAs (SimplyConnectedSpace (univ : Set (EuclideanSpace ℝ (Fin 3))))

-- A uniform stream `v = c` with zero pressure and body force is irrotational, so the source form
-- gives it a harmonic potential whose gradient is `c`.
example (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ 2 Φ univ ∧
      ∀ x ∈ univ, c = gradient Φ x ∧ Laplacian.laplacian Φ x = 0 :=
  (vorticity_equation univ univ isOpen_univ isOpen_univ 1 one_pos (fun _ _ => c) (fun _ _ => 0)
    (fun _ _ => 0) contDiffOn_const contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [divergence])).2
    (fun _ _ _ _ => by simp [euclideanCurl]; rfl) isSimplyConnected_univ 0 (mem_univ 0)

-- For `ρ = 0`, Lean reads `ρ⁻¹` as `0`, so the pressure drops out of Euler's equation: a uniform
-- stream with the nonconstant pressure `p (x, t) = x₀` satisfies the hypotheses of the general
-- theorem, which then gives its vorticity equation.
example (c : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fderiv ℝ (fun _ => euclideanCurl (fun _ : EuclideanSpace ℝ (Fin 3) => c) x) t 1 +
        fderiv ℝ (fun y => euclideanCurl (fun _ : EuclideanSpace ℝ (Fin 3) => c) y) x c =
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) => c) x
        (euclideanCurl (fun _ : EuclideanSpace ℝ (Fin 3) => c) x) :=
  ((vorticity_equation_general univ univ isOpen_univ isOpen_univ 0 (fun _ _ => c)
    (fun x _ => x 0) (fun _ _ => 0) contDiffOn_const
    (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)) :)).contDiffOn
    contDiffOn_const (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [divergence])).1 x
    (mem_univ x) t (mem_univ t)).2.1

-- The general theorem holds for every real density, here `ρ = -1`.
example (c : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    divergence ℝ (fun y => euclideanCurl (fun _ : EuclideanSpace ℝ (Fin 3) => c) y) x = 0 :=
  ((vorticity_equation_general univ univ isOpen_univ isOpen_univ (-1) (fun _ _ => c)
    (fun _ _ => 0) (fun _ _ => 0) contDiffOn_const contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [divergence])).1 x (mem_univ x) t
    (mem_univ t)).2.2

end PhyslibExtTest.FluidDynamics.VorticityEquation
