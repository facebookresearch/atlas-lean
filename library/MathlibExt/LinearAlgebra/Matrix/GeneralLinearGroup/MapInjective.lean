/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-! # Detection of coefficient injectivity by finite general linear groups -/

@[expose] public section

namespace Matrix.GeneralLinearGroup

section Semiring

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Semiring S]

/-- An injective coefficient map is injective on invertible matrices at every finite rank. -/
theorem mapRingHom_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (mapRingHom (n := n) f) := by
  intro x y hxy
  apply Units.ext
  ext i j
  exact hf (congrArg (fun g : GL n S => g.val i j) hxy)

end Semiring

section RingSource

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Ring R] [Semiring S]

private theorem elementary_offDiag_entry (i j : n) (hij : i ≠ j) (a : R) :
    (elementary i j hij a).val i j = a := by
  simp only [coe_elementary, Matrix.add_apply, Matrix.one_apply_ne hij,
    Matrix.single_apply_same, zero_add]

/-- With distinct row and column indices, the action on finite GL detects injectivity of the
coefficient map: the native transvection stores the coefficient in that off-diagonal entry.
Only the source needs additive inverses to construct the transvections. -/
theorem mapRingHom_injective_iff_of_ne (f : R →+* S) {i j : n} (hij : i ≠ j) :
    Function.Injective (mapRingHom (n := n) f) ↔ Function.Injective f := by
  refine ⟨?_, mapRingHom_injective f⟩
  intro hGL a b hab
  have hImages : mapRingHom f (elementary i j hij a) =
      mapRingHom f (elementary i j hij b) := by
    apply Units.ext
    simp only [coe_mapRingHom, coe_elementary]
    change f.mapMatrix (1 + Matrix.single i j a) = f.mapMatrix (1 + Matrix.single i j b)
    have hSingle : f.mapMatrix (Matrix.single i j a) = f.mapMatrix (Matrix.single i j b) := by
      change (Matrix.single i j a).map f = (Matrix.single i j b).map f
      simp only [Matrix.map_single, hab]
    rw [map_add, map_add, hSingle]
  have hUnits := hGL hImages
  simpa only [elementary_offDiag_entry] using congrArg (fun g : GL n R => g.val i j) hUnits

end RingSource

end Matrix.GeneralLinearGroup
