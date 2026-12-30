/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.Presheaf.PowerStalk

/-!
# Powers of a germ

Check the scalar multiple of a pure square and a wedge with a repeated entry.
-/

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf PresheafOfModules PiTensorProduct

universe u

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (x : X)
  (U : Opens X) (h : x ∈ U) (a : M.obj (op U))

example (r : R.stalk x) :
    ∃ e : ↑(stalk (tensorPower 2 M).presheaf x) ≃ₗ[R.stalk x]
        TensorPower (R.stalk x) 2 ↑(stalk M.presheaf x),
      e (r • (tensorPower 2 M).germₛₗ x U h (tprod (R.obj (op U)) (fun _ : Fin 2 => a))) =
        r • tprod (R.stalk x) (fun _ : Fin 2 => M.germₛₗ x U h a) := by
  obtain ⟨e, he⟩ := M.exists_tensorStalkEquiv x 2
  exact ⟨e, (e.map_smul r _).trans (congrArg (r • ·) (he U h fun _ => a))⟩

example : (extPow 2 M).germₛₗ x U h
    (exteriorPower.ιMulti (R.obj (op U)) 2 (fun _ => a)) = 0 := by
  obtain ⟨e, he⟩ := M.exists_exteriorStalkEquiv x 2
  apply e.injective
  erw [he U h (fun _ => a), map_zero]
  exact (exteriorPower.ιMulti _ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
