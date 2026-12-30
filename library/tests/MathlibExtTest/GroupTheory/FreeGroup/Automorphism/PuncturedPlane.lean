/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.FreeGroup.Automorphism.PuncturedPlane

/-!
# Testing the commutator stabilizer

Construct both right transvections from their values on the free basis. Conjugation by the
commutator belongs to the group they generate, but conjugation by the first generator does not,
even though both preserve the conjugacy class of the commutator.
-/

open FreeGroup (of lift)
open scoped commutatorElement

namespace MathlibExtTest.GroupTheory.FreeGroup.Automorphism.PuncturedPlane

private abbrev F := FreeGroup (Fin 2)

private def shear (i : Fin 2) (x : F) : F →* F :=
  lift fun k => if k = i then of k * x else of k

private theorem shear_comp {i : Fin 2} {x y : F}
    (hxy : x * y = 1) (hy : shear i x y = y) :
    (shear i x).comp (shear i y) = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro k
  by_cases he : k = i
  · subst k
    rw [MonoidHom.comp_apply, show shear i y (of i) = of i * y by simp [shear],
      map_mul, hy, show shear i x (of i) = of i * x by simp [shear], mul_assoc, hxy]
    simp
  · simp [shear, he]

private def move (i j : Fin 2) (h : i ≠ j) : MulAut F :=
  MonoidHom.toMulEquiv (shear i (of j)) (shear i (of j)⁻¹)
    (shear_comp (inv_mul_cancel _) (by simp [shear, h.symm]))
    (shear_comp (mul_inv_cancel _) (by simp [shear, h.symm]))

example :
    let H := Subgroup.closure ({move 0 1 (by decide), move 1 0 (by decide)} : Set (MulAut F))
    MulAut.conj ⁅(of 0 : F), (of 1 : F)⁆ ∈ H ∧ MulAut.conj (of 0 : F) ∉ H := by
  intro H
  have he : MulAction.stabilizer (MulAut F) ⁅(of 0 : F), (of 1 : F)⁆ = H := by
    apply FreeGroup.stabilizer_commutator_eq_closure
    all_goals simp [move, MonoidHom.toMulEquiv, shear]
  rw [← he, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, MulAut.smul_def,
    MulAut.smul_def, MulAut.conj_apply, MulAut.conj_apply]
  exact ⟨mul_inv_cancel_right _ _, by decide⟩

end MathlibExtTest.GroupTheory.FreeGroup.Automorphism.PuncturedPlane
