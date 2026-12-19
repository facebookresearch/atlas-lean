/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Groupoid.ConnectedSingleObj
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.GroupTheory.Perm.Basic

open CategoryTheory

namespace MathlibExtTest.CategoryTheory.Groupoid

private abbrev Perm := Equiv.Perm (Fin 3)
private abbrev star := SingleObj.star Perm
private abbrev source := SingleObj.star (End star)
private abbrev inclusion := SingleObj.functor (MonoidHom.id (End star))

-- The two distinct endomorphisms given by the identity and (0 1) remain distinct
-- after applying the functor. In particular (0 1) has an actual preimage.
example : inclusion.obj source = star := SingleObj.functor_obj _ _

example :
    @Equiv.toFun (Fin 3) (Fin 3)
      (inclusion.map (X := source) (Y := source) (End.of (Equiv.swap 0 1))) 0 = 1 := by
  rw [SingleObj.functor_map, MonoidHom.id_apply]
  exact Equiv.swap_apply_left 0 1

example : @Equiv.toFun (Fin 3) (Fin 3) (inclusion.map (𝟙 source)) 0 = 0 := by
  rfl

-- Composition order is observable here: first (0 1), then (1 2), sends 0 to 2.
example :
    @Equiv.toFun (Fin 3) (Fin 3) (inclusion.map
      (CategoryStruct.comp (X := source) (Y := source) (Z := source)
        (End.of (Equiv.swap 0 1)) (End.of (Equiv.swap 1 2)))) 0 = 2 := by
  rw [SingleObj.functor_map, MonoidHom.id_apply, SingleObj.comp_as_mul, End.mul_asHom,
    SingleObj.comp_as_mul]
  decide

private abbrev point (b : Bool) : Codiscrete Bool := ⟨b⟩

private noncomputable local instance : Groupoid (Codiscrete Bool) :=
  Groupoid.ofIsIso fun {_ _} f => by
    rw [Codiscrete.eq_iso_hom f]
    infer_instance

private local instance : Nonempty (Codiscrete Bool) := ⟨point false⟩

private local instance : IsConnected (Codiscrete Bool) :=
  zigzag_isConnected fun x y => Zigzag.of_hom (Codiscrete.iso x y).hom

-- The other object is not literally in the image of the inclusion, but is
-- isomorphic to its image object via the unique arrow from false to true.
example : Nonempty (((SingleObj.functor (MonoidHom.id (End (point false)))).obj
    (SingleObj.star (End (point false)))) ≅ point true) :=
  ⟨Codiscrete.iso (point false) (point true)⟩

example : point false ≠ point true := by
  intro h
  exact Bool.false_ne_true (congrArg Codiscrete.as h)

-- The empty case does not satisfy the connectedness convention.
example : ¬ IsConnected (Discrete PEmpty) := fun h => by
  obtain ⟨x⟩ := h.is_nonempty
  exact x.as.elim

-- A client extracts the equivalence for a choice of the other base object.
noncomputable example : SingleObj (End (point true)) ≌ Codiscrete Bool := by
  letI := MathlibExt.CategoryTheory.Groupoid.singleObj_end_functor_isEquivalence (point true)
  exact (SingleObj.functor (MonoidHom.id (End (point true)))).asEquivalence

end MathlibExtTest.CategoryTheory.Groupoid
