/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.SimpleFactor
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Pointwise stabilizers for the orbits of the alternating group on five letters
-/

open DistinguishingSet MulAction
open scoped Pointwise

example : ∃ x : Fin 5, fixingSubgroup (alternatingGroup (Fin 5))
    (orbit (alternatingGroup (Fin 5)) x) = ⊥ := by
  let G := alternatingGroup (Fin 5)
  have : IsSimpleGroup G := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨x, hx⟩ := exists_fixingSubgroup_le_ker (MonoidHom.id G)
    (commutator_alternatingGroup_eq_top (by simp))
    (fun g hg => Subtype.ext (Equiv.ext hg)) ⊤ (by simp)
    (orbit G (α := Fin 5)) (fun y => ⟨y, mem_orbit_self y⟩)
    (fun n y => smul_orbit n.val y)
  exact ⟨x, bot_unique hx⟩
