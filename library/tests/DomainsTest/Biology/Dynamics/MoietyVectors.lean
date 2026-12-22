/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MoietyVectors

/-! # Tests for moiety vectors on classes of atom-transition components -/

namespace DomainsTest.Biology.MoietyVectors

open WantedExt.Biology.MoietyVectorsWanted
open scoped Quiver

-- Equal count vectors let us use a different component as the representative.
example {m n : ℕ} {Atom Element : Type*} [Fintype Atom]
    (N : AtomMappingNetwork m n Atom Element) (C D : Component N)
    (h : atomConservationVector N C = atomConservationVector N D) :
    (moietyVector N).1 (Quotient.mk (componentIsomorphism N) D) = atomConservationVector N C :=
  (moietyVector N).2 _ C (Quotient.sound h)

-- Both atoms are in the first metabolite. A directed transition joins false to true.
private def network : AtomMappingNetwork 2 1 Bool Unit where
  metabolite _ := 0
  element _ := ()
  substrate _ := {false}
  product _ := {true}
  atomMapping _ _ := ⟨true, rfl⟩
  preservesElement _ _ := rfl

local instance : Quiver Bool := atomTransitionNetwork network

private abbrev componentOf (a : Bool) : Component network :=
  Quiver.WeaklyConnectedComponent.mk a

private theorem sameComponent : componentOf false = componentOf true := by
  have edge : false ⟶ true := ⟨⟨0, rfl, rfl⟩⟩
  exact (Quiver.WeaklyConnectedComponent.eq false true).2 ⟨Quiver.Path.nil.cons (.inl edge)⟩

-- The component contains both atoms, not just the chosen vertex; the other entry is zero.
example (i : Fin 2) :
    (moietyVector network).1 (Quotient.mk _ (componentOf true)) i = if i = 0 then 2 else 0 := by
  classical
  rw [(moietyVector network).2 _ (componentOf true) rfl]
  change (Finset.univ.filter fun a : Bool =>
    componentOf a = componentOf true ∧ (0 : Fin 2) = i).card = _
  by_cases hi : i = 0
  · subst i
    simp [Finset.filter_insert, Finset.filter_singleton, sameComponent]
  · simp [hi, Ne.symm hi]

end DomainsTest.Biology.MoietyVectors
