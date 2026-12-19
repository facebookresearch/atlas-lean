/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.LocalCoefficientSystem

/-!
# Tests for transport and the action on a fibre
-/

open CategoryTheory LocalCoefficientSystem

universe u v

variable {X : Type u} [TopologicalSpace X]

-- A path between any two points makes the fundamental groupoid a connected category.
example [PathConnectedSpace X] : IsConnected (FundamentalGroupoid X) := inferInstance

-- No connectedness hypothesis is needed to transport between the endpoints of a path.
example (L : LocalCoefficientSystem.{u, v} X) {x y : X}
    (p : Path.Homotopic.Quotient x y) :
    (L.transport p).hom ≫ (L.transport p.symm).hom = 𝟙 (L.obj ⟨x⟩) := by
  change L.map (X := ⟨x⟩) (Y := ⟨y⟩) p ≫ L.map (X := ⟨y⟩) (Y := ⟨x⟩) p.symm = _
  rw [← L.map_comp]
  exact (congrArg (fun f ↦ L.map f) (Groupoid.comp_inv p)).trans (L.map_id _)

-- Evaluation at the chosen basepoint, not at an unspecified equivalent object.
example [PathConnectedSpace X] (x : X) (L : LocalCoefficientSystem.{u, v} X) :
    ((monodromyEquivalence x).functor.obj L).V = L.obj ⟨x⟩ := rfl

-- The classification acts on a specific based loop by transport along that same loop.
example [PathConnectedSpace X] (x : X) (L : LocalCoefficientSystem.{u, v} X)
    (p : FundamentalGroup X x) :
    (((monodromyEquivalence x).functor.obj L).ρ p).asHom = (L.transport p.toPath).hom := rfl

-- The multiplication in the fundamental group traverses the right loop first.
example [PathConnectedSpace X] (x : X) (L : LocalCoefficientSystem.{u, v} X)
    (p q : FundamentalGroup X x) :
    (((monodromyEquivalence x).functor.obj L).ρ (p * q)).asHom =
      (L.transport q.toPath).hom ≫ (L.transport p.toPath).hom :=
  congrArg End.asHom (((monodromyEquivalence x).functor.obj L).ρ.map_mul p q)

-- A loop need not be trivial for its action on the constant system to be the identity.
example (A : AddCommGrpCat.{v}) (x : X) (p : FundamentalGroup X x) :
    ((constant A).transport p.toPath).hom = 𝟙 A := rfl
