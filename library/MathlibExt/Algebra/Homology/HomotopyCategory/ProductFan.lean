/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Homotopy.ProductLift
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Products in the homotopy category from complex products

The quotient functor sends a product fan of cochain complexes to a product fan
in the homotopy category. Morphisms are lifted by choosing chain-map representatives.
Uniqueness follows by lifting their component homotopies into the product complex.
-/

@[expose] public noncomputable section

namespace HomotopyCategory

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProducts.{w} C]
  {α : Type w} (K : α → CochainComplex C ℤ)

local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- Component homotopies give the universal property of the quotient product fan. -/
def isLimit_quotientProductFan {P : CochainComplex C ℤ}
    (π : ∀ a, P ⟶ K a) (hp : IsLimit (Fan.mk P π)) :
    IsLimit (Fan.mk (Q.obj P) (fun a => Q.map (π a))) := by
  refine Fan.IsLimit.mk _
    (fun s => Q.map (Fan.IsLimit.lift hp (fun a => (s.proj a).out))) ?_ ?_
  · intro s a
    change Q.map (Fan.IsLimit.lift hp (fun b => (s.proj b).out)) ≫
      Q.map (π a) = s.proj a
    rw [← Q.map_comp, Fan.IsLimit.fac]
    exact quotient_map_out (s.proj a)
  · intro s m hm
    let f : s.pt.as ⟶ P := Fan.IsLimit.lift hp (fun a => (s.proj a).out)
    have hcomponent (a : α) : Q.map (m.out ≫ π a) = Q.map (f ≫ π a) := by
      calc
        Q.map (m.out ≫ π a) = m ≫ Q.map (π a) := by
          rw [Q.map_comp, quotient_map_out]
        _ = s.proj a := hm a
        _ = Q.map (f ≫ π a) := by
          dsimp only [f]
          rw [Fan.IsLimit.fac, quotient_map_out]
    have h : Homotopy m.out f := Homotopy.intoProduct K π hp
      (fun a => HomotopyCategory.homotopyOfEq _ _ (hcomponent a))
    simpa only [quotient_map_out] using HomotopyCategory.eq_of_homotopy m.out f h

/-- The chosen complex product represents the product of its factors
in the homotopy category. -/
def isLimit_quotientNativeProduct :
    IsLimit (Fan.mk (Q.obj (∏ᶜ K)) (fun a => Q.map (Pi.π K a))) :=
  isLimit_quotientProductFan K (Pi.π K) (limit.isLimit (Discrete.functor K))

end HomotopyCategory
