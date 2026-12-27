/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.SBISequence

@[expose] public section

open CategoryTheory

universe w u

namespace CategoryTheory.NatSBIDiagram

section ZeroMorphisms

variable {A : Type u} [Category.{w} A] [Limits.HasZeroMorphisms A]

example (D : NatSBIDiagram (A := A)) (n : ℕ) :
    (𝟙 D : D ⟶ D).hMap n = 𝟙 (D.H n) := by
  simp

example {D D' D'' : NatSBIDiagram (A := A)}
    (F : D ⟶ D') (G : D' ⟶ D'') (n : ℕ) :
    (F ≫ G).hcMap n = F.hcMap n ≫ G.hcMap n := by
  simp

example {D D' : NatSBIDiagram (A := A)} (F : D ⟶ D')
    [∀ n : ℕ, IsIso (F.hMap n)] [∀ n : ℕ, IsIso (F.hcMap n)] :
    IsIso F :=
  F.isIso_of_components

end ZeroMorphisms

section Abelian

variable {A : Type u} [Category.{w} A] [Abelian A]

/-- Client test for the bounded comparison theorem: there is no ordinary
homology isomorphism hypothesis above the requested degree. -/
example {D D' : NatSBIDiagram (A := A)} (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact)
    (cD : D.ConnectiveBoundary) (cD' : D'.ConnectiveBoundary) (n : ℕ)
    (h : ∀ m : ℕ, m ≤ n → IsIso (F.hMap m)) :
    IsIso (F.hcMap n) :=
  F.isIso_hcMap_of_isIso_hMap_le hD hD' cD cD' n h

end Abelian

#print axioms Hom.isIso_hcMap_of_isIso_hMap_le
#print axioms Hom.isIso_of_components

end CategoryTheory.NatSBIDiagram

namespace SBIReverseTest

variable {A : Type u} [Category.{w} A] [Abelian A]

/-- Only the three local HC maps used at degree one are supplied; no all-degree
isomorphism premise is available. The actual ordinary evaluation map is inferred. -/
private theorem local_degree_one_ordinary_evaluation_isIso
    {D D' : NatSBIDiagram (A := A)} (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact)
    (cD : D.ConnectiveBoundary) (cD' : D'.ConnectiveBoundary)
    [Epi (F.hcMap 2)] [IsIso (F.hcMap 0)] [IsIso (F.hcMap 1)] :
    IsIso ((NatSBIDiagram.evalH (A := A) 1).map F) :=
  F.isIso_hMap_one hD hD' cD cD'

/-- Actual cyclic component isomorphisms earn a whole SBI morphism isomorphism
through the existing neutral component criterion. -/
private theorem cyclic_components_earn_whole_diagram_iso
    {D D' : NatSBIDiagram (A := A)} (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact)
    (cD : D.ConnectiveBoundary) (cD' : D'.ConnectiveBoundary)
    [∀ n : ℕ, IsIso (F.hcMap n)] : IsIso F := by
  letI : ∀ n : ℕ, IsIso (F.hMap n) := fun n =>
    F.isIso_hMap_of_isIso_hcMap hD hD' cD cD' (fun m => inferInstance) n
  exact F.isIso_of_components

end SBIReverseTest
