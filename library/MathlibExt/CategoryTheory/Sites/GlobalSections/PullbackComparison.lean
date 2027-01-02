/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ClosedSubschemeSections.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# The original adjunction-unit map on sections and global sections
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Sites

section Sections

variable {C : Type*} [Category C] {D : Type*} [Category D] (G : C ⥤ D)
  (A : Type*) [Category A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [G.IsContinuous J K] {P : Sheaf J A ⥤ Sheaf K A}

/-- The comparison map on sections induced by a continuous functor of sites `G` together with an
adjunction between an inverse-image functor `P` and restriction along `G`: a section over `U` is
carried by the unit of the adjunction to a section of `P` over `G.obj U`, and then restricted
along a morphism `g : V ⟶ G.obj U`. -/
public def sectionsPullbackComparison (adj : P ⊣ G.sheafPushforwardContinuous A J K)
    {U : C} {V : D} (g : V ⟶ G.obj U) :
    (sheafSections J A).obj (op U) ⟶ P ⋙ (sheafSections K A).obj (op V) :=
  Functor.whiskerRight adj.unit ((sheafSections J A).obj (op U)) ≫
    Functor.whiskerLeft P ((sheafSections K A).map g.op)

/-- The comparison map on sections is the unit of the adjunction over `G.obj U`, restricted along
the chosen morphism. -/
public theorem sectionsPullbackComparison_app
    (adj : P ⊣ G.sheafPushforwardContinuous A J K) {U : C} {V : D} (g : V ⟶ G.obj U)
    (F : Sheaf J A) :
    (sectionsPullbackComparison G A J K adj g).app F =
      (adj.unit.app F).hom.app (op U) ≫ (P.obj F).obj.map g.op :=
  rfl

/-- If the image of `U` is a terminal object, the comparison map on sections does not depend on
the chosen morphism `V ⟶ G.obj U`. -/
public theorem sectionsPullbackComparison_eq_of_isTerminal
    (adj : P ⊣ G.sheafPushforwardContinuous A J K) {U : C} {V : D}
    (hGU : IsTerminal (G.obj U)) (g g' : V ⟶ G.obj U) :
    sectionsPullbackComparison G A J K adj g =
      sectionsPullbackComparison G A J K adj g' := by
  rw [hGU.hom_ext g g']

end Sections

section GlobalSections

variable {C : Type*} [Category C] {D : Type*} [Category D] (G : C ⥤ D)
  (A : Type*) [Category A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [G.IsContinuous J K] {P : Sheaf J A ⥤ Sheaf K A}
  [HasWeakSheafify J A] [HasWeakSheafify K A] [HasTerminal C] [HasTerminal D]

/-- The comparison map on global sections induced by a continuous functor of sites and an
adjunction between an inverse-image functor and restriction along it, on sites with terminal
objects. -/
public def globalSectionsPullbackComparison
    (adj : P ⊣ G.sheafPushforwardContinuous A J K) {U : C} {V : D}
    (hU : IsTerminal U) (hV : IsTerminal V) (g : V ⟶ G.obj U) :
    Sheaf.Γ J A ⟶ P ⋙ Sheaf.Γ K A :=
  (Sheaf.ΓNatIsoSheafSections J A hU).hom ≫ sectionsPullbackComparison G A J K adj g ≫
    Functor.whiskerLeft P (Sheaf.ΓNatIsoSheafSections K A hV).inv

/-- The comparison map on global sections is the comparison map on sections over the two terminal
objects, read through the identification of global sections with sections over a terminal
object. -/
public theorem globalSectionsPullbackComparison_app
    (adj : P ⊣ G.sheafPushforwardContinuous A J K) {U : C} {V : D}
    (hU : IsTerminal U) (hV : IsTerminal V) (g : V ⟶ G.obj U) (F : Sheaf J A) :
    (globalSectionsPullbackComparison G A J K adj hU hV g).app F =
      (Sheaf.ΓNatIsoSheafSections J A hU).hom.app F ≫
        (sectionsPullbackComparison G A J K adj g).app F ≫
          (Sheaf.ΓNatIsoSheafSections K A hV).inv.app (P.obj F) :=
  rfl

/-- If the image of the terminal object is terminal, the comparison map on global sections does
not depend on the chosen morphism of terminal objects. -/
public theorem globalSectionsPullbackComparison_eq_of_isTerminal
    (adj : P ⊣ G.sheafPushforwardContinuous A J K) {U : C} {V : D}
    (hU : IsTerminal U) (hV : IsTerminal V) (hGU : IsTerminal (G.obj U))
    (g g' : V ⟶ G.obj U) :
    globalSectionsPullbackComparison G A J K adj hU hV g =
      globalSectionsPullbackComparison G A J K adj hU hV g' := by
  rw [hGU.hom_ext g g']

end GlobalSections

end CategoryTheory.Sites
