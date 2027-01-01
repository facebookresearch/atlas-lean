/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Localization.HasLocalization

/-!
# Equality of natural transformations from cofibrant representatives

In a model category, each initial map factors through a cofibrant object
by a trivial fibration, and the terminal map from a cofibrant object factors
through a cofibrant and fibrant object by a trivial cofibration. Naturality
along these individual weak maps extends equality on cofibrant and fibrant
representatives to the whole localization; equality on all cofibrant
representatives is the special case. No functorial replacement is required,
including for several variables.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v uD vD

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

/-- Equality on cofibrant and fibrant representatives determines a natural transformation
on the localization. Equality on all cofibrant representatives is the special case. -/
theorem natTrans_ext_cofibrant {F G : Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X : C) [IsCofibrant X] [IsFibrant X],
      τ.app ((π).obj X) = τ'.app ((π).obj X)) : τ = τ' := by
  have hcof : ∀ (X : C) [IsCofibrant X], τ.app ((π).obj X) = τ'.app ((π).obj X) := by
    intro X _
    let b := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from X)
    have : Cofibration b.i := (cofibration_iff b.i).mpr b.hi.1
    have : IsCofibrant b.Z := isCofibrant_of_cofibration b.i
    have : IsFibrant b.Z :=
      (isFibrant_iff_of_isTerminal b.p terminalIsTerminal).mpr ((fibration_iff _).mpr b.hp)
    have : IsIso ((π).map b.i) := Localization.inverts π (weakEquivalences C) b.i b.hi.2
    apply (cancel_mono (G.map ((π).map b.i))).mp
    rw [← τ.naturality, ← τ'.naturality, h b.Z]
  apply Localization.natTrans_ext π (weakEquivalences C)
  intro X
  let a := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (initial.to X)
  let : Cofibration a.i := (cofibration_iff a.i).mpr a.hi
  let : IsCofibrant a.Z :=
    (isCofibrant_iff_of_isInitial a.i initialIsInitial).mpr inferInstance
  let : IsIso ((π).map a.p) :=
    Localization.inverts π (weakEquivalences C) a.p a.hp.2
  apply (cancel_epi (F.map ((π).map a.p))).mp
  rw [τ.naturality, τ'.naturality, hcof a.Z]

/-- Equality on pairs of cofibrant and fibrant representatives determines a bifunctor
transformation. Equality on all pairs of cofibrant representatives is the special case. -/
theorem natTrans₂_ext_cofibrant {F G : Ho ⥤ Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X Y : C) [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y],
      (τ.app ((π).obj X)).app ((π).obj Y) = (τ'.app ((π).obj X)).app ((π).obj Y)) :
    τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _ _
  apply natTrans_ext_cofibrant
  intro Y _ _
  exact h X Y

/-- Equality on triples of cofibrant and fibrant representatives determines a trifunctor
transformation. Equality on all triples of cofibrant representatives is the special case. -/
theorem natTrans₃_ext_cofibrant {F G : Ho ⥤ Ho ⥤ Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X Y Z : C) [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
      [IsCofibrant Z] [IsFibrant Z],
      ((τ.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) =
        ((τ'.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)) : τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _ _
  apply natTrans₂_ext_cofibrant
  intro Y Z _ _ _ _
  exact h X Y Z

/-- Equality on four cofibrant and fibrant representatives determines a four-variable
transformation. Equality on all four-tuples of cofibrant representatives is the special case. -/
theorem natTrans₄_ext_cofibrant {F G : Ho ⥤ Ho ⥤ Ho ⥤ Ho ⥤ D}
    {τ τ' : F ⟶ G}
    (h : ∀ (X Y Z E : C) [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
      [IsCofibrant Z] [IsFibrant Z] [IsCofibrant E] [IsFibrant E],
      (((τ.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)).app ((π).obj E) =
        (((τ'.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)).app ((π).obj E)) :
    τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _ _
  apply natTrans₃_ext_cofibrant
  intro Y Z E _ _ _ _ _ _
  exact h X Y Z E

end HomotopicalAlgebra
