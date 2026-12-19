/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.InternalGraph
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Types.Basic
import Batteries.Tactic.Lint

/-! Concrete well-founded and cyclic graphs, and diagnostics for internal graph rigidity. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.StructuralSetTheory

namespace InternalGraphTests

noncomputable section

/-- Initial maps in `Type` are monic, since the initial object is empty. -/
theorem initialMonoClassTypes : InitialMonoClass (Type 0) :=
  InitialMonoClass.of_isInitial Types.isInitialPEmpty fun _ =>
    (CategoryTheory.mono_iff_injective _).mpr (by intro x; exact x.elim)

attribute [local instance] initialMonoClassTypes

/-- The unique point of the one-vertex graph. -/
def unitPoint : ⊤_ (Type 0) ⟶ PUnit := ↾fun _ => PUnit.unit

/-- A global element cannot factor through the empty subobject in `Type`. -/
theorem not_bot_factors {X : Type} (f : ⊤_ (Type 0) ⟶ X) :
    ¬ (⊥ : Subobject X).Factors f := by
  intro h
  let t : ⊤_ (Type 0) := Types.terminalIso.inv PUnit.unit
  exact (Types.initialIso.hom ((Subobject.botCoeIsoInitial (B := X)).hom
    ((⊥ : Subobject X).factorThru f h t))).elim

/-- A single vertex with no edges. -/
def emptyGraph : InternalGraph (Type 0) where
  vertices := PUnit
  relation := ⊥

/-- The predecessor relation of the edgeless graph is empty. -/
theorem emptyGraph_not_rel (x y : ⊤_ (Type 0) ⟶ emptyGraph.vertices) :
    ¬ emptyGraph.Rel x y :=
  not_bot_factors _

/-- The well-foundedness hypotheses are satisfiable by a nonempty graph. -/
theorem emptyGraph_wellFounded : emptyGraph.IsWellFounded := by
  intro S hS
  have hpoint : S.Factors unitPoint := hS unitPoint (by
    intro y hy
    exact (emptyGraph_not_rel y unitPoint hy).elim)
  have htop : S.Factors (⊤ : Subobject PUnit).arrow := by
    have h := Subobject.factors_of_factors_right
      (terminal.from ((⊤ : Subobject PUnit) : Type)) hpoint
    have heq : (⊤ : Subobject PUnit).arrow =
        terminal.from ((⊤ : Subobject PUnit) : Type) ≫ unitPoint := by
      ext t
    rwa [heq]
  exact le_antisymm le_top (Subobject.le_of_factors htop)

/-- The one-vertex graph is extensional. -/
theorem emptyGraph_extensional : emptyGraph.IsExtensional := by
  intro x y _
  ext t
  exact Subsingleton.elim (α := PUnit) _ _

/-- A single vertex with a loop. -/
def loopGraph : InternalGraph (Type 0) where
  vertices := PUnit
  relation := ⊤

/-- The loop makes the empty subobject inductive, so internal well-foundedness rules it out. -/
theorem loopGraph_not_wellFounded : ¬ loopGraph.IsWellFounded := by
  intro hwell
  have hind : loopGraph.IsInductive ⊥ := by
    intro x hx
    exact hx x (Subobject.top_factors _)
  have htop : (⊥ : Subobject PUnit) = ⊤ := hwell ⊥ hind
  have h : (⊤ : Subobject PUnit).Factors unitPoint := Subobject.top_factors unitPoint
  rw [← htop] at h
  exact not_bot_factors unitPoint h

end

end InternalGraphTests

#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.hom_eq_id
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.iso_eq_refl
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.iso_unique
#print axioms InternalGraphTests.emptyGraph_wellFounded
#print axioms InternalGraphTests.loopGraph_not_wellFounded

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.InternalGraph
