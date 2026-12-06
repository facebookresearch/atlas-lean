/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryCellComplex

/-!
# Tests: the two-step relative cell complex over `Fin 3`, also at a level

On two labelled batches, the relative cell complex `twoStepCellComplex` keeps the literal basic
cells, the chosen composable arrows with root the connecting map, and both attachment clauses with
their cell index maps, coproduct maps, chosen pushout legs and pushout squares. At a level `k`, each
recorded square is a pushout (`Functor.map_isPushout`), each recorded cofan is a level wedge
(`isColimitOfPreserves`), and each recorded cell equation holds. The level wedge agrees with
the image of the recorded colimit structure, and the root and final cell legs are carried
to the corresponding composites of level maps.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial HomotopicalAlgebra
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

section General

variable {ι₁ ι₂ : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ) {X₀ : SymmetricSpectrum}
  (g₁ : (∐ fun i => boundarySource (n₁ i) (m₁ i)) ⟶ X₀)
  (g₂ : (∐ fun i => boundarySource (n₂ i) (m₂ i)) ⟶ stage₁ n₁ m₁ g₁) (k : ℕ)

/-- The recorded source cofan of the first clause is a level wedge. -/
def attach₁_levelCofan₁ (j : Fin 3) :
    IsColimit ((SymmetricSpectrum.evaluation k).mapCocone (attach₁ n₁ m₁ n₂ m₂ g₁ j).cofan₁) :=
  isColimitOfPreserves (SymmetricSpectrum.evaluation k)
    (coproductIsCoproduct fun i => boundarySource (n₁ i) (m₁ i))

/-- The recorded target cofan of the second clause is a level wedge. -/
def attach₂_levelCofan₂ (j : Fin 3) :
    IsColimit ((SymmetricSpectrum.evaluation k).mapCocone (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ j).cofan₂) :=
  isColimitOfPreserves (SymmetricSpectrum.evaluation k)
    (coproductIsCoproduct fun i => boundaryTarget (n₂ i) (m₂ i))

/-- The level wedge is the image of the recorded colimit structure. -/
theorem attach₁_levelCofan₁_eq (j : Fin 3) :
    isColimitOfPreserves (SymmetricSpectrum.evaluation k) (attach₁ n₁ m₁ n₂ m₂ g₁ j).isColimit₁ =
      attach₁_levelCofan₁ n₁ m₁ n₂ m₂ g₁ k j :=
  Subsingleton.elim _ _

/-- The recorded attaching squares of both clauses, and of the record's own clauses after the
successor arrow isomorphism, are level pushouts. -/
example (j : Fin 3) :=
  (SymmetricSpectrum.evaluation k).map_isPushout (attach₁ n₁ m₁ n₂ m₂ g₁ j).isPushout
example (j : Fin 3) :=
  (SymmetricSpectrum.evaluation k).map_isPushout (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ j).isPushout
example (h : ¬ IsMax (0 : Fin 3)) :=
  (SymmetricSpectrum.evaluation k).map_isPushout
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 0 h).isPushout
example (h : ¬ IsMax (1 : Fin 3)) :=
  (SymmetricSpectrum.evaluation k).map_isPushout
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 1 h).isPushout

/-- The root arrow of the complex at level `k` is the composite of the two level left legs. -/
theorem level_root :
    (SymmetricSpectrum.evaluation k).map (historyArrows n₁ m₁ n₂ m₂ g₁ g₂).hom =
      (SymmetricSpectrum.evaluation k).map (pushout.inl g₁ (batchMap n₁ m₁)) ≫
        (SymmetricSpectrum.evaluation k).map (pushout.inl g₂ (batchMap n₂ m₂)) := by
  rw [twoStepCellComplex_root]
  exact Functor.map_comp _ _ _

/-- The final batch-`2` cell leg at level `k`. -/
theorem level_cellLeg₂_eq (b : ι₂) :
    (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (fun i => boundarySource (n₂ i) (m₂ i)) b ≫ g₂ ≫
          pushout.inl g₂ (batchMap n₂ m₂)) =
      (SymmetricSpectrum.evaluation k).map (freeBoundaryGenerator (n₂ b) (m₂ b)) ≫
        (SymmetricSpectrum.evaluation k).map
          (Sigma.ι (fun i => boundaryTarget (n₂ i) (m₂ i)) b ≫
            pushout.inr g₂ (batchMap n₂ m₂)) := by
  rw [← Functor.map_comp, cellLeg₂_eq]

/-- The final batch-`1` cell leg at level `k`. -/
theorem level_cellLeg₁_eq (a : ι₁) :
    (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (fun i => boundarySource (n₁ i) (m₁ i)) a ≫ g₁ ≫
          connecting n₁ m₁ n₂ m₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map (freeBoundaryGenerator (n₁ a) (m₁ a)) ≫
        (SymmetricSpectrum.evaluation k).map
          (Sigma.ι (fun i => boundaryTarget (n₁ i) (m₁ i)) a ≫
            pushout.inr g₁ (batchMap n₁ m₁) ≫ pushout.inl g₂ (batchMap n₂ m₂)) := by
  rw [← Functor.map_comp, cellLeg₁_eq]

end General

section Fixture

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ X₀)
  (g₂ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ stage₁ lvl₁ dim₁ g₁)

/-- The four basic cells, at the literal labels. -/
example (j : Fin 3) :
    cellFamily lvl₁ dim₁ lvl₂ dim₂ j (.inl true) = freeBoundaryGenerator 1 2 ∧
      cellFamily lvl₁ dim₁ lvl₂ dim₂ j (.inl false) = freeBoundaryGenerator 2 1 ∧
      cellFamily lvl₁ dim₁ lvl₂ dim₂ j (.inr true) = freeBoundaryGenerator 1 1 ∧
      cellFamily lvl₁ dim₁ lvl₂ dim₂ j (.inr false) = freeBoundaryGenerator 3 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The complex, its functor and its root arrow. -/
example : RelativeCellComplex.{0} (cellFamily lvl₁ dim₁ lvl₂ dim₂)
    (historyArrows lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).hom :=
  twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂
example : (twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).F =
    ComposableArrows.mk₂ (pushout.inl g₁ (batchMap lvl₁ dim₁))
      (pushout.inl g₂ (batchMap lvl₂ dim₂)) := rfl
example : (historyArrows lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).hom = connecting lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ :=
  twoStepCellComplex_root lvl₁ dim₁ lvl₂ dim₂ g₁ g₂

/-- Both clauses of the record: cell index maps and coproduct maps. -/
example (h : ¬ IsMax (0 : Fin 3)) :
    ((twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).attachCells 0 h).π = Sum.inl ∧
      ((twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).attachCells 0 h).m = batchMap lvl₁ dim₁ :=
  ⟨rfl, rfl⟩
example (h : ¬ IsMax (1 : Fin 3)) :
    ((twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).attachCells 1 h).π = Sum.inr ∧
      ((twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂).attachCells 1 h).m = batchMap lvl₂ dim₂ :=
  ⟨rfl, rfl⟩

/-- Both chosen pushouts: top maps and right legs of the unwrapped clauses. -/
example (j : Fin 3) : (attach₁ lvl₁ dim₁ lvl₂ dim₂ g₁ j).g₁ = g₁ ∧
    (attach₁ lvl₁ dim₁ lvl₂ dim₂ g₁ j).g₂ = pushout.inr g₁ (batchMap lvl₁ dim₁) := ⟨rfl, rfl⟩
example (j : Fin 3) : (attach₂ lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ j).g₁ = g₂ ∧
    (attach₂ lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ j).g₂ = pushout.inr g₂ (batchMap lvl₂ dim₂) := ⟨rfl, rfl⟩

/-- Level-`3` checks on the fixture (statements inferred). -/
example := attach₁_levelCofan₁ lvl₁ dim₁ lvl₂ dim₂ g₁ 3 0
example := attach₂_levelCofan₂ lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 3 1
example := attach₁_levelCofan₁_eq lvl₁ dim₁ lvl₂ dim₂ g₁ 3 0
example := (SymmetricSpectrum.evaluation 3).map_isPushout
  (attach₁ lvl₁ dim₁ lvl₂ dim₂ g₁ 0).isPushout
example := (SymmetricSpectrum.evaluation 3).map_isPushout
  (attach₂ lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 1).isPushout
example := congrArg (SymmetricSpectrum.evaluation 3).map
  ((attach₁ lvl₁ dim₁ lvl₂ dim₂ g₁ 0).hm true)
example := congrArg (SymmetricSpectrum.evaluation 3).map
  ((attach₂ lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 1).hm false)
example := level_root lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 3
example := level_cellLeg₁_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 3 true
example := level_cellLeg₂_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 3 false

end Fixture

#print axioms twoStepCellComplex
#print axioms attach₁_levelCofan₁_eq
#print axioms level_root
#print axioms level_cellLeg₁_eq
