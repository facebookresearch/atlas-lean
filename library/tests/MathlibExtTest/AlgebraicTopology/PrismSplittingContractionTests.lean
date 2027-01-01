/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua -/

module

import MathlibExt.AlgebraicTopology.SimplexCategory.PrismMapDegeneracies
import MathlibExt.AlgebraicTopology.SimplicialObject.ConstantSourcePrism
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingZeroIso
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingDegreeOne
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingPrismFaceDescent
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexFirstContraction
import Mathlib.AlgebraicTopology.SimplicialSet.Splitting
import Mathlib.Tactic.FinCases

/-!
# Prism conventions on actual finite simplices

The duplicated vertex distinguishes two lifts of the collapse from [1] to [0]. The two
contractions of Δ[2] pin down both interval endpoints. The canonical nondegenerate splitting
of Δ[1] supplies the degree-zero comparison, the two degree-one summands and a descended
constant-true prism. Its native homotopy bridge is instantiated in `Type`, whose object and
morphism universes are distinct.
-/

noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject Opposite
open scoped Simplicial MonoidalCategory

namespace PrismSplittingContractionTests

example :
    (SimplexCategory.PrismMap.map (SimplexCategory.σ (0 : Fin 1)) (0 : Fin 2)).toOrderHom =
      (show Fin 3 →o Fin 2 from ⟨![0, 1, 1], by decide⟩) := by
  ext i
  fin_cases i <;> simp [SimplexCategory.PrismMap.map_apply]

example :
    (SimplexCategory.PrismMap.map (SimplexCategory.σ (0 : Fin 1)) (1 : Fin 2)).toOrderHom =
      (show Fin 3 →o Fin 2 from ⟨![0, 0, 1], by decide⟩) := by
  ext i
  fin_cases i <;> simp [SimplexCategory.PrismMap.map_apply]

private abbrev P : SSet.{0} := Δ[1]
private abbrev split := P.splitting
private abbrev Q : SimplicialObject (Type) := (SimplicialObject.const (Type)).obj Bool
private def constantTrue : P ⟶ Q where
  app _ := ↾fun _ => true
  naturality _ _ _ := by ext x; rfl
private def prescribed (n : ℕ) (_ : Fin (n + 1)) :
    split.N n ⟶ Q.obj (op ⦋n + 1⦌) := ↾fun _ => true

private lemma prism_constant {n : ℕ} (i : Fin (n + 1)) :
    split.prismDegree prescribed i = (↾fun _ => true) := by
  apply split.hom_ext'
  intro a
  rw [split.prismDegree_summand]
  ext x
  rfl

private theorem faceLaws (d : ℕ) :
    SplittingPrismFaceDescent.Faces split prescribed constantTrue constantTrue d :=
  { zero := by rw [prism_constant]; ext x; rfl
    last := by rw [prism_constant]; ext x; rfl
    early := fun r hr j hj => by rw [prism_constant, prism_constant]; ext x; rfl
    late := fun r j hj hj' => by rw [prism_constant, prism_constant]; ext x; rfl
    middle := fun r hr => by rw [prism_constant, prism_constant] }

private def splitHomotopy : SimplicialObject.Homotopy constantTrue constantTrue :=
  SplittingPrismFaceDescent.toHomotopy split prescribed constantTrue constantTrue
    (by rw [prism_constant]; ext x; rfl)
    (by rw [prism_constant]; ext x; rfl) fun d =>
      have h := faceLaws d
      ⟨by rw [h.zero], by rw [h.last], fun r hr j hj => by rw [h.early r hr j hj],
        fun r j hj hj' => by rw [h.late r j hj hj'], fun r hr => by rw [h.middle r hr]⟩

example : splitHomotopy.h (0 : Fin 1) = (↾fun _ => true) := prism_constant _
example : splitHomotopy.h (1 : Fin 2) ≫ Q.δ (Fin.last 2) = constantTrue.app (op ⦋1⦌) :=
  splitHomotopy.h_last_comp_δ_last 1

example : (split.zeroIso).hom ≫ (split.zeroIso).inv = 𝟙 (split.N 0) :=
  (split.zeroIso).hom_inv_id

private def old : split.N 0 ⟶ Bool := ↾fun _ => false
private def new : split.N 1 ⟶ Bool := ↾fun _ => true

example : split.ι 1 ≫ split.oneDesc old new = new := split.oneDesc_new old new
example : (split.ι 0 ≫ P.σ (0 : Fin 1)) ≫ split.oneDesc old new = old :=
  split.oneDesc_old old new

private abbrev degree := op ⦋2⦌
private def simplex : (Δ[2] : SSet.{0}).obj degree := ULift.up (𝟙 ⦋2⦌)
private def intervalZero : (Δ[1] : SSet.{0}).obj degree :=
  ULift.up (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)
private def intervalOne : (Δ[1] : SSet.{0}).obj degree :=
  ULift.up (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1)

example (i : Fin 3) : SSet.stdSimplex.asOrderHom
    ((SSet.stdSimplex.homotopyIdConstLast 2).h.app degree (simplex, intervalZero)) i = i := by
  rw [SSet.stdSimplex.homotopyIdConstLast_h_app_apply]
  rfl

example (i : Fin 3) : SSet.stdSimplex.asOrderHom
    ((SSet.stdSimplex.homotopyIdConstLast 2).h.app degree (simplex, intervalOne)) i =
      Fin.last 2 := by
  rw [SSet.stdSimplex.homotopyIdConstLast_h_app_apply]
  rfl

example (i : Fin 3) : SSet.stdSimplex.asOrderHom
    ((SSet.stdSimplex.homotopyConstFirstId 2).h.app degree (simplex, intervalZero)) i = 0 := by
  rw [SSet.stdSimplex.homotopyConstFirstId_coordinate]
  rfl

example (i : Fin 3) : SSet.stdSimplex.asOrderHom
    ((SSet.stdSimplex.homotopyConstFirstId 2).h.app degree (simplex, intervalOne)) i = i := by
  rw [SSet.stdSimplex.homotopyConstFirstId_coordinate]
  rfl

private def fromFalse : (SimplicialObject.const (Type)).obj PUnit ⟶ Q where
  app _ := ↾fun _ => false
  naturality _ _ _ := by ext x; rfl
private def falseEdge : PUnit ⟶ Q.obj (op ⦋1⦌) := ↾fun _ => false
private def constantSourceHomotopy := ConstantSourcePrism.homotopy fromFalse fromFalse falseEdge
  (by ext x; rfl) (by ext x; rfl)

example : constantSourceHomotopy.h (0 : Fin 1) PUnit.unit = false := rfl

end PrismSplittingContractionTests
