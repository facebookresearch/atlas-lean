/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.CategoryHomology.BarFunctoriality
import MathlibExt.CategoryTheory.CategoryHomology.BarLinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Tactic.NormNum

/-!
# Coefficient transport on a nonidentity categorical bar summand

The parallel-arrow category has two objects and two actual arrows from zero to one.
The coefficient diagrams send these arrows to multiplication by 2 and 4, and by 3 and 6.
A natural transformation has component 2 at zero and component 3 at one. Its degree-one
bar transport therefore reads 2 on the raw left-arrow unit summand, while the zeroth
face changes the coefficient endpoint and the naturality square reads 6. The other
face and a degeneracy retain the left coefficient. The differing endpoint values
provide a negative control for using the right endpoint in coefficient transport.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoryHomology

namespace BarCoefficientParallelPairTests

private abbrev C := WalkingParallelPair
private abbrev V := ModuleCat.{0} ℤ
private abbrev Z : V := ModuleCat.of ℤ ℤ

private def times (n : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (X := Z) (Y := Z) (LinearMap.mulLeft ℤ n)

private lemma times_apply (n x : ℤ) : (times n).hom x = n * x := rfl

private abbrev diagram (a b : ℤ) : C ⥤ V := parallelPair (times a) (times b)
private abbrev M : C ⥤ V := diagram 2 4
private abbrev N : C ⥤ V := diagram 3 6

private lemma right_square : times 4 ≫ times 3 = times 2 ≫ times 6 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) * (4 * x) = 6 * (2 * x)
  ring

private def α : M ⟶ N :=
  parallelPairHom (times 2) (times 4) (times 3) (times 6)
    (times 2) (times 3) rfl right_square

private lemma α_zero (x : ℤ) : (α.app .zero).hom x = 2 * x := rfl
private lemma α_one (x : ℤ) : (α.app .one).hom x = 3 * x := rfl

private abbrev edge : ComposableArrows C 1 :=
  ComposableArrows.mk₁ WalkingParallelPairHom.left
private abbrev rightVertex : ComposableArrows C 0 := ComposableArrows.mk₀ .one
private abbrev faceZero : ComposableArrows C 0 := (nerve C).δ (0 : Fin 2) edge
private abbrev faceOne : ComposableArrows C 0 := (nerve C).δ (1 : Fin 2) edge
private abbrev degenerateEdge : ComposableArrows C 2 := (nerve C).σ (0 : Fin 2) edge

private def readObject (a b : ℤ) (x : C) : (diagram a b).obj x ⟶ Z := by
  cases x <;> exact 𝟙 Z

private def readBar (a b : ℤ) (n : ℕ) : coefficientBarObj (diagram a b) n ⟶ Z :=
  Sigma.desc (fun F : ComposableArrows C n => readObject a b F.left)

private lemma ι_readBar (a b : ℤ) {n : ℕ} (F : ComposableArrows C n) :
    coefficientBarι (diagram a b) F ≫ readBar a b n = readObject a b F.left := by
  dsimp only [coefficientBarι, readBar]
  exact Sigma.ι_comp_desc _ F

private def edgePoint : (coefficientBarObj (A := V) M 1 : V) :=
  (coefficientBarι M edge).hom (1 : ℤ)
private def targetRightPoint : (coefficientBarObj (A := V) M 0 : V) :=
  (coefficientBarι M rightVertex).hom (1 : ℤ)

private lemma raw_edge_value : (readBar 2 4 1).hom edgePoint = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom (ι_readBar 2 4 edge) (1 : ℤ)
  exact h

private lemma transported_edge_value :
    (readBar 3 6 1).hom ((coefficientBarMap α 1).hom edgePoint) = (2 : ℤ) := by
  have hmap := ConcreteCategory.congr_hom (coefficientBarι_map α edge) (1 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 3 6 edge) (2 : ℤ)
  change (coefficientBarMap α 1).hom edgePoint = (coefficientBarι N edge).hom (2 : ℤ) at hmap
  exact (congrArg (readBar 3 6 1).hom hmap).trans hread

private lemma transported_right_value :
    (readBar 3 6 0).hom ((coefficientBarMap α 0).hom targetRightPoint) = (3 : ℤ) := by
  have hmap := ConcreteCategory.congr_hom (coefficientBarι_map α rightVertex) (1 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 3 6 rightVertex) (3 : ℤ)
  change (coefficientBarMap α 0).hom targetRightPoint =
    (coefficientBarι N rightVertex).hom (3 : ℤ) at hmap
  exact (congrArg (readBar 3 6 0).hom hmap).trans hread

private lemma face_zero_coefficient (a b : ℤ) :
    coefficientFaceHom (diagram a b) (0 : Fin 2) edge = times a := by
  rw [coefficientFaceHom_zero]
  rfl

private lemma face_one_coefficient (a b : ℤ) :
    coefficientFaceHom (diagram a b) (1 : Fin 2) edge = 𝟙 Z := rfl

private lemma degeneracy_coefficient (a b : ℤ) :
    coefficientDegeneracyHom (diagram a b) (0 : Fin 2) edge = 𝟙 Z := rfl

private lemma face_zero_value :
    (readBar 2 4 0).hom ((coefficientBarFace M (0 : Fin 2)).hom edgePoint) = (2 : ℤ) := by
  have hface := ConcreteCategory.congr_hom (coefficientBarι_face M (0 : Fin 2) edge) (1 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 2 4 faceZero) (2 : ℤ)
  rw [face_zero_coefficient] at hface
  change (coefficientBarFace M (0 : Fin 2)).hom edgePoint =
    (coefficientBarι M faceZero).hom (2 : ℤ) at hface
  exact (congrArg (readBar 2 4 0).hom hface).trans hread

private lemma face_one_value :
    (readBar 2 4 0).hom ((coefficientBarFace M (1 : Fin 2)).hom edgePoint) = (1 : ℤ) := by
  have hface := ConcreteCategory.congr_hom (coefficientBarι_face M (1 : Fin 2) edge) (1 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 2 4 faceOne) (1 : ℤ)
  rw [face_one_coefficient] at hface
  change (coefficientBarFace M (1 : Fin 2)).hom edgePoint =
    (coefficientBarι M faceOne).hom (1 : ℤ) at hface
  exact (congrArg (readBar 2 4 0).hom hface).trans hread

private lemma transported_face_zero_value :
    (readBar 3 6 0).hom
      ((coefficientBarFace N (0 : Fin 2)).hom
        ((coefficientBarMap α 1).hom edgePoint)) = (6 : ℤ) := by
  have hmap := ConcreteCategory.congr_hom (coefficientBarι_map α edge) (1 : ℤ)
  change (coefficientBarMap α 1).hom edgePoint = (coefficientBarι N edge).hom (2 : ℤ) at hmap
  rw [hmap]
  have hface := ConcreteCategory.congr_hom (coefficientBarι_face N (0 : Fin 2) edge) (2 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 3 6 faceZero) (6 : ℤ)
  rw [face_zero_coefficient] at hface
  change (coefficientBarFace N (0 : Fin 2)).hom ((coefficientBarι N edge).hom (2 : ℤ)) =
    (coefficientBarι N faceZero).hom (6 : ℤ) at hface
  exact (congrArg (readBar 3 6 0).hom hface).trans hread

private lemma face_transport_value :
    (readBar 3 6 0).hom
      ((coefficientBarMap α 0).hom ((coefficientBarFace M (0 : Fin 2)).hom edgePoint)) =
        (6 : ℤ) := by
  have h := ConcreteCategory.congr_hom
    (coefficientBarMap_naturality_face α (0 : Fin 2)) edgePoint
  change (coefficientBarFace N (0 : Fin 2)).hom ((coefficientBarMap α 1).hom edgePoint) =
    (coefficientBarMap α 0).hom ((coefficientBarFace M (0 : Fin 2)).hom edgePoint) at h
  exact (congrArg (readBar 3 6 0).hom h).symm.trans transported_face_zero_value

private lemma degeneracy_transport_value :
    (readBar 3 6 2).hom
      ((coefficientBarMap α 2).hom ((coefficientBarDegeneracy M (0 : Fin 2)).hom edgePoint)) =
        (2 : ℤ) := by
  have hdeg := ConcreteCategory.congr_hom
    (coefficientBarι_degeneracy M (0 : Fin 2) edge) (1 : ℤ)
  rw [degeneracy_coefficient] at hdeg
  change (coefficientBarDegeneracy M (0 : Fin 2)).hom edgePoint =
    (coefficientBarι M degenerateEdge).hom (1 : ℤ) at hdeg
  rw [hdeg]
  have hmap := ConcreteCategory.congr_hom (coefficientBarι_map α degenerateEdge) (1 : ℤ)
  have hread := ConcreteCategory.congr_hom (ι_readBar 3 6 degenerateEdge) (2 : ℤ)
  change (coefficientBarMap α 2).hom ((coefficientBarι M degenerateEdge).hom (1 : ℤ)) =
    (coefficientBarι N degenerateEdge).hom (2 : ℤ) at hmap
  exact (congrArg (readBar 3 6 2).hom hmap).trans hread

example : (M.map WalkingParallelPairHom.left).hom (1 : ℤ) = (2 : ℤ) ∧
    (N.map WalkingParallelPairHom.left).hom (1 : ℤ) = (3 : ℤ) := ⟨rfl, rfl⟩

example : (α.app .zero).hom (1 : ℤ) = (2 : ℤ) ∧ (α.app .one).hom (1 : ℤ) = (3 : ℤ) ∧
    (α.app .zero).hom (1 : ℤ) ≠ (α.app .one).hom (1 : ℤ) := by
  refine ⟨rfl, rfl, ?_⟩
  change (2 : ℤ) ≠ 3
  decide

example : (readBar 2 4 1).hom edgePoint = 1 ∧ edgePoint ≠ 0 := by
  refine ⟨raw_edge_value, ?_⟩
  intro hzero
  have h := raw_edge_value
  rw [hzero, (readBar 2 4 1).hom.map_zero] at h
  exact zero_ne_one h

example : (readBar 3 6 1).hom ((coefficientBarMap α 1).hom edgePoint) = 2 :=
  transported_edge_value

example : (readBar 3 6 0).hom ((coefficientBarMap α 0).hom targetRightPoint) = 3 :=
  transported_right_value

example : (readBar 2 4 0).hom ((coefficientBarFace M (0 : Fin 2)).hom edgePoint) = 2 ∧
    (readBar 2 4 0).hom ((coefficientBarFace M (1 : Fin 2)).hom edgePoint) = 1 :=
  ⟨face_zero_value, face_one_value⟩

example : (readBar 3 6 0).hom
    ((coefficientBarFace N (0 : Fin 2)).hom ((coefficientBarMap α 1).hom edgePoint)) = 6 ∧
      (readBar 3 6 0).hom
        ((coefficientBarMap α 0).hom ((coefficientBarFace M (0 : Fin 2)).hom edgePoint)) = 6 :=
  ⟨transported_face_zero_value, face_transport_value⟩

example : (readBar 3 6 2).hom
    ((coefficientBarMap α 2).hom ((coefficientBarDegeneracy M (0 : Fin 2)).hom edgePoint)) = 2 :=
  degeneracy_transport_value

example : (readBar 3 6 1).hom ((coefficientBarMap α 1).hom edgePoint) ≠
    (α.app .one).hom (1 : ℤ) := by
  rw [transported_edge_value, α_one]
  decide

end BarCoefficientParallelPairTests

section GeneralScalarLinearity

universe wS uJ vJ uV vV

variable {S : Type wS} [Semiring S]
  {J : Type uJ} [Category.{vJ} J]
  {V : Type uV} [Category.{vV} V] [Preadditive V] [CategoryTheory.Linear S V]
  [HasCoproducts.{max uJ vJ} V]
  {M N : J ⥤ V}

-- This calls the exported bar instance for an arbitrary semiring and category.
-- No Functor.Linear hypothesis or integer specialization supplies the property.
example (s : S) (α : M ⟶ N) :
    (coefficientBarSimplicialFunctor (C := J) (A := V)).map (s • α) =
      s • (coefficientBarSimplicialFunctor (C := J) (A := V)).map α :=
  (coefficientBarSimplicialFunctor (C := J) (A := V)).map_smul s α

end GeneralScalarLinearity
