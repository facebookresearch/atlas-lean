/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.FiniteStageCoefficients
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Surviving and vanishing coordinates in circle homology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Function

namespace FiniteStageCoefficientsTest

private abbrev P := AddCommGrpCat.of (ℤ × ℤ)
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev fst : P ⟶ Z := AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)
private abbrev step : P ⟶ P := AddCommGrpCat.ofHom (fst.hom.prod 0)
private abbrev G : ℕ ⥤ AddCommGrpCat := Functor.ofSequence (X := fun _ => P) (fun _ => step)
private abbrev T := TopCat.sphere.{0} 1
private abbrev H := singularHomologyFunctor.{0} AddCommGrpCat.{0} 1
private abbrev coord (A : AddCommGrpCat.{0}) := (sphereHomologyDiagonalIso A 1 one_ne_zero)

private def detector : Cocone G where
  pt := Z
  ι := NatTrans.ofSequence (fun _ => fst) (fun i => by
    rw [Functor.ofSequence_map_homOfLE_succ]; rfl)

private abbrev A : AddCommGrpCat.{0} := colimit G
private def a : A := colimit.ι G 0 ((1, 0) : ℤ × ℤ)
private def gen : (H.obj A).obj T := (coord A).inv a
private abbrev B := AddSubgroup.zmultiples gen

private lemma read_back {U V : AddCommGrpCat.{0}} (e : U ≅ V) (v : V) : e.hom (e.inv v) = v :=
  ConcreteCategory.congr_hom e.inv_hom_id v

private lemma coord_gen : (coord A).hom gen = a := read_back (coord A) a

private lemma first_coordinate (j : ℕ) (y : G.obj j) :
    colimit.desc G detector (colimit.ι G j y) = (y : ℤ × ℤ).1 :=
  ConcreteCategory.congr_hom (colimit.ι_desc detector j) y

-- Every coefficient stage loses its second coordinate on the next step. The persistent
-- circle class not only lifts: any compatible lift of the generator must retain its first
-- coordinate, and that coordinate is exactly one.
example : (∀ i : ℕ, ¬Injective (G.map (homOfLE (i.le_add_right 1)))) ∧
    IsAddTorsionFree A ∧
    ∃ (j : ℕ) (s : B →+ (H.obj (G.obj j)).obj T), Injective s ∧
      (((H.map (colimit.ι G j)).app T).hom.comp s = B.subtype) ∧
      ((coord (G.obj j)).hom (s ⟨gen, AddSubgroup.mem_zmultiples gen⟩) : ℤ × ℤ).1 = 1 := by
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [Functor.ofSequence_map_homOfLE_succ] at hi
    have h := hi (a₁ := ((0, 0) : ℤ × ℤ)) (a₂ := ((0, 1) : ℤ × ℤ)) rfl
    exact (by decide : ((0, 0) : ℤ × ℤ) ≠ (0, 1)) h
  · let _ (j : ℕ) : IsAddTorsionFree (G.obj j) := inferInstanceAs (IsAddTorsionFree (ℤ × ℤ))
    exact AddCommGrpCat.FilteredColimits.isAddTorsionFree_of_stages G (colimit.isColimit G)
  · have hB : AddSubgroup.FG B := inferInstanceAs (IsAddFG (AddSubgroup.zmultiples gen))
    obtain ⟨j, s, hi, h⟩ := exists_stage_coefficient_subgroup T G (colimit.isColimit G) 1 B hB
    let z : B := ⟨gen, AddSubgroup.mem_zmultiples gen⟩
    refine ⟨j, s, hi, h, ?_⟩
    have hz : (H.map (colimit.ι G j)).app T (s z) = gen := DFunLike.congr_fun h z
    have hn := ConcreteCategory.congr_hom
      (sphereHomologyDiagonalIso_hom_naturality_coefficient (colimit.ι G j) 1 one_ne_zero) (s z)
    have hj : colimit.ι G j ((coord (G.obj j)).hom (s z)) = a :=
      hn.symm.trans ((congrArg (fun z => (coord A).hom z) hz).trans coord_gen)
    exact (first_coordinate j _).symm.trans ((congrArg (colimit.desc G detector) hj).trans
      (first_coordinate 0 ((1, 0) : ℤ × ℤ)))

end FiniteStageCoefficientsTest
