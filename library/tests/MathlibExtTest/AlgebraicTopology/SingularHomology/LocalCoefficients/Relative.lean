/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients.Relative
import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section

open CategoryTheory Limits AlgebraicTopology AddCommGrpCat
open LocalCoefficientSystem.Relative
open scoped Simplicial

private abbrev B := TopCat.of Bool
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev F := AddCommGrpCat.of (ZMod 3)
private abbrev source : Pair := ⟨B, {false}, LocalCoefficientSystem.constant Z⟩
private abbrev target : Pair := ⟨B, {true}, LocalCoefficientSystem.constant F⟩
private def flipBool : B ⟶ B := TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩

-- The space map interchanges the components. The fiber map is reduction on the true source
-- component and zero on the false one: this is not induced by just one coefficient homomorphism.
private def swap : source ⟶ target where
  base := flipBool
  mapsTo := by rintro x (rfl : x = false); rfl
  coeff :=
    { app := fun x ↦ if x.as then ofHom (Int.castAddHom (ZMod 3)) else 0
      naturality := fun {x y} p ↦ by
        obtain ⟨r⟩ := p
        have hd := IsPreconnected.subsingleton (isConnected_range r.continuous).isPreconnected
        have h : x.as = y.as := r.source.symm.trans ((hd ⟨0, rfl⟩ ⟨1, rfl⟩).trans r.target)
        change 𝟙 Z ≫ _ = _ ≫ 𝟙 F
        rw [Category.id_comp, Category.comp_id, h] }

private abbrev pt (x : Bool) := (TopCat.toSSetObj₀Equiv (X := B)).symm x

-- The quotient kills a marked source generator, for every integer coefficient.
example : simplex source 0 (pt false) = 0 := by
  let x : TopCat.of source.subspace := ⟨false, rfl⟩
  exact simplex_subspace source 0 ((TopCat.toSSetObj₀Equiv (X := TopCat.of source.subspace)).symm x)

-- The surviving generator is pushed to the other point, and the reduction can be read back
-- in the target quotient; neither the subspace nor the coefficient map may be ignored.
example : (chainFunctor.map swap).f 0 (simplex source 0 (pt true) (5 : ℤ)) ≠ 0 := by
  let read : ∀ s : (TopCat.toSSet.obj B) _⦋0⦌, F ⟶ F := fun s ↦
    if TopCat.toSSetObj₀Equiv s = false then 𝟙 F else 0
  obtain ⟨det, hdet, _⟩ := (existsUnique_desc_iff target 0 read).mpr (by
    intro t
    have h := (TopCat.toSSetObj₀Equiv (X := TopCat.of target.subspace) t).property
    change (TopCat.toSSetObj₀Equiv (X := TopCat.of target.subspace) t).val = true at h
    change (if (TopCat.toSSetObj₀Equiv (X := TopCat.of target.subspace) t).val = false then
      𝟙 F else 0) = 0
    simp [h])
  let z := (chainFunctor.map swap).f 0 (simplex source 0 (pt true) (5 : ℤ))
  have hz : z = simplex target 0 (pt false) (2 : ZMod 3) := by
    exact ConcreteCategory.congr_hom (simplex_map swap 0 (pt true)) (5 : ℤ)
  have hd : det z = (2 : ZMod 3) := by
    rw [hz]
    exact ConcreteCategory.congr_hom (hdet (pt false)) (2 : ZMod 3)
  intro h
  change z = 0 at h
  rw [h, map_zero] at hd
  exact (by decide : (0 : ZMod 3) ≠ 2) hd

private abbrev point := TopCat.of Unit
private abbrev emptyPair (A : AddCommGrpCat.{0}) : Pair :=
  ⟨point, ∅, LocalCoefficientSystem.constant A⟩

private def coeffMap {A D : AddCommGrpCat.{0}} (f : A ⟶ D) : emptyPair A ⟶ emptyPair D where
  base := 𝟙 _
  mapsTo := Set.mapsTo_id _
  coeff :=
    { app := fun _ ↦ f
      naturality := fun {_ _} _ ↦ (Category.id_comp f).trans (Category.comp_id f).symm }

private def pointH₀ (A : AddCommGrpCat.{0}) : (homologyFunctor 0).obj (emptyPair A) ≅ A := by
  let P := emptyPair A
  have : IsEmpty P.subspace := inferInstanceAs (IsEmpty (∅ : Set point))
  have := isIso_projection_of_isEmpty P
  exact HomologicalComplex.homologyMapIso (asIso (projection P)).symm 0 ≪≫
    HomologicalComplex.homologyMapIso (LocalCoefficientSystem.singularChainComplexConstantIso
      (X := point) A) 0 ≪≫ singularHomologyZeroIso_of_contractible _ A Unit

private abbrev bit := ZMod 2
private abbrev V := AddCommGrpCat.of (bit × bit)
private abbrev W := AddCommGrpCat.of bit
private def pr : emptyPair V ⟶ emptyPair W := coeffMap (ofHom (AddMonoidHom.fst bit bit))
private def sect : emptyPair W ⟶ emptyPair V := coeffMap (ofHom (AddMonoidHom.inl bit bit))

-- The map induced on actual relative H₀ is a split epimorphism, but cannot be an isomorphism:
-- the groups have respectively four and two elements.
example : (homologyFunctor 0).map sect ≫ (homologyFunctor 0).map pr = 𝟙 _ := by
  rw [← Functor.map_comp]
  have h : sect ≫ pr = 𝟙 (emptyPair W) := by rfl
  rw [h]
  exact (homologyFunctor 0).map_id _

example : ¬ IsIso ((homologyFunctor 0).map pr) := by
  intro h
  let e := (pointH₀ V).symm ≪≫ asIso ((homologyFunctor 0).map pr) ≪≫ pointH₀ W
  have hn := Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv
  exact (by decide : Fintype.card (bit × bit) ≠ Fintype.card bit) (by
    simpa only [Nat.card_eq_fintype_card] using hn)

open scoped unitInterval

private abbrev interval := TopCat.of I
private def coords (x : FundamentalGroupoid I) : Z ≅ Z := by
  classical
  exact if x.as = 0 then Iso.refl _ else (AddEquiv.neg ℤ).toAddCommGrpIso
private abbrev varying : LocalCoefficientSystem I :=
  (LocalCoefficientSystem.constant Z).copyObj (fun _ ↦ Z) coords
private abbrev leftPair : Pair := ⟨interval, {0}, varying⟩
private abbrev rightPair : Pair := ⟨interval, {1}, LocalCoefficientSystem.constant F⟩
private def reversal : leftPair ⟶ rightPair where
  base := TopCat.ofHom (ContinuousMap.ofClass unitInterval.symmHomeomorph)
  mapsTo := by rintro x (rfl : x = 0); exact unitInterval.symm_zero
  coeff := (CategoryTheory.Functor.isoCopyObj (LocalCoefficientSystem.constant Z) _ coords).inv ≫
    { app := fun _ ↦ ofHom (Int.castAddHom (ZMod 3))
      naturality := fun {_ _} _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm }

-- In this trivializable local system the path from zero to one acts by negation in the
-- chosen fiber coordinates. Its coefficient-change map must undo that sign before reducing.
example : varying.map (X := ⟨0⟩) (Y := ⟨1⟩) (.mk ⟨ContinuousMap.id I, rfl, rfl⟩)
    (1 : ℤ) = (-1 : ℤ) := by
  simp [varying, Functor.copyObj, coords, LocalCoefficientSystem.constant]
  rfl

example : (chainFunctor.map reversal).f 0
    (simplex leftPair 0 ((TopCat.toSSetObj₀Equiv (X := interval)).symm 1) (1 : ℤ)) =
      simplex rightPair 0 ((TopCat.toSSetObj₀Equiv (X := interval)).symm 0) (2 : ZMod 3) := by
  let s := (TopCat.toSSetObj₀Equiv (X := interval)).symm 1
  have hh := ConcreteCategory.congr_hom (simplex_map reversal 0 s) (1 : ℤ)
  have ha : reversal.coeff.app ⟨(1 : I)⟩ (1 : ℤ) = (2 : ZMod 3) := by
    change Int.castAddHom (ZMod 3) ((coords ⟨(1 : I)⟩).inv (1 : ℤ)) = _
    simp [coords]; decide
  have hs : (TopCat.toSSet.map reversal.base).app _ s =
      (TopCat.toSSetObj₀Equiv (X := interval)).symm 0 := by
    apply (TopCat.toSSetObj₀Equiv (X := interval)).injective
    exact unitInterval.symm_one
  change _ = simplex rightPair 0 ((TopCat.toSSet.map reversal.base).app _ s)
    (reversal.coeff.app ⟨(1 : I)⟩ (1 : ℤ)) at hh
  rw [hs, ha] at hh
  exact hh
