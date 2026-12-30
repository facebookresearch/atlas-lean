/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Shift coherence of the original singleton localization chart

The comparison from a derived singleton to the localized bounded-homotopy
singleton is the native fully faithful preimage of
`DerivedCategory.singleFunctorIsoCompQh`. These are the actual comparisons
used by the retained right-derived singleton-unit target chart.

Their shift square is obtained from the native morphism of singleton
families, using the two native full-subcategory lifts. No singleton chart
or shift compatibility is supplied as an input.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u v w

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The original singleton localization comparisons respect every actual
singleton shift. This identifies the bounded target chart with the raw
homotopy-family shift chart. -/
theorem singleQhComparison_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    let q : ∀ n : ℤ, singleFunctor C n ≅
        HomotopyCategory.Plus.singleFunctor C n ⋙ Qh :=
      fun n => Functor.fullyFaithfulCancelRight ι
        (DerivedCategory.singleFunctorIsoCompQh C n)
    ((singleFunctors C).shiftIso m a b hab).hom.app X ≫ (q a).hom.app X =
      ((q b).hom.app X)⟦m⟧' ≫
        (((HomotopyCategory.Plus.singleFunctors C).postcomp Qh).shiftIso
          m a b hab).hom.app X := by
  dsimp only
  let L : Plus C ⥤ DerivedCategory C := ι
  let S := singleFunctors C
  let T := (HomotopyCategory.Plus.singleFunctors C).postcomp Qh
  let q : ∀ n : ℤ, singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ Qh :=
    fun n => Functor.fullyFaithfulCancelRight L
      (DerivedCategory.singleFunctorIsoCompQh C n)
  let eD : S.postcomp L ≅ DerivedCategory.singleFunctors C := by
    dsimp only [S, L, singleFunctors]
    exact SingleFunctors.liftPostcompIso ..
  let eH : (HomotopyCategory.Plus.singleFunctors C).postcomp
      (HomotopyCategory.Plus.ι C) ≅ HomotopyCategory.singleFunctors C := by
    dsimp only [HomotopyCategory.Plus.singleFunctors]
    exact SingleFunctors.liftPostcompIso ..
  let eV : S.postcomp L ≅ T.postcomp L :=
    eD ≪≫ DerivedCategory.singleFunctorsPostcompQhIso C ≪≫
      (SingleFunctors.postcompFunctor C ℤ (DerivedCategory.Qh :
        HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)).mapIso eH.symm ≪≫
      SingleFunctors.postcompPostcompIso (HomotopyCategory.Plus.singleFunctors C)
        (HomotopyCategory.Plus.ι C) DerivedCategory.Qh ≪≫
      SingleFunctors.postcompIsoOfIso (HomotopyCategory.Plus.singleFunctors C)
        (QhCompιIsoιCompQh C).symm ≪≫
      (SingleFunctors.postcompPostcompIso (HomotopyCategory.Plus.singleFunctors C)
        Qh L).symm
  have hV (n : ℤ) (Y : C) : (eV.hom.hom n).app Y =
      (DerivedCategory.singleFunctorIsoCompQh C n).hom.app Y := by
    let A := (DerivedCategory.singleFunctor C n).obj Y
    let P : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
    let K := (HomotopyCategory.singleFunctor C n).obj Y
    let B := P.obj K
    let t : A ⟶ B := ((DerivedCategory.singleFunctorsPostcompQhIso C).hom.hom n).app Y
    let v := P.map ((eH.inv.hom n).app Y)
    have hD : (eD.hom.hom n).app Y = 𝟙 A := rfl
    have hH : (eH.inv.hom n).app Y = 𝟙 K := rfl
    have hv : v = 𝟙 B := Eq.trans (congrArg P.map hH) (P.map_id K)
    change (eD.hom.hom n).app Y ≫ t ≫ v ≫ 𝟙 B ≫ 𝟙 B ≫ 𝟙 B = t
    rw [hD, hv]
    have hTail : (𝟙 B) ≫ 𝟙 B ≫ 𝟙 B ≫ 𝟙 B = 𝟙 B :=
      Eq.trans (Category.id_comp ((𝟙 B) ≫ 𝟙 B ≫ 𝟙 B))
        (Eq.trans (Category.id_comp ((𝟙 B) ≫ 𝟙 B)) (Category.id_comp (𝟙 B)))
    exact Eq.trans (Category.id_comp (t ≫ 𝟙 B ≫ 𝟙 B ≫ 𝟙 B ≫ 𝟙 B))
      (Eq.trans (congrArg (fun k : B ⟶ B => t ≫ k) hTail) (Category.comp_id t))
  have hq (n : ℤ) (Y : C) : L.map ((q n).hom.app Y) = (eV.hom.hom n).app Y := by
    let A : C ⥤ Plus C := singleFunctor C n
    let B : C ⥤ Plus C := HomotopyCategory.Plus.singleFunctor C n ⋙ Qh
    let e : A ⋙ L ≅ B ⋙ L := DerivedCategory.singleFunctorIsoCompQh C n
    let u : L.obj (A.obj Y) ⟶ L.obj (B.obj Y) := e.hom.app Y
    have hu : (q n).hom.app Y = L.preimage u :=
      Functor.fullyFaithfulCancelRight_hom_app (F := A) (G := B) (H := L) e Y
    have hp : L.map (L.preimage u) = u := L.map_preimage (X := A.obj Y) (Y := B.obj Y) u
    exact Eq.trans (congrArg L.map hu) (Eq.trans hp (hV n Y).symm)
  let J := shiftFunctor (DerivedCategory C) m
  let A := (S.functor b).obj X
  let B := (T.functor b).obj X
  let s := (S.shiftIso m a b hab).hom.app X
  let t := (T.shiftIso m a b hab).hom.app X
  let u := (q a).hom.app X
  let v : A ⟶ B := (q b).hom.app X
  let sv := (shiftFunctor (Plus C) m).map v
  let k := (L.commShiftIso m).inv.app A
  let k' := (L.commShiftIso m).inv.app B
  let x := ((S.postcomp L).shiftIso m a b hab).hom.app X
  let y := ((T.postcomp L).shiftIso m a b hab).hom.app X
  have hx : x = k ≫ L.map s :=
    SingleFunctors.postcomp_shiftIso_hom_app S L m a b hab X
  have hy : y = k' ≫ L.map t :=
    SingleFunctors.postcomp_shiftIso_hom_app T L m a b hab X
  have hc : x ≫ (eV.hom.hom a).app X = J.map ((eV.hom.hom b).app X) ≫ y :=
    congr_app (eV.hom.comm m a b hab) X
  have hStart : (k ≫ L.map s) ≫ L.map u = x ≫ (eV.hom.hom a).app X :=
    Eq.trans (congrArg (fun z => z ≫ L.map u) hx.symm)
      (congrArg (fun z => x ≫ z) (hq a X))
  have hEnd : J.map ((eV.hom.hom b).app X) ≫ y = J.map (L.map v) ≫ k' ≫ L.map t :=
    Eq.trans (congrArg (fun z => J.map z ≫ y) (hq b X).symm)
      (congrArg (fun z => J.map (L.map v) ≫ z) hy)
  have hSquare : (k ≫ L.map s) ≫ L.map u = J.map (L.map v) ≫ k' ≫ L.map t :=
    Eq.trans hStart (Eq.trans hc hEnd)
  have hn : J.map (L.map v) ≫ k' = k ≫ L.map sv :=
    (L.commShiftIso m).inv.naturality v
  have hSource : k ≫ L.map (s ≫ u) = (k ≫ L.map s) ≫ L.map u :=
    Eq.trans (congrArg (fun z => k ≫ z) (L.map_comp s u))
      (Category.assoc k (L.map s) (L.map u)).symm
  have hTarget : J.map (L.map v) ≫ k' ≫ L.map t = k ≫ L.map (sv ≫ t) :=
    Eq.trans (Category.assoc (J.map (L.map v)) k' (L.map t)).symm
      (Eq.trans (congrArg (fun z => z ≫ L.map t) hn)
        (Eq.trans (Category.assoc k (L.map sv) (L.map t))
          (congrArg (fun z => k ≫ z) (L.map_comp sv t).symm)))
  change s ≫ u = sv ≫ t
  apply L.map_injective
  apply (cancel_epi k).1
  exact Eq.trans hSource (Eq.trans hSquare hTarget)

end DerivedCategory.Plus
