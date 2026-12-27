/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.RetractPair
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Data.ZMod.Basic

/-! # Tests for splittings of retract pairs -/

open AlgebraicTopology CategoryTheory Limits HomologicalComplex
open scoped Simplicial

private def slice (A : TopCat.{0}) : TopPair.{0} :=
  TopPair.of (TopCat.ofHom ⟨fun x : A => (x, false), continuous_id.prodMk continuous_const⟩)
    (isEmbedding_prodMkLeft false)

private def proj (A : TopCat.{0}) : (slice A).fst ⟶ (slice A).snd :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def flipRetraction : (slice (TopCat.of Bool)).fst ⟶ (slice (TopCat.of Bool)).snd :=
  TopCat.ofHom ⟨fun x : Bool × Bool => if x.2 then !x.1 else x.1, continuous_of_discreteTopology⟩

-- Two retractions of the same four-point pair give genuinely different decompositions over ℤ/5.
example :
    let A := TopCat.of Bool
    let P := slice A
    let G := AddCommGrpCat.of (ZMod 5)
    let h₁ : TopCat.Homotopy (P.map ≫ proj A) (𝟙 P.snd) := TopCat.Homotopy.refl (𝟙 P.snd)
    let h₂ : TopCat.Homotopy (P.map ≫ flipRetraction) (𝟙 P.snd) := TopCat.Homotopy.refl (𝟙 P.snd)
    (retractPairHomologyIso G P (proj A) h₁ 0).hom ≠
      (retractPairHomologyIso G P flipRetraction h₂ 0).hom := by
  intro A P G h₁ h₂ eq
  let H := (singularHomologyFunctor AddCommGrpCat 0).obj G
  have w : H.map (proj A) = H.map flipRetraction :=
    (retractPairHomologyIso_hom_fst G P _ h₁ 0).symm.trans
      ((congrArg (· ≫ biprod.fst) eq).trans (retractPairHomologyIso_hom_fst G P _ h₂ 0))
  let z := pointHomologyClass G P.fst (false, true)
  have pts : pointHomologyClass G A false = pointHomologyClass G A true :=
    (pointHomologyClass_naturality G _ _ (proj A) (false, true)).symm.trans
      ((congrArg (z ≫ ·) w).trans
        (pointHomologyClass_naturality G _ _ flipRetraction (false, true)))
  let pick : ZerothHomotopy A → Bool := ZerothHomotopy.lift id (fun _ _ p => by
    simpa only [id_eq, p.source, p.target] using
      TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1)
  let legs (q : ZerothHomotopy A) : G ⟶ G := if pick q then 𝟙 G else 0
  let t := (A.singularHomology₀Iso G).hom ≫ Sigma.desc legs
  have detect (x : A) : pointHomologyClass G A x ≫ t = legs (.mk x) := by
    simp only [pointHomologyClass, t, Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  have bad : (0 : G ⟶ G) = 𝟙 G := (detect false).symm.trans
    ((congrArg (· ≫ t) pts).trans (detect true))
  have impossible : (0 : ZMod 5) = 1 := ConcreteCategory.congr_hom bad (1 : ZMod 5)
  exact (by decide : (0 : ZMod 5) ≠ 1) impossible

-- Lifting the relative coordinate of a point not on the slice subtracts the retracted point.
example (A : TopCat.{0}) (x : A) (G : AddCommGrpCat.{0}) :
    let P := slice A
    let h : TopCat.Homotopy (P.map ≫ proj A) (𝟙 P.snd) := TopCat.Homotopy.refl (𝟙 P.snd)
    let z := pointHomologyClass G P.fst (x, true)
    z ≫ singularHomologyPairQuotientMap _ G P 0 ≫ biprod.inr ≫
      (retractPairHomologyIso G P (proj A) h 0).inv =
        z - pointHomologyClass G P.fst (x, false) := by
  intro P h z
  rw [retractPairHomologyIso_relativePart, Preadditive.comp_sub, Category.comp_id]
  congr 1
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pointHomologyClass_naturality G _ _ (proj A) (x, true))).trans
      (pointHomologyClass_naturality G _ _ P.map x))

-- At chain level the section lifts a relative two-simplex by subtracting its retracted simplex.
example (G : AddCommGrpCat.{0}) (P : TopPair.{0}) (r : P.fst ⟶ P.snd)
    (hr : P.map ≫ r = 𝟙 P.snd) (σ : (TopCat.toSSet.obj P.fst) _⦋2⦌) :
    let X := TopCat.toSSet.obj P.fst
    let s := (singularPairChainSplittingOfRetraction G P r hr).s
    X.ιChainComplex (R := G) σ ≫ (relativeSingularChainQuotient _ G P).f 2 ≫ s.f 2 =
      X.ιChainComplex σ - X.ιChainComplex ((TopCat.toSSet.map (r ≫ P.map)).app _ σ) := by
  intro X s
  let S := (singularPairShortComplexFunctor _ G).obj P
  let t := singularPairChainSplittingOfRetraction G P r hr
  let K := (singularChainComplexFunctor AddCommGrpCat).obj G
  have h : S.g.f 2 ≫ s.f 2 = 𝟙 _ - (K.map (r ≫ P.map)).f 2 := by
    have e := congrArg (fun f : S.X₂ ⟶ S.X₂ => f.f 2) t.g_s
    rw [K.map_comp]
    exact e
  have w := congrArg (X.ιChainComplex (R := G) σ ≫ ·) h
  let ι : G ⟶ (K.obj P.fst).X 2 := X.ιChainComplex (R := G) σ
  exact w.trans ((Preadditive.comp_sub ι (𝟙 _) ((K.map (r ≫ P.map)).f 2)).trans
    (congrArg₂ (· - ·) (Category.comp_id ι)
      (SSet.ι_chainComplexMap_f X X (TopCat.toSSet.map (r ≫ P.map)) G σ)))

-- The constant map from two real lines to the bottom line is only a left inverse up to homotopy.
example (G : AddCommGrpCat.{0}) (n : ℕ) :
    let P := slice (TopCat.of ℝ)
    let r : P.fst ⟶ P.snd := TopCat.ofHom (ContinuousMap.const (ℝ × Bool) (0 : ℝ))
    P.map ≫ r ≠ 𝟙 P.snd ∧ (relativeSingularBoundary _ G n).app P = 0 := by
  intro P r
  have path : (ContinuousMap.const ℝ (0 : ℝ)).Homotopy (ContinuousMap.id ℝ) :=
    { toFun := fun z => (z.1 : ℝ) * z.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => zero_mul x
      map_one_left := fun x => one_mul x }
  have h : TopCat.Homotopy (P.map ≫ r) (𝟙 P.snd) := path
  refine ⟨fun eq => ?_, relativeSingularBoundary_eq_zero_of_homotopyRetraction G P r h n⟩
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (ConcreteCategory.congr_hom eq (1 : ℝ))
