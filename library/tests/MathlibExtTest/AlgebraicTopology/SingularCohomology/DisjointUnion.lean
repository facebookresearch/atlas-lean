/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.DisjointUnion
import MathlibExt.Algebra.Homology.ChainComplex.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Data.ZMod.Basic

/-! # Tests for the full product and the restriction coordinates -/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Opposite HomologicalComplex

private abbrev F (G : AddCommGrpCat.{0}) (n : ℕ) :=
  homCochainComplexFunctor AddCommGrpCat G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
private abbrev K : TopPair.{0} ⥤ ChainComplex AddCommGrpCat.{0} ℕ :=
  relativeSingularChainFunctor.{0} AddCommGrpCat.{0} singularIntegralCoefficients.{0}

-- An explicit nonzero degree-zero class of a point, represented by its augmentation cochain.
private theorem point_nonzero :
    ∃ c : (F singularIntegralCoefficients 0).obj
      (op (singularIntegralChainFunctor.obj (TopCat.of Unit))), c ≠ 0 := by
  let X := TopCat.of Unit
  let R := singularIntegralCoefficients.{0}
  let T := singularIntegralChainFunctor.obj X
  let L := (homCochainComplexFunctor AddCommGrpCat R).obj (op T)
  let φ : T.X 0 ⟶ R := T.homologyZeroClass ≫ X.singularHomology₀ε R
  have hφ : T.d 1 0 ≫ φ = 0 :=
    (T.d_comp_homologyZeroClass_assoc (X.singularHomology₀ε R)).trans zero_comp
  let e := L.isoHomologyπ₀.symm ≪≫ L.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (L.sc' 0 0 1).abCyclesIso
  let z : (L.sc' 0 0 1).g.hom.ker := ⟨φ, hφ⟩
  refine ⟨e.inv z, fun h => ?_⟩
  have hz : z = 0 := (e.addCommGroupIsoToAddEquiv.symm.injective) (h.trans (map_zero _).symm)
  have hq : Epi T.homologyZeroClass := Cofork.IsColimit.epi T.homologyZeroCoforkIsColimit
  have hε : IsIso (X.singularHomology₀ε R) :=
    inferInstanceAs (IsIso ((TopCat.of Unit).singularHomology₀ε R))
  have he : Epi φ := @epi_comp AddCommGrpCat _ _ _ _ T.homologyZeroClass hq
    (X.singularHomology₀ε R) (IsIso.epi_of_iso (X.singularHomology₀ε R))
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective φ).mp he (ULift.up (1 : ℤ))
  have hh : φ = 0 := congrArg Subtype.val hz
  have : (0 : ℤ) = 1 := congrArg ULift.down ((ConcreteCategory.congr_hom hh x).symm.trans hx)
  exact zero_ne_one this

-- A class on a countable disjoint union can restrict nontrivially to every component.
example :
    let X := fun _ : ℕ => TopCat.of Unit
    let H := singularIntegralChainFunctor.op ⋙ F singularIntegralCoefficients 0
    ∃ c : H.obj (op (TopCat.of (Σ j, X j))), ∀ j, H.map (TopCat.sigmaι X j).op c ≠ 0 := by
  intro X H
  obtain ⟨a, ha⟩ := point_nonzero
  let e := singularCohomologyDisjointUnionIso singularIntegralCoefficients X 0
  let v : ∀ j, H.obj (op (X j)) := fun _ => a
  refine ⟨e.inv v, fun j => ?_⟩
  have h : e.hom (e.inv v) = v := ConcreteCategory.congr_hom e.inv_hom_id v
  exact fun hz => ha ((congrFun h j).symm.trans
    ((singularCohomologyDisjointUnionIso_apply _ X 0 _ j).trans hz))

-- Even for an empty family of pairs, the product formula gives a zero group.
example (G : AddCommGrpCat.{0}) (n : ℕ) (P : Empty → TopPair.{0}) :
    IsZero ((F G n).obj (op (K.obj (TopPair.sigma.{0, 0} P)))) := by
  apply IsZero.of_iso _ (relativeCohomologyDisjointUnionIso G P n)
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro _
  exact funext fun i => i.elim

-- Cochain maps, not just cohomology classes, can be specified independently on the summands.
example (P : ℕ → TopPair.{0}) (G : AddCommGrpCat.{0}) (T : CochainComplex AddCommGrpCat.{0} ℕ)
    (f : ∀ j, T ⟶ (homCochainComplexFunctor _ G).obj (op (K.obj (P j)))) (j : ℕ) :
    Fan.IsLimit.lift (relativeCochainDisjointUnionIsProduct G P) f ≫
        (homCochainComplexFunctor _ G).map (K.map (TopPair.sigmaι P j)).op = f j :=
  Fan.IsLimit.fac (relativeCochainDisjointUnionIsProduct G P) f j

-- Folding two copies onto one repeats the same torsion-coefficient class in both coordinates.
example (P : TopPair.{0}) (n : ℕ) :
    let G := AddCommGrpCat.of (ZMod 3)
    let H := K.op ⋙ F G n
    let B := fun _ : Bool => P
    let U := fun _ : Unit => P
    let fold := Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit B)
      (fun _ => (𝟙 P) ≫ TopPair.sigmaι U ())
    ∀ a : H.obj (op (TopPair.sigma U)), ∀ b : Bool,
      (relativeCohomologyDisjointUnionIso G B n).hom (H.map fold.op a) b =
        (relativeCohomologyDisjointUnionIso G U n).hom a () := by
  intro G H B U fold a b
  have h := relativeCohomologyDisjointUnionIso_pullback G B U (fun _ => ()) (fun _ => 𝟙 P) n a b
  exact h.trans (ConcreteCategory.congr_hom (H.map_id (op P)) _)
