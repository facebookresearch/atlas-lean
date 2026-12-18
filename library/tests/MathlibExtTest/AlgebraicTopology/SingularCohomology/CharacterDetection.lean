/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.CharacterDetection
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import Mathlib.Algebra.Category.Grp.Zero

/-! # Tests for rational-circle cohomology and integral homology -/

open CategoryTheory Limits Opposite AlgebraicTopology Function

noncomputable section

namespace CharacterDetectionTest

private abbrev R := singularIntegralCoefficients.{0}
private abbrev H (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat R n
private abbrev C (n : ℕ) := relativeCharacterCohomology.{0} n
private noncomputable abbrev S := TopCat.sphere.{0} 2
private noncomputable abbrev P := TopPair.incl.obj S

private noncomputable def sphereCoordinate : (H 2).obj P ≃+ ℤ :=
  (((singularHomologyEmptyPairIso AddCommGrpCat R 2).app S).symm ≪≫
    sphereHomologyDiagonalIso R 2 (by decide)).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift

-- A cohomology class on the two-sphere can have any prescribed rational-circle value on its
-- integral fundamental class; on its negative the value changes sign.
example (v : AddCircle (1 : ℚ)) :
    let z := sphereCoordinate.symm 1
    ∃ c, relativeCharacterCohomologyEquiv P 2 c z = v ∧
      relativeCharacterCohomologyEquiv P 2 c (-z) = -v := by
  intro z
  have hz : addOrderOf z = 0 := (sphereCoordinate.symm.addOrderOf_eq 1).trans (addOrderOf_eq_zero
    (fun h => by obtain ⟨n, hn, e⟩ := h.exists_nsmul_eq_zero; simp at e; omega))
  obtain ⟨c, hc⟩ := (exists_relativeCharacterCohomology_value P 2 z v).mpr (by simp [hz])
  exact ⟨c, hc, (map_neg _ _).trans (congrArg Neg.neg hc)⟩

-- This time evaluate an actual cocycle on an actual representative of the fundamental class,
-- not the character on the abstract generator. The value one seventh survives on passage
-- to cohomology and homology.
example :
    let A := (relativeSingularChainFunctor AddCommGrpCat R).obj P
    let B := (HomologicalComplex.homCochainComplexFunctor _ rationalCircleCoefficients).obj (op A)
    ∃ (φ : B.cycles 2) (z : A.cycles 2), sphereCoordinate (A.homologyπ 2 z) = 1 ∧
      ((show A.X 2 ⟶ rationalCircleCoefficients from B.iCycles 2 φ).hom (A.iCycles 2 z)).down =
        ((1 / 7 : ℚ) : AddCircle (1 : ℚ)) := by
  intro A B
  let v : AddCircle (1 : ℚ) := ((1 / 7 : ℚ) : AddCircle (1 : ℚ))
  let a := sphereCoordinate.symm 1
  let χ : CharacterModule ((H 2).obj P) :=
    (zmultiplesHom (AddCircle (1 : ℚ)) v).comp sphereCoordinate.toAddMonoidHom
  let e := relativeCharacterCohomologyEquiv P 2
  obtain ⟨φ, hφ⟩ := (AddCommGrpCat.epi_iff_surjective (B.homologyπ 2)).mp inferInstance (e.symm χ)
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective (A.homologyπ 2)).mp inferInstance a
  have ha : sphereCoordinate (A.homologyπ 2 z) = 1 := hz ▸ sphereCoordinate.apply_symm_apply 1
  refine ⟨φ, z, ha, ?_⟩
  refine (relativeCharacterCohomologyEquiv_cycle P 2 φ z).symm.trans ?_
  change e (B.homologyπ 2 φ) (A.homologyπ 2 z) = v
  rw [hφ, e.apply_symm_apply]
  change sphereCoordinate (A.homologyπ 2 z) • v = v
  rw [ha, one_zsmul]

-- On a class of order six, 1/3 mod ℤ occurs but 1/4 mod ℤ does not, independently of whether
-- the cyclic subgroup is a direct summand of the relative homology group.
example (Q : TopPair.{0}) (n : ℕ) (z : (H n).obj Q) (hz : addOrderOf z = 6) :
    (∃ c, relativeCharacterCohomologyEquiv Q n c z = ((1 / 3 : ℚ) : AddCircle (1 : ℚ))) ∧
    ¬ (∃ c, relativeCharacterCohomologyEquiv Q n c z = ((1 / 4 : ℚ) : AddCircle (1 : ℚ))) := by
  rw [exists_relativeCharacterCohomology_value, exists_relativeCharacterCohomology_value, hz,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  have h₃ := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 3) (by decide)
  have h₄ := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 4) (by decide)
  norm_num at h₃ h₄
  exact ⟨by rw [h₃]; decide, by rw [h₄]; decide⟩

-- Collapsing the sphere to a point and including a point into the sphere give opposite
-- one-sided tests in degree two. In particular neither pullback is an isomorphism.
example (pt : (S : Type)) :
    let T := TopCat.of Unit
    let f : S ⟶ T := TopCat.ofHom (ContinuousMap.const _ ())
    let g : T ⟶ S := TopCat.ofHom (ContinuousMap.const _ pt)
    let i := (C 2).map (TopPair.incl.map f).op
    let j := (C 2).map (TopPair.incl.map g).op
    Injective i ∧ ¬ Surjective i ∧ Surjective j ∧ ¬ Injective j := by
  intro T f g i j
  let Q := TopPair.incl.obj T
  have hzero := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2 R T
    (by decide)
  have hz : IsZero ((H 2).obj Q) := hzero.of_iso
    ((singularHomologyEmptyPairIso AddCommGrpCat R 2).app T).symm
  have : Subsingleton ((H 2).obj Q) := AddCommGrpCat.subsingleton_of_isZero hz
  have : Nontrivial ((H 2).obj P) := sphereCoordinate.toEquiv.nontrivial
  let a := (H 2).map (TopPair.incl.map f)
  let b := (H 2).map (TopPair.incl.map g)
  obtain ⟨hi, hs⟩ := relativeCharacterPullback_criteria (TopPair.incl.map f) 2
  obtain ⟨ki, ks⟩ := relativeCharacterPullback_criteria (TopPair.incl.map g) 2
  have sa : Surjective a := fun x => ⟨0, Subsingleton.elim _ _⟩
  have ib : Injective b := fun _ _ _ => Subsingleton.elim _ _
  have na : ¬ Injective a := fun h => not_subsingleton _ (h.subsingleton)
  have nb : ¬ Surjective b := fun h => not_subsingleton _ (h.subsingleton)
  exact ⟨hi.mpr sa, fun h => na (hs.mp h), ks.mpr ib, fun h => nb (ki.mp h)⟩

-- The relative test must use the subspace. For the inclusion (ℝ,∅) → (ℝ,{0}), even though
-- the ambient map is the identity, the degree-zero pullback is not surjective.
example :
    let X := TopCat.of ℝ
    let Q := TopPair.ofSubset ({0} : Set X)
    ¬ Surjective ((C 0).map (TopPair.j Q).op) := by
  intro X Q
  let Z := TopPair.incl.obj X
  let k : (H 0).obj Z ≅ R := ((singularHomologyEmptyPairIso AddCommGrpCat R 0).app X).symm ≪≫
    asIso (X.singularHomology₀ε R)
  have : Nontrivial ((H 0).obj Z) := k.addCommGroupIsoToAddEquiv.toEquiv.nontrivial
  have : PathConnectedSpace Q.fst := inferInstanceAs (PathConnectedSpace ℝ)
  have hz := isZero_relativeSingularHomologyZero_of_pathConnectedSpace AddCommGrpCat R Q
    ⟨⟨0, rfl⟩⟩
  have : Subsingleton ((H 0).obj Q) := AddCommGrpCat.subsingleton_of_isZero hz
  intro hs
  let j : (H 0).obj Z ⟶ (H 0).obj Q := (H 0).map (TopPair.j Q)
  have hi : Injective j := (relativeCharacterPullback_criteria (TopPair.j Q) 0).2.mp hs
  exact not_subsingleton ((H 0).obj Z) hi.subsingleton

end CharacterDetectionTest
