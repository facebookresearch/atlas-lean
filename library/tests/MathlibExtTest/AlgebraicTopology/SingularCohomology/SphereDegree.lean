/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.SphereDegree
import Mathlib.Data.ZMod.Basic

/-! # Tests of degree on ordinary cohomology, including the zero-dimensional exception -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology SphereCohomology Opposite
namespace SphereCohomologyTest

-- A nonzero class of order three on S² is killed by the constant map.
example (p : TopCat.sphere.{0} 2) :
    let G := AddCommGrpCat.of (ZMod 6)
    let a := (coordinate G 2 (by decide)).inv (2 : ZMod 6)
    a ≠ 0 ∧ (3 : ℤ) • a = 0 ∧
      (singularCohomologyFunctor G 2).map (TopCat.const (X := TopCat.sphere.{0} 2) p).op a = 0 := by
  intro G a
  let e := coordinate G 2 (by decide)
  have ea : e.hom a = (2 : ZMod 6) := e.inv_hom_id_apply _
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h, map_zero] at ea; exact (by decide : (0 : ZMod 6) ≠ 2) ea
  · apply e.addCommGroupIsoToAddEquiv.injective
    change e.hom ((3 : ℤ) • a) = e.hom 0
    rw [map_zsmul, map_zero, ea]; exact (by decide : (3 : ℤ) • (2 : ZMod 6) = 0)
  · let U := TopCat.of PUnit.{1}
    have h := reducedSphereDegreeEndomorphism_eq_zero_of_factorization (AddCommGrpCat.of ℤ) 2
      (TopCat.isTerminalPUnit.from (TopCat.sphere 2)) (TopCat.const (X := U) p)
      (f := TopCat.const p) rfl (isZero_reducedSingularHomology_punit _ _ _)
    rw [pullback_eq_degree_smul G 2 (by decide), h]; exact zero_smul _ _

-- Degree is signed, and the coefficient group need not be free or a field.
example (f : TopCat.sphere.{0} 1 ⟶ TopCat.sphere 1)
    (h : reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 1 f 1 = -2) :
    let G := AddCommGrpCat.of (ZMod 7)
    let e := coordinate G 1 one_ne_zero
    e.hom ((singularCohomologyFunctor G 1).map f.op (e.inv 3)) = 1 := by
  intro G e
  rw [pullback_eq_degree_smul G 1 one_ne_zero, h, map_zsmul, Iso.inv_hom_id_apply]
  exact (by decide : (-2 : ℤ) • (3 : ZMod 7) = 1)

-- The antipodal swap has homological degree -1 on S⁰. On ordinary H⁰ it interchanges
-- the two independent coordinate projections; it is NOT minus the identity.
private def component (side : Bool) :
    (singularCohomologyFunctor singularIntegralCoefficients 0).obj (op (TopCat.sphere.{0} 0)) :=
  let Z := singularIntegralCoefficients.{0}
  (evaluation Z 0 0).inv ((sphereZeroH0Iso Z).hom ≫
    (if side then biprod.fst else biprod.snd : Z ⊞ Z ⟶ Z))

private lemma swap (side : Bool) :
    (singularCohomologyFunctor singularIntegralCoefficients 0).map (sphereAntipodalMap.{0} 0).op
      (component side) = component (!side) := by
  let Z := singularIntegralCoefficients.{0}
  let e := evaluation Z 0 0
  let h := sphereZeroH0Iso Z
  let proj (v : Bool) : Z ⊞ Z ⟶ Z := if v then biprod.fst else biprod.snd
  have ev (v : Bool) : e.hom (component v) = h.hom ≫ proj v := e.inv_hom_id_apply _
  have exch : (singularIntegralHomologyFunctor 0).map (sphereAntipodalMap 0) ≫ h.hom ≫ proj side =
      h.hom ≫ proj (!side) := by
    rw [sphereZeroH0Iso_hom_comp_braiding_assoc]
    cases side
    · exact congrArg (fun k : Z ⊞ Z ⟶ Z => h.hom ≫ k) (biprod.lift_snd biprod.snd biprod.fst)
    · exact congrArg (fun k : Z ⊞ Z ⟶ Z => h.hom ≫ k) (biprod.lift_fst biprod.snd biprod.fst)
  apply e.addCommGroupIsoToAddEquiv.injective
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro b
  change (evaluation Z 0 0).hom (_ ) b = (evaluation Z 0 0).hom (component (!side)) b
  rw [evaluation_pullback]; change (e.hom (component side)) _ = (e.hom (component (!side))) b
  rw [ev, ev]; exact ConcreteCategory.congr_hom exch b

example : reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 0 (sphereAntipodalMap 0) 1 = -1 ∧
    (singularCohomologyFunctor singularIntegralCoefficients 0).map (sphereAntipodalMap.{0} 0).op
      (component true) ≠ -component true := by
  constructor
  · exact ConcreteCategory.congr_hom
      (sphereZeroReducedH0Iso_inv_comp_reducedAntipodal_comp_hom (C := AddCommGrpCat.{0})
        (AddCommGrpCat.of ℤ)) 1
  · rw [swap]; intro eq
    let Z := singularIntegralCoefficients.{0}
    let e := evaluation Z 0 0
    let h := sphereZeroH0Iso Z
    have h' := congrArg (fun a => e.hom a) eq
    change e.hom (e.inv (h.hom ≫ biprod.snd)) = e.hom (-e.inv (h.hom ≫ biprod.fst)) at h'
    rw [map_neg, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h'
    have eqv := congrArg (fun k => (biprod.inr : Z ⟶ Z ⊞ Z) ≫ h.inv ≫ k) h'
    simp only [Iso.inv_hom_id_assoc, Preadditive.comp_neg, biprod.inr_snd, biprod.inr_fst,
      neg_zero] at eqv
    have impossible := ConcreteCategory.congr_hom eqv (ULift.up (1 : ℤ))
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg ULift.down impossible)

end SphereCohomologyTest
