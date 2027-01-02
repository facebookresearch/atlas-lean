/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.QuaternionPower.Multiply
import Mathlib.Tactic

/-!
# The degree of an integer power of a unit quaternion
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits Metric
open scoped Quaternion
namespace AlgebraicTopology.QuaternionPower
local macro "S" : term => `(TopCat.sphere.{0} 3)
local notation "U" => sphere (0 : ℍ) 1

private def reducedInt (R : AddCommGrpCat.{0}) :
    reducedSingularHomologyFunctor AddCommGrpCat R 3 ≅ topH R 3 :=
  reducedSingularHomologyFunctorIso AddCommGrpCat R 3 (by decide) ≪≫
    (singularHomologyNatToIntIso AddCommGrpCat R 3).symm

private lemma reduced_action (R : AddCommGrpCat.{0}) (k : ℤ) :
    (reducedSingularHomologyFunctor AddCommGrpCat R 3).map (power k) = k • 𝟙 _ := by
  let e := reducedInt R
  apply (cancel_mono (e.hom.app S)).mp
  rw [e.hom.naturality, power_action, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

abbrev unitPower (k : ℤ) : TopCat.of U ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun q => q^k, continuous_id.zpow k⟩

/-- **The integer power map of unit quaternions has degree $k$ on the three-sphere.**
For any integer $k$, identify the standard three-sphere with the unit real quaternions by any
homeomorphism. The map $q\mapsto q^k$ acts on top reduced homology by multiplication by $k$.
For integral coefficients it sends the oriented generator to $k$ times that generator.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 10(b), printed pp. 291–292, for quaternionic power degree. The cases $k\le0$,
the coefficient endomorphism and independence of the chosen homeomorphism are derived here. -/
theorem degree (R : AddCommGrpCat.{0}) (e : S ≃ₜ U) (k : ℤ) :
    let c := TopCat.isoOfHomeo e
    reducedSphereDegreeEndomorphism R 3 (c.hom ≫ unitPower k ≫ c.inv) = k • 𝟙 R := by
  intro c
  let F := reducedSingularHomologyFunctor AddCommGrpCat R 3
  let b : S ≅ TopCat.of U := TopCat.isoOfHomeo chart
  let v := c ≪≫ b.symm
  have hw : c.hom ≫ unitPower k ≫ c.inv = v.hom ≫ power k ≫ v.inv := by
    apply TopCat.hom_ext; ext x; change e.symm ((e x)^k) =
      e.symm (chart (chart.symm (chart (chart.symm (e x)) ^ k)))
    simp
  rw [hw]; unfold reducedSphereDegreeEndomorphism
  let t := reducedSphereHomologyIso R 3
  change t.inv ≫ F.map (_ ≫ _ ≫ _) ≫ t.hom = _
  rw [F.map_comp, F.map_comp, reduced_action]
  change t.inv ≫ (F.map v.hom ≫ (k • 𝟙 (F.obj S)) ≫ F.map v.inv) ≫ t.hom = _
  rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, ← F.map_comp,
    v.hom_inv_id, F.map_id, Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul,
    t.inv_hom_id]

lemma not_null (k : ℤ) (hk : k ≠ 0) (y : S) : ¬ Nonempty (TopCat.Homotopy (power k)
    (TopCat.ofHom (ContinuousMap.const S y))) := by
  rintro ⟨h⟩; let Z := AddCommGrpCat.of ℤ
  let u : TopCat.of PUnit ⟶ S := TopCat.ofHom (ContinuousMap.const _ y)
  have hp : power k =
      (TopCat.isoOfHomeo chart).hom ≫ unitPower k ≫ (TopCat.isoOfHomeo chart).inv := rfl
  have hz := reducedSphereDegreeEndomorphism_eq_zero_of_factorization Z 3
    (TopCat.isTerminalPUnit.from S) u (f := TopCat.ofHom (ContinuousMap.const S y)) rfl
    (isZero_reducedSingularHomology_punit AddCommGrpCat Z 3)
  have eq := (reducedSphereDegreeEndomorphism_eq_of_homotopy Z 3 h).trans hz
  rw [hp, degree] at eq
  exact hk (by simpa using ConcreteCategory.congr_hom eq (1 : ℤ))

end AlgebraicTopology.QuaternionPower
