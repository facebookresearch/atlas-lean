/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung
import MathlibExt.AlgebraicGeometry.PDivisibleCartierDualTower
import MathlibExtTest.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.EtaleTower

/-!
# Frobenius and Verschiebung on the constant Prüfer group over the field of two elements

At level two, relative Frobenius fixes the section labeled `I` under the first projection.
Following it with Verschiebung gives the distinct section labeled `-1`.
-/

noncomputable section

namespace CartierFVTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierGroupMaps
open PDivisibleCartierFrobeniusVerschiebung PDivisibleBaseChangeModels FrobeniusGeometry
open WantedExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
open WantedExt.AlgebraicGeometry.PDivisibleCartierTower
open scoped CategoryTheory.MonObj

private def dataFV := cartierGroupFrobeniusVerschiebung 2 k etaleTower
  (geometricCartierDualTower 2 k etaleTower)

private def fourthRoot : Index 2 := rootsOfUnity.mkOfPowEq Complex.I (by
  change Complex.I ^ (2 * 2) = 1
  rw [pow_mul, Complex.I_sq, neg_one_sq])

private def generator : Over.mk (𝟙 base) ⟶ etaleTower.levels.obj 2 :=
  (points (T := Over.mk (𝟙 base)) (A := Index 2)).symm (LocallyConstant.const _ fourthRoot)

private theorem generator_label (x : base) : points generator x = fourthRoot :=
  congrArg (fun f : LocallyConstant (Over.mk (𝟙 base)).left (Index 2) => f x)
    ((points (T := Over.mk (𝟙 base)) (A := Index 2)).apply_symm_apply _)

example : (generator ≫ dataFV.source.frobenius 2 ≫ dataFV.source.twist.levels.hom.app 2).left ≫
    pullback.fst (etaleTower.levels.obj 2).hom (frobeniusBase 2 (primeFieldBase 2 k)) =
      generator.left := by
  let U := primeFieldBase 2 k
  let X := etaleTower.levels.obj 2
  let hX := isInCharacteristic_of_over ((Over.map U.hom).obj X)
  let hS := isInCharacteristic_of_over (Over.mk (𝟙 base)) (p := 2)
  have hf : absoluteFrobenius base 2 hS = 𝟙 base := by
    rw [MathlibExt.CartierFV.affine_absolute (R := k), ZMod.frobenius_zmod]
    exact Spec.map_id _
  have hn := absoluteFrobenius_naturality 2 hS hX generator.left
  let q := pullback.fst X.hom (frobeniusBase 2 U)
  refine (congrArg (fun z : X ⟶ frobeniusLevel 2 U etaleTower 2 => (generator ≫ z).left ≫ q)
    (dataFV.source.frobenius_source 2)).trans ?_
  change (generator.left ≫ ((relativeFrobenius 2 U etaleTower 2).left)) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg (generator.left ≫ ·) (relativeNat_fst 2 U X)).trans
    (hn.symm.trans ((congrArg (· ≫ generator.left) hf).trans (Category.id_comp _))))

example (x : base) :
    ((points (generator ≫ dataFV.source.frobenius 2 ≫ dataFV.source.verschiebung 2) x).val : ℂ) =
      -1 := by
  have hc := (congrArg (generator ≫ ·) (dataFV.source.first_product 2)).trans
    (PDivisibleGeometricTateModels.multiplication_point base (etaleTower.levels.obj 2)
      2 _ generator)
  refine (congrArg (fun z : Over.mk (𝟙 base) ⟶ level (Index 2) =>
    ((points z x).val : ℂ)) hc).trans ?_
  have q := congrArg (fun f : LocallyConstant (Over.mk (𝟙 base)).left (Index 2) => f x)
    (map_pow (labels (A := Index 2) (Over.mk (𝟙 base))) generator 2)
  change points (generator ^ 2) x = points generator x ^ 2 at q
  exact (congrArg (fun z : Index 2 => (z.val : ℂ))
    (q.trans (congrArg (· ^ 2) (generator_label x)))).trans Complex.I_sq

end CartierFVTest
