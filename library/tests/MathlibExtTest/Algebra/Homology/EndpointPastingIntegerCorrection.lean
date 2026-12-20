/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingInterchange
public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingCoefficientHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Integer endpoint pasting with two nonzero correction terms

The zero-differential integer complex carries arrows given by multiplication
by two and three. Both endpoint maps are zero. The original square homotopy
has scalar eleven, the left endpoint homotopy scalar five, and the right
endpoint homotopy scalar seven. Endpoint pasting therefore changes the
shifted-to-unshifted reader to −2·7+11+5·3=12.

The two nonzero correction terms and both arrow factors are detected by
separate inequalities. Dropping either term or either factor changes the
reader value.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex MonoidalCategory
open scoped TensorProduct

namespace MathlibExtTest.EndpointPastingIntegerCorrection

private abbrev Z := ModuleCat.of ℤ ℤ
private def K : ChainComplex (ModuleCat ℤ) ℤ :=
  ChainComplex.of (fun _ => Z) (fun _ => 0) (by intro n; simp)

private lemma K_d (i j : ℤ) : K.d i j = 0 := by
  simp [K, ChainComplex.of.d]

private def scalarMap (r : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (r • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private lemma scalarMap_apply (r x : ℤ) : (scalarMap r).hom x = r * x := by
  change (r • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = r * x
  simp

private lemma scalarMap_one (r : ℤ) : (scalarMap r).hom 1 = r := by
  simp only [scalarMap_apply, mul_one]

private def arrowTwo : K ⟶ K := (2 : ℤ) • 𝟙 K
private def arrowThree : K ⟶ K := (3 : ℤ) • 𝟙 K

private lemma arrowTwo_f (i : ℤ) : arrowTwo.f i = scalarMap 2 := by
  simp only [arrowTwo, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  rfl

private lemma arrowThree_f (i : ℤ) : arrowThree.f i = scalarMap 3 := by
  simp only [arrowThree, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  rfl

private def zeroHomotopy (r : ℤ) : Homotopy (0 : K ⟶ K) 0 where
  hom i j := if (ComplexShape.down ℤ).Rel j i then scalarMap r else 0
  zero _ _ h := if_neg h
  comm i := by
    simp only [HomologicalComplex.zero_f_apply, HomologicalComplex.dNext,
      HomologicalComplex.prevD, AddMonoidHom.mk'_apply, K_d,
      zero_comp, comp_zero, zero_add]

private def squareHomotopy :
    Homotopy (arrowTwo ≫ (0 : K ⟶ K)) ((0 : K ⟶ K) ≫ arrowThree) where
  hom i j := (zeroHomotopy 11).hom i j
  zero _ _ h := (zeroHomotopy 11).zero _ _ h
  comm i := by
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply,
      comp_zero, zero_comp, HomologicalComplex.dNext, HomologicalComplex.prevD,
      AddMonoidHom.mk'_apply, K_d, zero_add]

private abbrev leftHomotopy := zeroHomotopy 5
private abbrev rightHomotopy := zeroHomotopy 7
private abbrev pasted :=
  homotopyCofiber.endpointPastedCofiberMap arrowTwo arrowThree
    squareHomotopy leftHomotopy rightHomotopy
    (homotopyCofiber.integerPredecessorWitness)

private def pastedReader : Z ⟶ Z :=
  homotopyCofiber.inlX arrowTwo 0 1 (by decide) ≫
    pasted.f 1 ≫ homotopyCofiber.sndX arrowThree 1

private lemma pastedReader_formula :
    pastedReader =
      -(scalarMap 2 ≫ scalarMap 7) + scalarMap 11 +
        scalarMap 5 ≫ scalarMap 3 := by
  rw [pastedReader, pasted, homotopyCofiber.inlX_endpointPastedCofiberMap_sndX]
  simp only [arrowTwo_f, arrowThree_f, squareHomotopy, leftHomotopy,
    rightHomotopy, zeroHomotopy, if_pos (show (ComplexShape.down ℤ).Rel 1 0 by decide)]

private lemma pastedReader_value : pastedReader.hom 1 = (12 : ℤ) := by
  rw [pastedReader_formula]
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  simp only [scalarMap_apply]
  norm_num

/-- Both correction terms are present, and the actual reader value is twelve. -/
example : pastedReader.hom 1 = (12 : ℤ) := pastedReader_value

/-- Omitting either endpoint correction changes the reader. -/
example : pastedReader.hom 1 ≠ (11 + 5 * 3 : ℤ) ∧
    pastedReader.hom 1 ≠ (-(2 * 7) + 11 : ℤ) := by
  rw [pastedReader_value]
  norm_num

/-- Omitting either original-arrow factor changes the reader. -/
example : pastedReader.hom 1 ≠ (-7 + 11 + 5 * 3 : ℤ) ∧
    pastedReader.hom 1 ≠ (-(2 * 7) + 11 + 5 : ℤ) := by
  rw [pastedReader_value]
  norm_num

/-- The pasted cofiber map is nonzero despite its zero endpoint maps. -/
example : pasted ≠ 0 := by
  intro h
  have e := pastedReader_value
  rw [pastedReader, h, HomologicalComplex.zero_f_apply, comp_zero, zero_comp,
    ModuleCat.hom_zero, LinearMap.zero_apply] at e
  norm_num at e

/-- The native-derived cofiber homotopy connects the original square map to
the pasted map while retaining the two nonzero endpoint homotopies. -/
example : Homotopy
    (homotopyCofiber.homotopySquareMap arrowTwo arrowThree
      (homotopyCofiber.integerPredecessorWitness) 0 0 squareHomotopy)
    pasted :=
  homotopyCofiber.endpointPastingCofiberHomotopy arrowTwo arrowThree
    squareHomotopy leftHomotopy rightHomotopy

private def arrowFour : K ⟶ K := (4 : ℤ) • 𝟙 K

private lemma arrowFour_f (i : ℤ) : arrowFour.f i = scalarMap 4 := by
  simp only [arrowFour, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  rfl

private def secondSquareHomotopy :
    Homotopy (arrowThree ≫ (0 : K ⟶ K)) ((0 : K ⟶ K) ≫ arrowFour) where
  hom i j := (zeroHomotopy 13).hom i j
  zero _ _ h := (zeroHomotopy 13).zero _ _ h
  comm i := by
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply,
      comp_zero, zero_comp, HomologicalComplex.dNext, HomologicalComplex.prevD,
      AddMonoidHom.mk'_apply, K_d, zero_add]

private abbrev secondLeftHomotopy := zeroHomotopy 17
private abbrev secondRightHomotopy := zeroHomotopy 19

private abbrev secondPasted :=
  homotopyCofiber.endpointPastedCofiberMap arrowThree arrowFour secondSquareHomotopy
    secondLeftHomotopy secondRightHomotopy homotopyCofiber.integerPredecessorWitness

private def secondPastedReader : Z ⟶ Z :=
  homotopyCofiber.inlX arrowThree 0 1 (by decide) ≫
    secondPasted.f 1 ≫ homotopyCofiber.sndX arrowFour 1

private lemma secondPastedReader_value : secondPastedReader.hom 1 = (24 : ℤ) := by
  rw [secondPastedReader, secondPasted,
    homotopyCofiber.inlX_endpointPastedCofiberMap_sndX]
  simp only [arrowThree_f, arrowFour_f, secondSquareHomotopy,
    secondLeftHomotopy, secondRightHomotopy, zeroHomotopy,
    if_pos (show (ComplexShape.down ℤ).Rel 1 0 by decide),
    ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, scalarMap_apply]
  norm_num

/-- The second square independently retains both nonzero endpoint corrections. -/
example : secondPastedReader.hom 1 = (24 : ℤ) := secondPastedReader_value

/-- Omitting a term or a factor in the second square changes its value. -/
example : secondPastedReader.hom 1 ≠ (13 + 17 * 4 : ℤ) ∧
    secondPastedReader.hom 1 ≠ (-3 * 19 + 13 : ℤ) ∧
    secondPastedReader.hom 1 ≠ (-19 + 13 + 17 * 4 : ℤ) ∧
    secondPastedReader.hom 1 ≠ (-3 * 19 + 13 + 17 : ℤ) := by
  rw [secondPastedReader_value]
  norm_num

private abbrev interchange :=
  homotopyCofiber.endpointPastingInterchangeHomotopy arrowTwo arrowThree arrowFour
    squareHomotopy secondSquareHomotopy leftHomotopy rightHomotopy
    secondLeftHomotopy secondRightHomotopy

private def secondaryReader : Z ⟶ Z :=
  homotopyCofiber.inlX arrowTwo (-1) 0 (by decide) ≫
    interchange.hom 0 1 ≫ homotopyCofiber.sndX arrowFour 1

private lemma secondaryReader_formula :
    secondaryReader =
      (-(scalarMap 2 ≫ scalarMap 7) + scalarMap 11 +
        scalarMap 5 ≫ scalarMap 3) ≫ scalarMap 19 -
        scalarMap 5 ≫ scalarMap 13 := by
  rw [secondaryReader, interchange,
    homotopyCofiber.endpointPastingInterchangeHomotopy_inl_snd
      arrowTwo arrowThree arrowFour squareHomotopy secondSquareHomotopy
      leftHomotopy rightHomotopy secondLeftHomotopy secondRightHomotopy 0 1 (by decide),
    homotopyCofiber.endpointPastedHomotopy_hom]
  simp only [arrowTwo_f, arrowThree_f, squareHomotopy, secondSquareHomotopy,
    leftHomotopy, rightHomotopy, secondLeftHomotopy, secondRightHomotopy,
    zeroHomotopy, if_pos (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
    if_pos (show (ComplexShape.down ℤ).Rel 1 0 by decide)]

private lemma secondaryReader_value : secondaryReader.hom 1 = (163 : ℤ) := by
  rw [secondaryReader_formula]
  simp only [ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_neg,
    ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, scalarMap_apply]
  norm_num

/-- Horizontal interchange retains its nonzero secondary integer component. -/
example : secondaryReader.hom 1 = (163 : ℤ) := secondaryReader_value

/-- Dropping either secondary correction changes the actual value. -/
example : secondaryReader.hom 1 ≠ (12 * 19 : ℤ) ∧
    secondaryReader.hom 1 ≠ (-(5 * 13) : ℤ) := by
  rw [secondaryReader_value]
  norm_num

/-- Dropping either outer homotopy factor changes the secondary correction. -/
example : secondaryReader.hom 1 ≠ (12 - 5 * 13 : ℤ) ∧
    secondaryReader.hom 1 ≠ (12 * 19 - 13 : ℤ) := by
  rw [secondaryReader_value]
  norm_num

/-- Reversing either sign of the secondary correction also changes the value. -/
example : secondaryReader.hom 1 ≠ (12 * 19 + 5 * 13 : ℤ) ∧
    secondaryReader.hom 1 ≠ (-(12 * 19) - 5 * 13 : ℤ) := by
  rw [secondaryReader_value]
  norm_num

/-- The specified interchange homotopy has a nonzero component even though
all its endpoint maps arise from zero endpoint maps of the original squares. -/
example : interchange.hom 0 1 ≠ 0 := by
  intro h
  have e := secondaryReader_value
  rw [secondaryReader, h, comp_zero, zero_comp,
    ModuleCat.hom_zero, LinearMap.zero_apply] at e
  norm_num at e

/-- The shifted diagonal of this same nonzero interchange homotopy is zero. -/
example : homotopyCofiber.inlX arrowTwo (-1) 0 (by decide) ≫
    interchange.hom 0 1 ≫ homotopyCofiber.fstX arrowFour 1 0 (by decide) = 0 := by
  exact homotopyCofiber.endpointPastingInterchangeHomotopy_inl_fst
    arrowTwo arrowThree arrowFour squareHomotopy secondSquareHomotopy
    leftHomotopy rightHomotopy secondLeftHomotopy secondRightHomotopy 0 1 (by decide)

/-- Its unshifted diagonal is zero as well; the detected value is the
secondary cross term rather than an endpoint-map contribution. -/
example : homotopyCofiber.inrX arrowTwo 0 ≫
    interchange.hom 0 1 ≫ homotopyCofiber.sndX arrowFour 1 = 0 := by
  exact homotopyCofiber.endpointPastingInterchangeHomotopy_inr_snd
    arrowTwo arrowThree arrowFour squareHomotopy secondSquareHomotopy
    leftHomotopy rightHomotopy secondLeftHomotopy secondRightHomotopy 0 1 (by decide)

private abbrev T := ModuleCat.of ℤ (ZMod 6)
private abbrev tensorH : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight T
private def oneTensor : tensorH.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 6)

private lemma oneTensor_ne_zero : oneTensor ≠ 0 := by
  intro h
  have e := congrArg (TensorProduct.lid ℤ (ZMod 6)) h
  have : (1 : ZMod 6) = 0 := by
    simpa only [oneTensor, TensorProduct.lid_tmul, one_smul, map_zero] using e
  norm_num at this

private lemma scalarMap_zsmul (r : ℤ) : scalarMap r = r • 𝟙 Z := rfl

private lemma tensorH_scalarMap (r : ℤ) :
    tensorH.map (scalarMap r) = r • 𝟙 (tensorH.obj Z) := by
  rw [scalarMap_zsmul, Functor.map_zsmul, tensorH.map_id]

private lemma tensor_six_zero (t : tensorH.obj Z) : (6 : ℤ) • t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      have h : (6 : ℤ) • y = 0 := by norm_num [zsmul_eq_mul]
      rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero]
  | add x y hx hy =>
      rw [smul_add, hx, hy, add_zero]

private lemma tensor_twelve_zero (t : tensorH.obj Z) : (12 : ℤ) • t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      have h : (12 : ℤ) • y = 0 := by norm_num [zsmul_eq_mul]
      rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero]
  | add x y hx hy =>
      rw [smul_add, hx, hy, add_zero]

private lemma tensorH_scalarSix_zero : tensorH.map (scalarMap 6) = 0 := by
  rw [tensorH_scalarMap]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (6 : ℤ) • t = 0
  exact tensor_six_zero t

private lemma tensorH_scalarTwelve_zero : tensorH.map (scalarMap 12) = 0 := by
  rw [tensorH_scalarMap]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (12 : ℤ) • t = 0
  exact tensor_twelve_zero t

private lemma pastedReader_scalar : pastedReader = scalarMap 12 := by
  rw [pastedReader_formula]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, scalarMap_apply]
  ring

private lemma secondaryReader_scalar : secondaryReader = scalarMap 163 := by
  rw [secondaryReader_formula]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_neg,
    ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, scalarMap_apply]
  ring

/-- Tensoring with ℤ/6 kills the first nonzero integer pasting reader. -/
example : tensorH.map pastedReader = 0 := by
  rw [pastedReader_scalar]
  exact tensorH_scalarTwelve_zero

private lemma tensorH_secondaryReader_one :
    TensorProduct.lid ℤ (ZMod 6) ((tensorH.map secondaryReader).hom oneTensor) =
      (1 : ZMod 6) := by
  rw [secondaryReader_scalar, tensorH_scalarMap]
  change TensorProduct.lid ℤ (ZMod 6) ((163 : ℤ) • oneTensor) = (1 : ZMod 6)
  norm_num [oneTensor, map_zsmul, TensorProduct.lid_tmul, zsmul_eq_mul]

/-- The same coefficient functor retains the secondary interchange component. -/
example : TensorProduct.lid ℤ (ZMod 6)
    ((tensorH.map secondaryReader).hom oneTensor) = (1 : ZMod 6) :=
  tensorH_secondaryReader_one

/-- The surviving secondary component is a nonzero morphism after tensoring. -/
example : tensorH.map secondaryReader ≠ 0 := by
  intro h
  have e := tensorH_secondaryReader_one
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e
  norm_num at e

private lemma scalarSix_injective : Function.Injective (scalarMap 6).hom := by
  intro x y h
  rw [scalarMap_apply, scalarMap_apply] at h
  omega

/-- The original scalar-six coefficient map is injective over the integers. -/
example : Function.Injective (scalarMap 6).hom := scalarSix_injective

/-- Tensoring this injective map with ℤ/6 destroys injectivity on an actual
nonzero tensor. This is the concrete nonflat coefficient control. -/
example : ¬ Function.Injective (tensorH.map (scalarMap 6)).hom := by
  intro h
  have e : (tensorH.map (scalarMap 6)).hom oneTensor =
      (tensorH.map (scalarMap 6)).hom 0 := by
    rw [tensorH_scalarSix_zero]
    rfl
  exact oneTensor_ne_zero (h e)

private abbrev tensorCoefficientHomotopy :=
  homotopyCofiber.endpointPastingCoefficientHomotopy tensorH arrowTwo arrowThree
    squareHomotopy leftHomotopy rightHomotopy

/-- The actual coefficient cofiber homotopy retains its shifted negative-five
entry in the native tensor-cofiber coordinates. -/
example :
    homotopyCofiber.inlX
        ((tensorH.mapHomologicalComplex (ComplexShape.down ℤ)).map arrowTwo)
        (-1) 0 (by decide) ≫
      tensorCoefficientHomotopy.hom 0 1 ≫
        homotopyCofiber.fstX
          ((tensorH.mapHomologicalComplex (ComplexShape.down ℤ)).map arrowThree)
          1 0 (by decide) = -tensorH.map (scalarMap 5) := by
  simpa only [tensorCoefficientHomotopy, leftHomotopy, zeroHomotopy,
    if_pos (show (ComplexShape.down ℤ).Rel 0 (-1) by decide)] using
      (homotopyCofiber.endpointPastingCoefficientHomotopy_inl_fst tensorH
        arrowTwo arrowThree squareHomotopy leftHomotopy rightHomotopy 0 1 (by decide))

/-- The same coefficient cofiber homotopy retains its unshifted seven entry;
the generic coefficient construction is instantiated by the nonflat tensor functor. -/
example :
    homotopyCofiber.inrX
        ((tensorH.mapHomologicalComplex (ComplexShape.down ℤ)).map arrowTwo) 0 ≫
      tensorCoefficientHomotopy.hom 0 1 ≫
        homotopyCofiber.sndX
          ((tensorH.mapHomologicalComplex (ComplexShape.down ℤ)).map arrowThree) 1 =
      tensorH.map (scalarMap 7) := by
  simpa only [tensorCoefficientHomotopy, rightHomotopy, zeroHomotopy,
    if_pos (show (ComplexShape.down ℤ).Rel 1 0 by decide)] using
      (homotopyCofiber.endpointPastingCoefficientHomotopy_inr_snd tensorH
        arrowTwo arrowThree squareHomotopy leftHomotopy rightHomotopy 0 1 (by decide))

end MathlibExtTest.EndpointPastingIntegerCorrection
