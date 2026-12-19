/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionMonoid
import MathlibExt.Algebra.Homology.TwistingMaurerCartanLaws
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

/-!
# Convolution on independent constant coefficient families

The native limit of three unit monoids supplies a coefficient algebra. Its
ordinary limiting cone forms the cochains (1,2,3), (2,1,1) and (1,1,2) before
convolution or coefficient transport. The source is the canonical unit coalgebra.

Bilinearity, units and associativity compute nonzero convolution coordinates;
the integer unit -1 reverses their sign. Two coefficient transpositions act in
different orders on the same nonzero product, giving coordinates 2 and 3.
The constant model also consumes the proved zero Maurer–Cartan equation and its
identity and composition laws. Its zero cochain is separate from the nonzero
primitive Maurer–Cartan model in the reduced twisting-Hom client.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex

namespace MathlibExtTest.TwistingConvolutionFunctorial

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by
  intros
  infer_instance

local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by
  intros
  infer_instance

local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intros
  infer_instance

local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intros
  infer_instance

local instance : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by
  intros
  infer_instance

private instance instUnitComonObjForConvolutionClient : ComonObj I := ComonObj.instTensorUnit H

private abbrev diagram : Discrete (Fin 3) ⥤ Mon H :=
  Discrete.functor (fun _ => Mon.mk I)

private abbrev underlying : Discrete (Fin 3) ⥤ H := diagram ⋙ Mon.forget H
private abbrev ordinaryCone : Cone underlying := limit.cone underlying
private abbrev ordinaryIsLimit : IsLimit ordinaryCone := limit.isLimit underlying
private abbrev monoidCone : Cone diagram :=
  Mon.limitCone diagram ordinaryCone ordinaryIsLimit
private abbrev monoidIsLimit : IsLimit monoidCone :=
  Mon.limitConeIsLimit diagram ordinaryCone ordinaryIsLimit
private abbrev algebra : Mon H := monoidCone.pt
private abbrev A : H := algebra.X

private instance : MonObj A := algebra.mon

private abbrev projectionMon (i : Fin 3) : algebra ⟶ Mon.mk I :=
  monoidCone.π.app ⟨i⟩
private abbrev projectionHom (i : Fin 3) : A ⟶ I := (projectionMon i).hom
private instance (i : Fin 3) : IsMonHom (projectionHom i) :=
  (projectionMon i).isMonHom_hom

private def valueCone (v : Fin 3 → ℤ) : Cone underlying where
  pt := I
  π := Discrete.natTrans (fun j => (v j.as) • (𝟙 I))

private def valueHom (v : Fin 3 → ℤ) : I ⟶ A :=
  limit.lift underlying (valueCone v)

private lemma valueHom_projection (v : Fin 3 → ℤ) (i : Fin 3) :
    valueHom v ≫ projectionHom i = (v i) • 𝟙 I := by
  change limit.lift underlying (valueCone v) ≫ limit.π underlying ⟨i⟩ = _
  exact limit.lift_π (valueCone v) ⟨i⟩

private abbrev valueCochain (v : Fin 3 → ℤ) : HomComplex.Cochain I A 0 :=
  HomComplex.Cochain.ofHom (valueHom v)

private def firstWeights (i : Fin 3) : ℤ := (i.val : ℤ) + 1
private def secondWeights (i : Fin 3) : ℤ := if i = 0 then 2 else 1
private def thirdWeights (i : Fin 3) : ℤ := if i = 2 then 2 else 1
private abbrev f := valueCochain firstWeights
private abbrev g := valueCochain secondWeights
private abbrev h := valueCochain thirdWeights

private abbrev unitCoordinate : I.X 0 ≅ ModuleCat.of ℤ ℤ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)

private def scalarProbe : HomComplex.Cochain I I 0 →+ ℤ where
  toFun z := unitCoordinate.hom.hom
    ((z.v 0 0 (add_zero 0)).hom (unitCoordinate.inv.hom (1 : ℤ)))
  map_zero' := by
    simp only [HomComplex.Cochain.zero_v, ModuleCat.hom_zero,
      LinearMap.zero_apply, map_zero]
  map_add' := by
    intro z z'
    simp only [HomComplex.Cochain.add_v, ModuleCat.hom_add,
      LinearMap.add_apply, map_add]

private def projection (i : Fin 3) :
    HomComplex.Cochain I A 0 →+ HomComplex.Cochain I I 0 where
  toFun z := z.comp (HomComplex.Cochain.ofHom (projectionHom i)) (add_zero 0)
  map_zero' := HomComplex.Cochain.zero_comp _ _
  map_add' z z' := HomComplex.Cochain.add_comp _ _ _ _

private abbrev measure (i : Fin 3) : HomComplex.Cochain I A 0 →+ ℤ :=
  scalarProbe.comp (projection i)

private abbrev scalarUnit : HomComplex.Cochain I I 0 :=
  CochainComplex.convOne (R := ℤ) (C := I) (A := I)

private lemma scalarUnit_eq : scalarUnit = HomComplex.Cochain.ofHom (𝟙 I) := by
  change (HomComplex.Cochain.ofHom (𝟙 I)).comp
    (HomComplex.Cochain.ofHom (𝟙 I)) (zero_add 0) = _
  exact HomComplex.Cochain.id_comp _

private lemma scalarProbe_unit : scalarProbe scalarUnit = 1 := by
  rw [scalarUnit_eq]
  change unitCoordinate.hom.hom (unitCoordinate.inv.hom (1 : ℤ)) = 1
  exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)

private lemma projection_value (v : Fin 3 → ℤ) (i : Fin 3) :
    projection i (valueCochain v) = (v i) • scalarUnit := by
  change (HomComplex.Cochain.ofHom (valueHom v)).comp
    (HomComplex.Cochain.ofHom (projectionHom i)) (add_zero 0) = _
  rw [← HomComplex.Cochain.ofHom_comp, valueHom_projection,
    HomComplex.Cochain.ofHom_smul, scalarUnit_eq]

private lemma scalarProbe_smul (n : ℤ) (z : HomComplex.Cochain I I 0) :
    scalarProbe (n • z) = n • scalarProbe z := by
  simpa using map_intCast_smul scalarProbe ℤ ℤ n z

private lemma measure_value (v : Fin 3 → ℤ) (i : Fin 3) :
    measure i (valueCochain v) = v i := by
  change scalarProbe (projection i (valueCochain v)) = _
  rw [projection_value, scalarProbe_smul, scalarProbe_unit]
  simp

private abbrev product {B : H} [MonObj B]
    (z z' : HomComplex.Cochain I B 0) : HomComplex.Cochain I B 0 :=
  cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ))) (conv z z')

private lemma cochain_cast_trans {K L : H} {a b c : ℤ} (hab : a = b) (hbc : b = c)
    (z : HomComplex.Cochain K L a) :
    cast (congrArg (HomComplex.Cochain K L) hbc)
        (cast (congrArg (HomComplex.Cochain K L) hab) z) =
      cast (congrArg (HomComplex.Cochain K L) (hab.trans hbc)) z := by
  cases hab
  cases hbc
  rfl

private lemma cochain_cast_units_smul {K L : H} {a b : ℤ} (hab : a = b)
    (u : ℤˣ) (z : HomComplex.Cochain K L a) :
    cast (congrArg (HomComplex.Cochain K L) hab) (u • z) =
      u • cast (congrArg (HomComplex.Cochain K L) hab) z := by
  cases hab
  rfl

private lemma cochain_cast_postcomp {K L N : H} {a b : ℤ} (hab : a = b)
    (z : HomComplex.Cochain K L a) (φ : L ⟶ N) :
    (cast (congrArg (HomComplex.Cochain K L) hab) z).comp
        (HomComplex.Cochain.ofHom φ) (add_zero b) =
      cast (congrArg (HomComplex.Cochain K N) hab)
        (z.comp (HomComplex.Cochain.ofHom φ) (add_zero a)) := by
  cases hab
  rfl

private lemma cochain_cast_conv_left {B : H} [MonObj B] {a a' b : ℤ} (ha : a = a')
    (z : HomComplex.Cochain I B a) (z' : HomComplex.Cochain I B b) :
    conv (cast (congrArg (HomComplex.Cochain I B) ha) z) z' =
      cast (congrArg (HomComplex.Cochain I B) (congrArg (fun n : ℤ => n + b) ha))
        (conv z z') := by
  cases ha
  rfl

private lemma cochain_cast_conv_right {B : H} [MonObj B] {a b b' : ℤ} (hb : b = b')
    (z : HomComplex.Cochain I B a) (z' : HomComplex.Cochain I B b) :
    conv z (cast (congrArg (HomComplex.Cochain I B) hb) z') =
      cast (congrArg (HomComplex.Cochain I B) (congrArg (fun n : ℤ => a + n) hb))
        (conv z z') := by
  cases hb
  rfl

private def productLeft {B : H} [MonObj B] (z' : HomComplex.Cochain I B 0) :
    HomComplex.Cochain I B 0 →+ HomComplex.Cochain I B 0 where
  toFun z := product z z'
  map_zero' := by
    change cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ)))
      (conv (0 : HomComplex.Cochain I B 0) z') = 0
    rw [CochainComplex.conv_zero_left]
    rfl
  map_add' z₁ z₂ := by
    change cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ)))
      (conv (z₁ + z₂) z') = product z₁ z' + product z₂ z'
    rw [CochainComplex.conv_add_left]
    rfl

private def productRight {B : H} [MonObj B] (z : HomComplex.Cochain I B 0) :
    HomComplex.Cochain I B 0 →+ HomComplex.Cochain I B 0 where
  toFun z' := product z z'
  map_zero' := by
    change cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ)))
      (conv z (0 : HomComplex.Cochain I B 0)) = 0
    rw [CochainComplex.conv_zero_right]
    rfl
  map_add' z₁ z₂ := by
    change cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ)))
      (conv z (z₁ + z₂)) = product z z₁ + product z z₂
    rw [CochainComplex.conv_add_right]
    rfl

private lemma product_smul_left {B : H} [MonObj B] (n : ℤ)
    (z z' : HomComplex.Cochain I B 0) : product (n • z) z' = n • product z z' := by
  change (productLeft z') (n • z) = n • (productLeft z') z
  exact map_intCast_smul (productLeft z') ℤ ℤ n z

private lemma product_smul_right {B : H} [MonObj B] (n : ℤ)
    (z z' : HomComplex.Cochain I B 0) : product z (n • z') = n • product z z' := by
  change (productRight z) (n • z') = n • (productRight z) z'
  exact map_intCast_smul (productRight z) ℤ ℤ n z'

private lemma product_units : product scalarUnit scalarUnit = scalarUnit :=
  CochainComplex.conv_one_left scalarUnit

private lemma product_scalar_units (n m : ℤ) :
    product (n • scalarUnit) (m • scalarUnit) = (n * m) • scalarUnit := by
  rw [product_smul_left, product_smul_right, product_units, smul_smul]

private lemma product_postcomp {B B' : H} [MonObj B] [MonObj B']
    (z z' : HomComplex.Cochain I B 0) (φ : B ⟶ B') [IsMonHom φ] :
    (product z z').comp (HomComplex.Cochain.ofHom φ) (add_zero 0) =
      product (z.comp (HomComplex.Cochain.ofHom φ) (add_zero 0))
        (z'.comp (HomComplex.Cochain.ofHom φ) (add_zero 0)) := by
  change (cast (congrArg (HomComplex.Cochain I B) (zero_add (0 : ℤ)))
      (conv z z')).comp (HomComplex.Cochain.ofHom φ) (add_zero 0) =
    cast (congrArg (HomComplex.Cochain I B') (zero_add (0 : ℤ)))
      (conv (z.comp (HomComplex.Cochain.ofHom φ) (add_zero 0))
        (z'.comp (HomComplex.Cochain.ofHom φ) (add_zero 0)))
  rw [cochain_cast_postcomp (zero_add (0 : ℤ)) (conv z z') φ]
  exact congrArg
    (cast (congrArg (HomComplex.Cochain I B') (zero_add (0 : ℤ))))
    (CochainComplex.conv_postcomp z z' φ)

private lemma projection_product (i : Fin 3) (z z' : HomComplex.Cochain I A 0) :
    projection i (product z z') = product (projection i z) (projection i z') := by
  exact product_postcomp z z' (projectionHom i)

private lemma measure_product (v w : Fin 3 → ℤ) (i : Fin 3) :
    measure i (product (valueCochain v) (valueCochain w)) = v i * w i := by
  change scalarProbe (projection i (product (valueCochain v) (valueCochain w))) = _
  rw [projection_product, projection_value, projection_value, product_scalar_units,
    scalarProbe_smul, scalarProbe_unit]
  simp

private lemma product_first_value : measure 0 (product f g) = 2 := by
  rw [measure_product firstWeights secondWeights 0]
  norm_num [firstWeights, secondWeights]

private lemma product_second_value : measure 1 (product f g) = 2 := by
  rw [measure_product firstWeights secondWeights 1]
  norm_num [firstWeights, secondWeights]

private lemma product_third_value : measure 2 (product f g) = 3 := by
  rw [measure_product firstWeights secondWeights 2]
  norm_num [firstWeights, secondWeights]

example : measure 0 f = 1 ∧ measure 1 f = 2 ∧ measure 2 f = 3 := by
  simp [f, measure_value, firstWeights]

example : measure 0 g = 2 ∧ measure 1 g = 1 ∧ measure 2 h = 2 := by
  norm_num [g, h, measure_value, secondWeights, thirdWeights]

example : measure 0 (product f g) = 2 ∧ measure 1 (product f g) = 2 ∧
    measure 2 (product f g) = 3 := by
  exact ⟨product_first_value, product_second_value, product_third_value⟩

example : product f g ≠ 0 := by
  intro hz
  have hv := product_first_value
  rw [hz, map_zero] at hv
  norm_num at hv

example : measure 0 (product (f + f) g) = 4 := by
  have hsum : product (f + f) g = product f g + product f g :=
    (productLeft g).map_add f f
  rw [hsum, map_add]
  simp only [product_first_value]
  norm_num

example : measure 0 (product f (g + g)) = 4 := by
  have hsum : product f (g + g) = product f g + product f g :=
    (productRight f).map_add g g
  rw [hsum, map_add]
  simp only [product_first_value]
  norm_num

example : measure 0 (product ((-1 : ℤˣ) • f) g) = -2 := by
  have hs : product ((-1 : ℤˣ) • f) g = (-1 : ℤˣ) • product f g := by
    have hscalar := congrArg
      (cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ))))
      (CochainComplex.conv_smul_left (-1 : ℤˣ) f g)
    rw [cochain_cast_units_smul (zero_add (0 : ℤ)) (-1 : ℤˣ) (conv f g)] at hscalar
    exact hscalar
  rw [hs]
  simp only [Units.neg_smul, one_smul, map_neg]
  rw [product_first_value]

example : measure 0 (product f ((-1 : ℤˣ) • g)) = -2 := by
  have hs : product f ((-1 : ℤˣ) • g) = (-1 : ℤˣ) • product f g := by
    have hscalar := congrArg
      (cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ))))
      (CochainComplex.conv_smul_right (-1 : ℤˣ) f g)
    rw [cochain_cast_units_smul (zero_add (0 : ℤ)) (-1 : ℤˣ) (conv f g)] at hscalar
    exact hscalar
  rw [hs]
  simp only [Units.neg_smul, one_smul, map_neg]
  rw [product_first_value]

example : product (product f g) h = product f (product g h) ∧
    measure 2 (product (product f g) h) = 6 := by
  constructor
  · have hassoc := congrArg
      (cast (congrArg (HomComplex.Cochain I A)
        (show (0 : ℤ) + (0 + 0) = 0 by decide)))
      (CochainComplex.conv_assoc f g h)
    rw [cochain_cast_trans (add_assoc (0 : ℤ) 0 0)
      (show (0 : ℤ) + (0 + 0) = 0 by decide) (conv (conv f g) h)] at hassoc
    change cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ)))
        (conv (cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ)))
          (conv f g)) h) =
      cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ)))
        (conv f (cast (congrArg (HomComplex.Cochain I A) (zero_add (0 : ℤ)))
          (conv g h)))
    rw [cochain_cast_conv_left (zero_add (0 : ℤ)) (conv f g) h,
      cochain_cast_conv_right (zero_add (0 : ℤ)) f (conv g h)]
    rw [cochain_cast_trans (congrArg (fun n : ℤ => n + 0) (zero_add (0 : ℤ)))
        (zero_add (0 : ℤ)) (conv (conv f g) h),
      cochain_cast_trans (congrArg (fun n : ℤ => 0 + n) (zero_add (0 : ℤ)))
        (zero_add (0 : ℤ)) (conv f (conv g h))]
    exact hassoc
  · change scalarProbe (projection 2 (product (product f g) h)) = 6
    rw [projection_product, projection_product]
    rw [show projection 2 f = firstWeights 2 • scalarUnit from
          projection_value firstWeights 2,
      show projection 2 g = secondWeights 2 • scalarUnit from
          projection_value secondWeights 2,
      show projection 2 h = thirdWeights 2 • scalarUnit from
          projection_value thirdWeights 2]
    rw [product_scalar_units (firstWeights 2) (secondWeights 2)]
    rw [product_scalar_units (firstWeights 2 * secondWeights 2) (thirdWeights 2)]
    rw [scalarProbe_smul, scalarProbe_unit]
    norm_num [firstWeights, secondWeights, thirdWeights]

private abbrev coefficientUnit : HomComplex.Cochain I A 0 :=
  CochainComplex.convOne (R := ℤ) (C := I) (A := A)

example : measure 2 (product coefficientUnit f) = 3 ∧
    measure 2 (product f coefficientUnit) = 3 := by
  have hl : product coefficientUnit f = f := CochainComplex.conv_one_left f
  have hr : product f coefficientUnit = f := CochainComplex.conv_one_right f
  constructor
  · rw [hl]
    norm_num [f, measure_value, firstWeights]
  · rw [hr]
    norm_num [f, measure_value, firstWeights]

example : HomComplex.δ 0 1 (product f g) = 0 := by
  have hf : HomComplex.δ 0 (0 + 1) f = 0 :=
    HomComplex.δ_ofHom (valueHom firstWeights)
  have hg : HomComplex.δ 0 (0 + 1) g = 0 :=
    HomComplex.δ_ofHom (valueHom secondWeights)
  have hleibniz := CochainComplex.conv_leibniz (R := ℤ) (C := I) (A := A) f g
  rw [hf, hg] at hleibniz
  simp only [CochainComplex.HomComplex.Cochain.tensor_zero_left,
    CochainComplex.HomComplex.Cochain.tensor_zero_right, HomComplex.Cochain.comp_zero,
    HomComplex.Cochain.zero_comp, smul_zero, add_zero] at hleibniz
  change HomComplex.δ ((0 : ℤ) + 0) (((0 : ℤ) + 0) + 1) (conv f g) = 0
  exact hleibniz

private def permutationCone (e : Equiv.Perm (Fin 3)) : Cone diagram where
  pt := algebra
  π := Discrete.natTrans (fun j => projectionMon (e j.as))

private def permutationMon (e : Equiv.Perm (Fin 3)) : algebra ⟶ algebra :=
  monoidIsLimit.lift (permutationCone e)

private abbrev permutation (e : Equiv.Perm (Fin 3)) : A ⟶ A :=
  (permutationMon e).hom

private instance (e : Equiv.Perm (Fin 3)) : IsMonHom (permutation e) :=
  (permutationMon e).isMonHom_hom

private lemma permutation_projection (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permutation e ≫ projectionHom i = projectionHom (e i) := by
  have hm : permutationMon e ≫ projectionMon i = projectionMon (e i) :=
    monoidIsLimit.fac (permutationCone e) ⟨i⟩
  change (permutationMon e ≫ projectionMon i).hom = (projectionMon (e i)).hom
  exact congrArg (fun k : algebra ⟶ Mon.mk I => k.hom) hm

private def post (e : Equiv.Perm (Fin 3)) :
    HomComplex.Cochain I A 0 →+ HomComplex.Cochain I A 0 where
  toFun z := z.comp (HomComplex.Cochain.ofHom (permutation e)) (add_zero 0)
  map_zero' := HomComplex.Cochain.zero_comp _ _
  map_add' z z' := HomComplex.Cochain.add_comp _ _ _ _

private lemma valueHom_permutation (v : Fin 3 → ℤ) (e : Equiv.Perm (Fin 3)) :
    valueHom v ≫ permutation e = valueHom (v ∘ e) := by
  apply ordinaryIsLimit.hom_ext
  intro j
  change (valueHom v ≫ permutation e) ≫ projectionHom j.as =
    valueHom (v ∘ e) ≫ projectionHom j.as
  rw [Category.assoc, permutation_projection, valueHom_projection, valueHom_projection]
  rfl

private lemma post_value (v : Fin 3 → ℤ) (e : Equiv.Perm (Fin 3)) :
    post e (valueCochain v) = valueCochain (v ∘ e) := by
  change (HomComplex.Cochain.ofHom (valueHom v)).comp
    (HomComplex.Cochain.ofHom (permutation e)) (add_zero 0) = _
  rw [← HomComplex.Cochain.ofHom_comp, valueHom_permutation]

private lemma post_product (e : Equiv.Perm (Fin 3))
    (z z' : HomComplex.Cochain I A 0) :
    post e (product z z') = product (post e z) (post e z') := by
  exact product_postcomp z z' (permutation e)

private abbrev swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma first_order_value :
    measure 0 (post swap12 (post swap01 (product f g))) = 2 := by
  simp only [f, g, post_product, post_value, measure_product]
  norm_num [swap01, swap12, Function.comp_apply, firstWeights, secondWeights,
    Equiv.swap_apply_def]

private lemma second_order_value :
    measure 0 (post swap01 (post swap12 (product f g))) = 3 := by
  simp only [f, g, post_product, post_value, measure_product]
  norm_num [swap01, swap12, Function.comp_apply, firstWeights, secondWeights,
    Equiv.swap_apply_def]

example : measure 0 (post swap12 (post swap01 (product f g))) = 2 ∧
    measure 0 (post swap01 (post swap12 (product f g))) = 3 :=
  ⟨first_order_value, second_order_value⟩

example : post swap12 (post swap01 (product f g)) ≠
    post swap01 (post swap12 (product f g)) := by
  intro hEq
  have hValue := congrArg (fun z => measure 0 z) hEq
  rw [first_order_value, second_order_value] at hValue
  norm_num at hValue

private abbrev zeroMC : CochainComplex.MaurerCartan
    (R := ℤ) (C := I) (A := A) := CochainComplex.MaurerCartan.zero

example : zeroMC.map (𝟙 I) (𝟙 A) = zeroMC ∧
    measure 2 (product f g) = 3 := by
  constructor
  · exact CochainComplex.MaurerCartan.map_id zeroMC
  · exact product_third_value

example : (zeroMC.map (𝟙 I) (permutation swap01)).tau = 0 ∧
    measure 0 (post swap01 f) = 2 := by
  constructor
  · simp only [zeroMC, CochainComplex.MaurerCartan.map_tau,
      CochainComplex.MaurerCartan.zero_tau, HomComplex.Cochain.zero_comp,
      HomComplex.Cochain.comp_zero]
  · simp only [f, post_value, measure_value]
    norm_num [firstWeights, swap01, Function.comp_apply, Equiv.swap_apply_def]

example : (zeroMC.map (𝟙 I) (permutation swap01)).map
      (𝟙 I) (permutation swap12) =
    zeroMC.map ((𝟙 I) ≫ (𝟙 I)) (permutation swap01 ≫ permutation swap12) ∧
    measure 0 (post swap12 (post swap01 (product f g))) = 2 := by
  constructor
  · exact CochainComplex.MaurerCartan.map_comp zeroMC
      (𝟙 I) (permutation swap01) (𝟙 I) (permutation swap12)
  · exact first_order_value

end MathlibExtTest.TwistingConvolutionFunctorial
