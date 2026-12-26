/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
meta import Mathlib.Tactic.NormNum

/-!
# Tests for finite limits of augmented Weil algebras

The generic examples keep independent field and carrier universes and compare the explicit
terminal object, pullbacks, products and equalizers with the chosen limits through Mathlib's
isomorphisms, in both directions. Over `ℚ`, with carriers in `Type 1`, the product of two copies
of `ℚ[ε]` keeps different first-order coefficients over a common scalar and multiplies its two
directions to zero, and the equalizer of the scalings by `2` and `3` contains the scalars but not
`ε`.
-/

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.FiniteLimits

section Generic

universe u v

variable {𝕜 : Type v} [Field 𝕜] {A B C W : AugmentedWeilAlgebra.{u} 𝕜}

example : HasFiniteLimits (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

example (a : W.carrier) :
    ((forgetToCommAlgCat.map (toScalarCoefficient 𝕜 W)).hom a).down = W.augmentation a := rfl

example (f : W ⟶ trivialScalar 𝕜) : f = toScalarCoefficient 𝕜 W :=
  (scalarCoefficientIsTerminal 𝕜).hom_ext _ _

example : (terminalIsoIsTerminal (scalarCoefficientIsTerminal.{u} 𝕜)).hom =
    toScalarCoefficient 𝕜 (⊤_ AugmentedWeilAlgebra.{u} 𝕜) :=
  (scalarCoefficientIsTerminal 𝕜).hom_ext _ _

example : (terminalIsoIsTerminal (scalarCoefficientIsTerminal.{u} 𝕜)).inv ≫
    (terminalIsoIsTerminal (scalarCoefficientIsTerminal.{u} 𝕜)).hom = 𝟙 (trivialScalar 𝕜) :=
  Iso.inv_hom_id _

example : HasTerminal (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

example : HasPullbacks (AugmentedWeilAlgebra.{u} 𝕜) := inferInstance

variable (f : A ⟶ C) (g : B ⟶ C)

example : HasPullback f g := inferInstance

example (x : (pullbackWeil f g).carrier) : pullbackAugmentation f g x = A.augmentation x.1.1 :=
  rfl

example (x : (pullbackWeil f g).carrier) :
    (pullbackWeil f g).augmentation x = A.augmentation x.1.1 := rfl

example (x : (pullbackWeil f g).carrier) :
    (pullbackWeil f g).augmentation x = B.augmentation x.1.2 :=
  DFunLike.congr_fun (pullbackAugmentation_eq_snd f g) x

example : (pullbackWeil f g).order = max A.order B.order := rfl

example (x : (pullbackWeil f g).carrier) :
    (forgetToCommAlgCat.map (pullbackFst f g)).hom x = x.1.1 := rfl

example (x : (pullbackWeil f g).carrier) :
    (forgetToCommAlgCat.map (pullbackSnd f g)).hom x = x.1.2 := rfl

example : pullbackFst f g ≫ f = pullbackSnd f g ≫ g := pullbackCondition f g

example (h : W ⟶ A) (k : W ⟶ B) (w : h ≫ f = k ≫ g) :
    pullbackLift f g h k w ≫ pullbackFst f g = h := pullbackLift_fst f g h k w

example (h : W ⟶ A) (k : W ⟶ B) (w : h ≫ f = k ≫ g) :
    pullbackLift f g h k w ≫ pullbackSnd f g = k := pullbackLift_snd f g h k w

example (h k : W ⟶ pullbackWeil f g) (hl : h ≫ pullbackFst f g = k ≫ pullbackFst f g)
    (hr : h ≫ pullbackSnd f g = k ≫ pullbackSnd f g) : h = k :=
  pullback_hom_ext f g hl hr

example : (pullbackCone f g).fst = pullbackFst f g := rfl

example : (pullbackCone f g).snd = pullbackSnd f g := rfl

example (s : PullbackCone f g) :
    (pullbackConeIsLimit f g).lift s = pullbackLift f g s.fst s.snd s.condition := rfl

example : IsPullback (pullbackFst f g) (pullbackSnd f g) f g := isPullback f g

example : (isPullback f g).isoPullback.hom ≫ Limits.pullback.fst f g = pullbackFst f g :=
  IsPullback.isoPullback_hom_fst _

example : (isPullback f g).isoPullback.hom ≫ Limits.pullback.snd f g = pullbackSnd f g :=
  IsPullback.isoPullback_hom_snd _

example : (isPullback f g).isoPullback.inv ≫ pullbackFst f g = Limits.pullback.fst f g :=
  IsPullback.isoPullback_inv_fst _

example : (isPullback f g).isoPullback.inv ≫ pullbackSnd f g = Limits.pullback.snd f g :=
  IsPullback.isoPullback_inv_snd _

example (h : W ⟶ A) (k : W ⟶ B) :
    productWeilLift h k ≫ productWeilFst A B = h := productWeilLift_fst h k

example (h : W ⟶ A) (k : W ⟶ B) :
    productWeilLift h k ≫ productWeilSnd A B = k := productWeilLift_snd h k

example (h k : W ⟶ productWeil A B) (hl : h ≫ productWeilFst A B = k ≫ productWeilFst A B)
    (hr : h ≫ productWeilSnd A B = k ≫ productWeilSnd A B) : h = k :=
  productWeil_hom_ext hl hr

example : (productWeil A B).order = max A.order B.order := rfl

example : (productWeilFan A B).fst = productWeilFst A B := rfl

example : (limit.isoLimitCone ⟨productWeilFan A B, productWeilIsLimit A B⟩).hom ≫
    productWeilFst A B = Limits.prod.fst :=
  limit.isoLimitCone_hom_π _ (Discrete.mk WalkingPair.left)

example : (limit.isoLimitCone ⟨productWeilFan A B, productWeilIsLimit A B⟩).hom ≫
    productWeilSnd A B = Limits.prod.snd :=
  limit.isoLimitCone_hom_π _ (Discrete.mk WalkingPair.right)

example : (limit.isoLimitCone ⟨productWeilFan A B, productWeilIsLimit A B⟩).inv ≫
    Limits.prod.fst = productWeilFst A B :=
  limit.isoLimitCone_inv_π _ (Discrete.mk WalkingPair.left)

example : (limit.isoLimitCone ⟨productWeilFan A B, productWeilIsLimit A B⟩).inv ≫
    Limits.prod.snd = productWeilSnd A B :=
  limit.isoLimitCone_inv_π _ (Discrete.mk WalkingPair.right)

variable (p q : A ⟶ B)

example (x : (equalizerWeil p q).carrier) :
    (equalizerWeil p q).augmentation x = A.augmentation x.1 := rfl

example : (equalizerWeil p q).order = A.order := rfl

example (x : (equalizerWeil p q).carrier) :
    (forgetToCommAlgCat.map (equalizerWeilι p q)).hom x = x.1 := rfl

example : equalizerWeilι p q ≫ p = equalizerWeilι p q ≫ q := equalizerWeilCondition p q

example (h : W ⟶ A) (wh : h ≫ p = h ≫ q) :
    equalizerWeilLift p q h wh ≫ equalizerWeilι p q = h := equalizerWeilLift_ι p q h wh

example (h k : W ⟶ equalizerWeil p q)
    (he : h ≫ equalizerWeilι p q = k ≫ equalizerWeilι p q) : h = k :=
  equalizerWeil_hom_ext p q he

example : (equalizerWeilFork p q).ι = equalizerWeilι p q := rfl

example : (limit.isoLimitCone ⟨equalizerWeilFork p q, equalizerWeilIsLimit p q⟩).hom ≫
    equalizerWeilι p q = equalizer.ι p q :=
  limit.isoLimitCone_hom_π _ WalkingParallelPair.zero

example : (limit.isoLimitCone ⟨equalizerWeilFork p q, equalizerWeilIsLimit p q⟩).inv ≫
    equalizer.ι p q = equalizerWeilι p q :=
  limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

end Generic

/-- The dual numbers `ℚ[ε]` as `finiteSquareZero ℚ 1`, with carrier in `Type 1`. -/
abbrev QW : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ 1

/-- The product `ℚ[ε] ×_ℚ ℚ[ε]`. -/
abbrev QP : AugmentedWeilAlgebra.{1} ℚ := productWeil QW QW

/-- The direction `ε = (0, 1)` of `QW`. -/
def epsilon : QW.carrier := ULift.up (TrivSqZeroExt.inr (fun _ => (1 : ℚ)))

example : ((forgetToCommAlgCat.map (toScalarCoefficient ℚ QW)).hom epsilon).down = 0 := rfl

/-- The element `3 + 5 ε` of `QW`. -/
def sampleLeft : QW.carrier := ULift.up (3, fun _ => (5 : ℚ))

/-- The element `3 + 7 ε` of `QW`. -/
def sampleRight : QW.carrier := ULift.up (3, fun _ => (7 : ℚ))

/-- The pair `(3 + 5 ε, 3 + 7 ε)`, with equal scalar parts, as an element of `QP`. -/
def productSample : QP.carrier := ⟨(sampleLeft, sampleRight), rfl⟩

example : ((forgetToCommAlgCat.map (productWeilFst QW QW)).hom productSample).down.snd 0 = 5 :=
  rfl

example : ((forgetToCommAlgCat.map (productWeilSnd QW QW)).hom productSample).down.snd 0 = 7 :=
  rfl

example : QP.augmentation productSample = 3 := rfl

example : QP.order = 1 := rfl

example : RingHom.ker QP.augmentation.toRingHom ^ 2 = ⊥ := QP.augmentationKernel_pow_succ

/-- The directions `(ε, 0)` and `(0, ε)` of `QP`. -/
def productLeftDirection : QP.carrier := ⟨(epsilon, 0), rfl⟩

/-- The direction `(0, ε)` of `QP`. -/
def productRightDirection : QP.carrier := ⟨(0, epsilon), rfl⟩

/-- Unlike in the tensor product, the two directions of the product multiply to zero. -/
example : productLeftDirection * productRightDirection = 0 := by
  apply Subtype.ext
  change (epsilon * 0, 0 * epsilon) = (0, 0)
  simp

example :
    (forgetToCommAlgCat.map
      ((limit.isoLimitCone ⟨productWeilFan QW QW, productWeilIsLimit QW QW⟩).inv ≫
        (limit.isoLimitCone ⟨productWeilFan QW QW, productWeilIsLimit QW QW⟩).hom)).hom
      productSample = productSample := by
  rw [Iso.inv_hom_id]
  rfl

/-- Multiplication of the direction by `q`. -/
def scaleDirections (q : ℚ) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) := q • LinearMap.id

/-- The morphism `a + b ε ↦ a + q b ε` of `QW`. -/
def scaleMap (q : ℚ) : QW ⟶ QW := finiteSquareZeroMap ℚ (scaleDirections q)

theorem scaleMap_coefficient (q : ℚ) (z : QW.carrier) :
    ((forgetToCommAlgCat.map (scaleMap q)).hom z).down.snd 0 = q * z.down.snd 0 := by
  rw [scaleMap, finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  rfl

/-- The inclusion of the scalars into `QW`. -/
def scalarIntoQW : trivialScalar.{1} ℚ ⟶ QW :=
  homMk ((Algebra.ofId ℚ QW.carrier).comp
    (ULift.algEquiv.toAlgHom : ULift.{1} ℚ →ₐ[ℚ] ℚ)) (by
    apply AlgHom.ext
    intro x
    exact QW.augmentation.commutes x.down)

theorem scalarIntoQW_scale (q : ℚ) : scalarIntoQW ≫ scaleMap q = scalarIntoQW := by
  apply hom_ext
  apply AlgHom.ext
  intro x
  apply ULift.ext
  change TrivSqZeroExt.map (scaleDirections q) (TrivSqZeroExt.inl x.down) =
    TrivSqZeroExt.inl x.down
  exact TrivSqZeroExt.map_inl _ _

/-- The scalar `3` lifted into the equalizer of the two scalings. -/
def equalizerSample : (equalizerWeil (scaleMap 2) (scaleMap 3)).carrier :=
  (forgetToCommAlgCat.map
    (equalizerWeilLift (scaleMap 2) (scaleMap 3) scalarIntoQW
      ((scalarIntoQW_scale 2).trans (scalarIntoQW_scale 3).symm))).hom (ULift.up 3)

example : (equalizerWeil (scaleMap 2) (scaleMap 3)).augmentation equalizerSample = 3 := rfl

example : ((forgetToCommAlgCat.map (equalizerWeilι (scaleMap 2) (scaleMap 3))).hom
    equalizerSample).down.snd 0 = 0 := rfl

/-- The equalizer of the scalings by `2` and `3` does not contain `ε`. -/
example (x : (equalizerWeil (scaleMap 2) (scaleMap 3)).carrier) : x.1 ≠ epsilon := by
  intro hx
  have h : (forgetToCommAlgCat.map (scaleMap 2)).hom x.1 =
      (forgetToCommAlgCat.map (scaleMap 3)).hom x.1 := x.2
  rw [hx] at h
  have hc : 2 * epsilon.down.snd 0 = 3 * epsilon.down.snd 0 :=
    (scaleMap_coefficient 2 epsilon).symm.trans
      ((congrArg (fun z : QW.carrier => z.down.snd 0) h).trans (scaleMap_coefficient 3 epsilon))
  norm_num [epsilon] at hc

example :
    (forgetToCommAlgCat.map
      ((limit.isoLimitCone
          ⟨equalizerWeilFork (scaleMap 2) (scaleMap 3), equalizerWeilIsLimit _ _⟩).inv ≫
        (limit.isoLimitCone
          ⟨equalizerWeilFork (scaleMap 2) (scaleMap 3), equalizerWeilIsLimit _ _⟩).hom)).hom
      equalizerSample = equalizerSample := by
  rw [Iso.inv_hom_id]
  rfl

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.FiniteLimits
