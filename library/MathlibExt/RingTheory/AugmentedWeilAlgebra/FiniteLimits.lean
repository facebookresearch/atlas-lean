/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
public import MathlibExt.RingTheory.TensorProduct.Augmentation
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.LocalRing.Pullback

/-!
# Finite limits of augmented Weil algebras

* `trivialScalar 𝕜` is terminal: the unique morphism from `W` has algebra map
  `a ↦ ULift.up (W.augmentation a)`.
* For `f : A ⟶ C` and `g : B ⟶ C`, `pullbackWeil f g` has carrier the subalgebra
  `{(a, b) | f a = g b}` of `A.carrier × B.carrier` (`AlgHom.pullback`), augmentation
  `(a, b) ↦ A.augmentation a` (equal to `B.augmentation b`) and order `max A.order B.order`; with
  the two projections it is a pullback of `f` and `g`.
* Hence the category has finite limits. The product `productWeil A B` is the pullback over
  `trivialScalar 𝕜`, with carrier `{(a, b) | A.augmentation a = B.augmentation b}`, and the
  equalizer `equalizerWeil f g` of `f g : A ⟶ B` has carrier the subalgebra `{a | f a = g a}` of
  `A.carrier`, augmentation the restriction of `A.augmentation` and order `A.order`.

The isomorphisms with the chosen limits of `HasFiniteLimits` are Mathlib's: for example
`(isPullback f g).isoPullback`, `terminalIsoIsTerminal (scalarCoefficientIsTerminal 𝕜)`, and
`limit.isoLimitCone` applied to `productWeilIsLimit A B` or `equalizerWeilIsLimit f g`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AugmentedWeilAlgebra

universe u v

variable (𝕜 : Type v) [Field 𝕜]

/-- The morphism `W ⟶ trivialScalar 𝕜` with algebra map `W.liftedAugmentation`,
`a ↦ ULift.up (W.augmentation a)`. -/
def toScalarCoefficient (W : AugmentedWeilAlgebra.{u} 𝕜) : W ⟶ trivialScalar.{u} 𝕜 :=
  homMk W.liftedAugmentation W.down_comp_liftedAugmentation

/-- `trivialScalar 𝕜` is a terminal augmented Weil algebra: every morphism
`W ⟶ trivialScalar 𝕜` equals `toScalarCoefficient 𝕜 W`. -/
def scalarCoefficientIsTerminal : IsTerminal (trivialScalar.{u} 𝕜) :=
  IsTerminal.ofUniqueHom (toScalarCoefficient 𝕜) (fun W f => by
    apply hom_ext
    apply AlgHom.ext
    intro x
    apply ULift.ext
    exact DFunLike.congr_fun (augmentation_comm f) x)

variable {𝕜} {A B C : AugmentedWeilAlgebra.{u} 𝕜}

/-- The augmentation of the pullback carrier `AlgHom.pullback f g ⊆ A.carrier × B.carrier`:
`(a, b) ↦ A.augmentation a`. -/
def pullbackAugmentation (f : A ⟶ C) (g : B ⟶ C) :
    AlgHom.pullback (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom →ₐ[𝕜] 𝕜 :=
  A.augmentation.comp
    (AlgHom.pullbackFst (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom)

/-- On the pullback carrier, `A.augmentation a = B.augmentation b`: `pullbackAugmentation f g`
also equals `(a, b) ↦ B.augmentation b`. -/
theorem pullbackAugmentation_eq_snd (f : A ⟶ C) (g : B ⟶ C) :
    pullbackAugmentation f g = B.augmentation.comp
      (AlgHom.pullbackSnd (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom) := by
  apply AlgHom.ext
  intro x
  exact (DFunLike.congr_fun (augmentation_comm f) x.1.1).symm.trans
    ((congrArg C.augmentation x.2).trans (DFunLike.congr_fun (augmentation_comm g) x.1.2))

private theorem ideal_pow_eq_bot_of_le {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hmn : m ≤ n) (h : I ^ m = ⊥) : I ^ n = ⊥ :=
  le_bot_iff.mp ((Ideal.pow_le_pow_right hmn).trans_eq h)

/-- The pullback of `f : A ⟶ C` and `g : B ⟶ C`: carrier the subalgebra
`AlgHom.pullback f g = {(a, b) | f a = g b}` of `A.carrier × B.carrier`, augmentation
`pullbackAugmentation f g`, `(a, b) ↦ A.augmentation a`, and order `max A.order B.order`. -/
def pullbackWeil (f : A ⟶ C) (g : B ⟶ C) : AugmentedWeilAlgebra.{u} 𝕜 where
  carrier := CommAlgCat.of 𝕜
    (AlgHom.pullback (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom)
  augmentation := pullbackAugmentation f g
  moduleFinite := by
    let f' : A.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map f).hom
    let g' : B.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map g).hom
    change Module.Finite 𝕜 (AlgHom.pullback f' g')
    exact FiniteDimensional.of_subalgebra_toSubmodule inferInstance
  order := max A.order B.order
  augmentationKernel_pow_succ := by
    let f' : A.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map f).hom
    let g' : B.carrier →ₐ[𝕜] C.carrier := (forgetToCommAlgCat.map g).hom
    let d := max A.order B.order + 1
    let ε : AlgHom 𝕜 (AlgHom.pullback f' g') 𝕜 := pullbackAugmentation f g
    let π₁ := AlgHom.pullbackFst f' g'
    let π₂ := AlgHom.pullbackSnd f' g'
    change RingHom.ker ε.toRingHom ^ d = ⊥
    have hA : RingHom.ker A.augmentation.toRingHom ^ d = ⊥ :=
      ideal_pow_eq_bot_of_le _ (Nat.succ_le_succ (le_max_left A.order B.order))
        A.augmentationKernel_pow_succ
    have hB : RingHom.ker B.augmentation.toRingHom ^ d = ⊥ :=
      ideal_pow_eq_bot_of_le _ (Nat.succ_le_succ (le_max_right A.order B.order))
        B.augmentationKernel_pow_succ
    exact le_bot_iff.mp fun x hx => by
      have h1 : π₁ x ∈ RingHom.ker A.augmentation.toRingHom ^ d :=
        Ideal.map_ker_pow_le_ker_pow ε.toRingHom A.augmentation.toRingHom
          π₁.toRingHom (fun _ ↦ rfl) d (Ideal.mem_map_of_mem π₁.toRingHom hx)
      have h2 : π₂ x ∈ RingHom.ker B.augmentation.toRingHom ^ d :=
        Ideal.map_ker_pow_le_ker_pow ε.toRingHom B.augmentation.toRingHom π₂.toRingHom
          (DFunLike.congr_fun (pullbackAugmentation_eq_snd f g).symm) d
          (Ideal.mem_map_of_mem π₂.toRingHom hx)
      rw [hA, Ideal.mem_bot] at h1
      rw [hB, Ideal.mem_bot] at h2
      exact Ideal.mem_bot.mpr (Subtype.ext (Prod.ext h1 h2))

/-- The first projection `pullbackWeil f g ⟶ A`, with algebra map `(a, b) ↦ a`. -/
def pullbackFst (f : A ⟶ C) (g : B ⟶ C) : pullbackWeil f g ⟶ A :=
  homMk (AlgHom.pullbackFst
    (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom) rfl

/-- The second projection `pullbackWeil f g ⟶ B`, with algebra map `(a, b) ↦ b`. -/
def pullbackSnd (f : A ⟶ C) (g : B ⟶ C) : pullbackWeil f g ⟶ B :=
  homMk (AlgHom.pullbackSnd
    (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom)
    (pullbackAugmentation_eq_snd f g).symm

/-- `pullbackFst f g ≫ f = pullbackSnd f g ≫ g`. -/
theorem pullbackCondition (f : A ⟶ C) (g : B ⟶ C) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g := by
  apply hom_ext
  exact AlgHom.pullback_comm_sq (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom

/-- For `h : W ⟶ A` and `k : W ⟶ B` with `h ≫ f = k ≫ g`, the morphism `W ⟶ pullbackWeil f g`
with algebra map `w ↦ (h w, k w)`. -/
def pullbackLift {W : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) (h : W ⟶ A) (k : W ⟶ B) (w : h ≫ f = k ≫ g) :
    W ⟶ pullbackWeil f g :=
  homMk
    (AlgHom.codRestrict (AlgHom.prod (forgetToCommAlgCat.map h).hom (forgetToCommAlgCat.map k).hom)
      (AlgHom.pullback (forgetToCommAlgCat.map f).hom (forgetToCommAlgCat.map g).hom)
      (fun x => congrArg (fun q : W ⟶ C => (forgetToCommAlgCat.map q).hom x) w))
    (augmentation_comm h)

/-- `pullbackLift f g h k w ≫ pullbackFst f g = h`. -/
@[simp]
theorem pullbackLift_fst {W : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) (h : W ⟶ A) (k : W ⟶ B) (w : h ≫ f = k ≫ g) :
    pullbackLift f g h k w ≫ pullbackFst f g = h := by
  apply hom_ext
  rfl

/-- `pullbackLift f g h k w ≫ pullbackSnd f g = k`. -/
@[simp]
theorem pullbackLift_snd {W : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) (h : W ⟶ A) (k : W ⟶ B) (w : h ≫ f = k ≫ g) :
    pullbackLift f g h k w ≫ pullbackSnd f g = k := by
  apply hom_ext
  rfl

/-- Two morphisms `W ⟶ pullbackWeil f g` that agree after composition with both projections are
equal. -/
theorem pullback_hom_ext {W : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A ⟶ C) (g : B ⟶ C) {h k : W ⟶ pullbackWeil f g}
    (hl : h ≫ pullbackFst f g = k ≫ pullbackFst f g)
    (hr : h ≫ pullbackSnd f g = k ≫ pullbackSnd f g) : h = k := by
  apply hom_ext
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun q : W ⟶ A => (forgetToCommAlgCat.map q).hom x) hl
  · exact congrArg (fun q : W ⟶ B => (forgetToCommAlgCat.map q).hom x) hr

/-- The pullback cone with point `pullbackWeil f g` and legs `pullbackFst f g` and
`pullbackSnd f g`. -/
def pullbackCone (f : A ⟶ C) (g : B ⟶ C) : PullbackCone f g :=
  PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullbackCondition f g)

/-- `pullbackCone f g` is a limit cone; the lift of a cone `s` is
`pullbackLift f g s.fst s.snd s.condition`. -/
def pullbackConeIsLimit (f : A ⟶ C) (g : B ⟶ C) : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullbackCondition f g)
    (fun s => pullbackLift f g s.fst s.snd s.condition)
    (fun s => pullbackLift_fst f g s.fst s.snd s.condition)
    (fun s => pullbackLift_snd f g s.fst s.snd s.condition)
    (fun s m hl hr => by
      apply pullback_hom_ext f g
      · exact hl.trans (pullbackLift_fst f g s.fst s.snd s.condition).symm
      · exact hr.trans (pullbackLift_snd f g s.fst s.snd s.condition).symm)

/-- The square with `pullbackFst f g`, `pullbackSnd f g`, `f` and `g` is a pullback square. -/
theorem isPullback (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (pullbackFst f g) (pullbackSnd f g) f g :=
  IsPullback.of_isLimit (pullbackConeIsLimit f g)

/-- Augmented Weil algebras have a terminal object, `trivialScalar 𝕜`. -/
instance hasTerminal : HasTerminal (AugmentedWeilAlgebra.{u} 𝕜) :=
  (scalarCoefficientIsTerminal.{u} 𝕜).hasTerminal

/-- Every pair `f : A ⟶ C`, `g : B ⟶ C` has a pullback, with limit cone `pullbackCone f g`. -/
instance hasPullback (f : A ⟶ C) (g : B ⟶ C) : HasPullback f g :=
  ⟨⟨⟨pullbackCone f g, pullbackConeIsLimit f g⟩⟩⟩

/-- Augmented Weil algebras have all pullbacks. -/
instance hasPullbacks : HasPullbacks (AugmentedWeilAlgebra.{u} 𝕜) :=
  hasPullbacks_of_hasLimit_cospan _

/-- Augmented Weil algebras have all finite limits, from the terminal object and pullbacks. -/
instance hasFiniteLimits : HasFiniteLimits (AugmentedWeilAlgebra.{u} 𝕜) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The product of `A` and `B`: the pullback of `toScalarCoefficient 𝕜 A` and
`toScalarCoefficient 𝕜 B`, with carrier
`{(a, b) | ULift.up (A.augmentation a) = ULift.up (B.augmentation b)}`, augmentation
`(a, b) ↦ A.augmentation a` and order `max A.order B.order`. -/
def productWeil (A B : AugmentedWeilAlgebra.{u} 𝕜) : AugmentedWeilAlgebra.{u} 𝕜 :=
  pullbackWeil (toScalarCoefficient 𝕜 A) (toScalarCoefficient 𝕜 B)

/-- The first projection `productWeil A B ⟶ A`, with algebra map `(a, b) ↦ a`. -/
def productWeilFst (A B : AugmentedWeilAlgebra.{u} 𝕜) : productWeil A B ⟶ A :=
  pullbackFst (toScalarCoefficient 𝕜 A) (toScalarCoefficient 𝕜 B)

/-- The second projection `productWeil A B ⟶ B`, with algebra map `(a, b) ↦ b`. -/
def productWeilSnd (A B : AugmentedWeilAlgebra.{u} 𝕜) : productWeil A B ⟶ B :=
  pullbackSnd (toScalarCoefficient 𝕜 A) (toScalarCoefficient 𝕜 B)

/-- For `f : W ⟶ A` and `g : W ⟶ B`, the morphism `W ⟶ productWeil A B` with algebra map
`w ↦ (f w, g w)`. -/
def productWeilLift {W A B : AugmentedWeilAlgebra.{u} 𝕜} (f : W ⟶ A) (g : W ⟶ B) :
    W ⟶ productWeil A B :=
  pullbackLift (toScalarCoefficient 𝕜 A) (toScalarCoefficient 𝕜 B) f g
    ((scalarCoefficientIsTerminal 𝕜).hom_ext _ _)

/-- `productWeilLift f g ≫ productWeilFst A B = f`. -/
@[simp]
theorem productWeilLift_fst {W A B : AugmentedWeilAlgebra.{u} 𝕜} (f : W ⟶ A) (g : W ⟶ B) :
    productWeilLift f g ≫ productWeilFst A B = f := pullbackLift_fst _ _ _ _ _

/-- `productWeilLift f g ≫ productWeilSnd A B = g`. -/
@[simp]
theorem productWeilLift_snd {W A B : AugmentedWeilAlgebra.{u} 𝕜} (f : W ⟶ A) (g : W ⟶ B) :
    productWeilLift f g ≫ productWeilSnd A B = g := pullbackLift_snd _ _ _ _ _

/-- Two morphisms `W ⟶ productWeil A B` that agree after composition with both projections are
equal. -/
theorem productWeil_hom_ext {W A B : AugmentedWeilAlgebra.{u} 𝕜}
    {f g : W ⟶ productWeil A B}
    (hl : f ≫ productWeilFst A B = g ≫ productWeilFst A B)
    (hr : f ≫ productWeilSnd A B = g ≫ productWeilSnd A B) : f = g :=
  pullback_hom_ext (toScalarCoefficient 𝕜 A) (toScalarCoefficient 𝕜 B) hl hr

/-- The binary fan with point `productWeil A B` and legs `productWeilFst A B` and
`productWeilSnd A B`. -/
def productWeilFan (A B : AugmentedWeilAlgebra.{u} 𝕜) : BinaryFan A B :=
  BinaryFan.mk (productWeilFst A B) (productWeilSnd A B)

/-- `productWeilFan A B` is a binary product; the lift of `f : W ⟶ A` and `g : W ⟶ B` is
`productWeilLift f g`. -/
def productWeilIsLimit (A B : AugmentedWeilAlgebra.{u} 𝕜) : IsLimit (productWeilFan A B) :=
  BinaryFan.IsLimit.mk _ (fun f g => productWeilLift f g)
    (fun f g => productWeilLift_fst f g) (fun f g => productWeilLift_snd f g)
    (fun f g _m hl hr => productWeil_hom_ext
      (hl.trans (productWeilLift_fst f g).symm) (hr.trans (productWeilLift_snd f g).symm))

/-- The equalizer of `f g : A ⟶ B`: carrier the subalgebra `AlgHom.equalizer f g = {a | f a = g a}`
of `A.carrier`, augmentation the restriction of `A.augmentation` and order `A.order`. -/
def equalizerWeil {A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) :
    AugmentedWeilAlgebra.{u} 𝕜 :=
  let f' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map f).hom
  let g' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map g).hom
  let E := AlgHom.equalizer f' g'
  { carrier := CommAlgCat.of 𝕜 E
    augmentation := A.augmentation.comp E.val
    moduleFinite := FiniteDimensional.of_injective E.val.toLinearMap Subtype.val_injective
    order := A.order
    augmentationKernel_pow_succ := by
      apply le_bot_iff.mp
      intro x hx
      have h : E.val x ∈ RingHom.ker A.augmentation.toRingHom ^ (A.order + 1) :=
        Ideal.map_ker_pow_le_ker_pow (A.augmentation.comp E.val).toRingHom
          A.augmentation.toRingHom E.val.toRingHom (fun _ ↦ rfl) (A.order + 1)
          (Ideal.mem_map_of_mem E.val.toRingHom hx)
      rw [A.augmentationKernel_pow_succ, Ideal.mem_bot] at h
      exact Ideal.mem_bot.mpr (Subtype.ext h) }

/-- The inclusion `equalizerWeil f g ⟶ A`, with algebra map the subalgebra inclusion. -/
def equalizerWeilι {A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) : equalizerWeil f g ⟶ A :=
  let f' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map f).hom
  let g' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map g).hom
  homMk (AlgHom.equalizer f' g').val rfl

/-- `equalizerWeilι f g ≫ f = equalizerWeilι f g ≫ g`. -/
theorem equalizerWeilCondition {A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) :
    equalizerWeilι f g ≫ f = equalizerWeilι f g ≫ g := by
  apply hom_ext
  apply AlgHom.ext
  intro x
  exact x.2

/-- For `h : W ⟶ A` with `h ≫ f = h ≫ g`, the morphism `W ⟶ equalizerWeil f g` with algebra map
`w ↦ h w`. -/
def equalizerWeilLift {W A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) (h : W ⟶ A)
    (wh : h ≫ f = h ≫ g) : W ⟶ equalizerWeil f g :=
  let f' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map f).hom
  let g' : A.carrier →ₐ[𝕜] B.carrier := (forgetToCommAlgCat.map g).hom
  let h' : W.carrier →ₐ[𝕜] A.carrier := (forgetToCommAlgCat.map h).hom
  homMk (h'.codRestrict (AlgHom.equalizer f' g')
    (fun x => congrArg (fun q : W ⟶ B => (forgetToCommAlgCat.map q).hom x) wh))
    (augmentation_comm h)

/-- `equalizerWeilLift f g h wh ≫ equalizerWeilι f g = h`. -/
@[simp]
theorem equalizerWeilLift_ι {W A B : AugmentedWeilAlgebra.{u} 𝕜}
    (f g : A ⟶ B) (h : W ⟶ A) (wh : h ≫ f = h ≫ g) :
    equalizerWeilLift f g h wh ≫ equalizerWeilι f g = h := by
  apply hom_ext
  rfl

/-- Two morphisms `W ⟶ equalizerWeil f g` that agree after composition with
`equalizerWeilι f g` are equal. -/
theorem equalizerWeil_hom_ext {W A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B)
    {h k : W ⟶ equalizerWeil f g}
    (he : h ≫ equalizerWeilι f g = k ≫ equalizerWeilι f g) : h = k := by
  apply hom_ext
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun q : W ⟶ A => (forgetToCommAlgCat.map q).hom x) he

/-- The fork with point `equalizerWeil f g` and inclusion `equalizerWeilι f g`. -/
def equalizerWeilFork {A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) : Fork f g :=
  Fork.ofι (equalizerWeilι f g) (equalizerWeilCondition f g)

/-- `equalizerWeilFork f g` is an equalizer of `f` and `g`; the lift of a fork `s` is
`equalizerWeilLift f g s.ι s.condition`. -/
def equalizerWeilIsLimit {A B : AugmentedWeilAlgebra.{u} 𝕜} (f g : A ⟶ B) :
    IsLimit (equalizerWeilFork f g) :=
  Fork.IsLimit.mk _ (fun s => equalizerWeilLift f g s.ι s.condition)
    (fun s => equalizerWeilLift_ι f g s.ι s.condition)
    (fun s _m hm => equalizerWeil_hom_ext f g
      (hm.trans (equalizerWeilLift_ι f g s.ι s.condition).symm))

end AugmentedWeilAlgebra
