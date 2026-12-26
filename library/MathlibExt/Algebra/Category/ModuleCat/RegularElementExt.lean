/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentation
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# First Ext from a principal right quotient

Let R be an arbitrary ring and a a left-regular element. The right-module
presentation R --a·→ R → R/aR is the degree-zero and degree-one part of
the projective presentation resolution of the principal right quotient.

For every right R-module M, evaluation at one identifies Hom_R(R,M) with
the additive group of M. Precomposition with left multiplication by a
then acts as right multiplication by a on M. Consequently
Ext¹_right-R(R/aR,M) is the additive cokernel of m ↦ m*a.

The coefficient action need not be right R-linear, so its cokernel is
taken in abelian groups. The comparison sends the Yoneda pushout class
associated to m to its additive cokernel class. It requires neither
centrality of a nor injectivity or flatness of M.

The common carrier is max(u,v), where u is the ring universe. The
independent-world factory lifts a coefficient in universe w to
max(u,w,t), with arbitrary additional lift height t. The native small
Ext instance for modules keeps Ext and the cokernel in that carrier.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian Limits

universe u v w t

namespace ModuleCat.RegularElement

variable (R : Type u) [Ring R]

/-- Right multiplication by a on an arbitrary right R-module, as an
additive map. In left Rᵐᵒᵖ-module notation it is m ↦ op(a) • m. -/
abbrev coefficientRightAction (a : R) (M : ModuleCat.{w} Rᵐᵒᵖ) : M →+ M :=
  DistribSMul.toAddMonoidHom M (MulOpposite.op a)

/-- The additive cokernel of right multiplication by a on M. -/
abbrev coefficientRightCokernel (a : R) (M : ModuleCat.{w} Rᵐᵒᵖ) : AddCommGrpCat.{w} :=
  cokernel (AddCommGrpCat.ofHom (coefficientRightAction R a M))

/-- A right R-linear coefficient map induces a map between additive
cokernels of right multiplication by a. -/
def coefficientRightCokernelMap (a : R) {M M' : ModuleCat.{w} Rᵐᵒᵖ} (g : M ⟶ M') :
    coefficientRightCokernel R a M ⟶ coefficientRightCokernel R a M' := by
  let G := forget₂ (ModuleCat.{w} Rᵐᵒᵖ) AddCommGrpCat.{w}
  refine cokernel.map _ _ (G.map g) (G.map g) ?_
  apply AddCommGrpCat.ext
  intro m
  change MulOpposite.op a • g.hom m = g.hom (MulOpposite.op a • m)
  exact (g.hom.map_smul (MulOpposite.op a) m).symm

/-- The coefficient cokernel map retains the original coefficient map
on representatives. -/
@[reassoc]
theorem coefficientRightCokernelMap_π
    (a : R) {M M' : ModuleCat.{w} Rᵐᵒᵖ} (g : M ⟶ M') :
    cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) ≫
        coefficientRightCokernelMap R a g =
      (forget₂ (ModuleCat.{w} Rᵐᵒᵖ) AddCommGrpCat.{w}).map g ≫
        cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M')) := by
  simp only [coefficientRightCokernelMap, cokernel.π_desc]

section CommonCarrier

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- A coefficient m determines the right-linear map R → M with value m
at one. On the lifted regular right carrier its value is x.down • m. -/
def regularHomFrom (m : M) : rightRegular.{u, v} R ⟶ M :=
  ModuleCat.ofHom
    (((LinearMap.ringLmapEquivSelf Rᵐᵒᵖ ℕ M).symm m).comp
      (ULift.moduleEquiv : rightRegular.{u, v} R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ).toLinearMap)

/-- The regular right-module map with value m at one has its expected
right-module scalar coordinate. -/
@[simp]
theorem regularHomFrom_apply (m : M) (x : rightRegular.{u, v} R) :
    (regularHomFrom R M m).hom x = x.down • m := rfl

/-- Evaluation at one identifies Hom from the regular right module with
the additive coefficient group. This imposes no commutativity on R. -/
def regularHomEquiv : (rightRegular.{u, v} R ⟶ M) ≃+ M where
  toFun f := f.hom (ULift.up (1 : Rᵐᵒᵖ))
  invFun := regularHomFrom R M
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x.down • f.hom (ULift.up (1 : Rᵐᵒᵖ)) = f.hom x
    calc
      _ = f.hom (x.down • (ULift.up (1 : Rᵐᵒᵖ) : rightRegular.{u, v} R)) :=
        (f.hom.map_smul x.down _).symm
      _ = f.hom x := congrArg f.hom (by
        apply ULift.ext
        exact mul_one x.down)
  right_inv m := by
    change (1 : Rᵐᵒᵖ) • m = m
    exact one_smul Rᵐᵒᵖ m
  map_add' _ _ := rfl

/-- Precomposition by the regular right-module differential becomes
the additive right coefficient action under evaluation at one. -/
theorem regularHomEquiv_leftMultiplication
    (a : R) (f : rightRegular.{u, v} R ⟶ M) :
    regularHomEquiv R M (leftMultiplication.{u, v} R a ≫ f) =
      coefficientRightAction R a M (regularHomEquiv R M f) := by
  change f.hom (ULift.up ((1 : Rᵐᵒᵖ) * MulOpposite.op a)) =
    MulOpposite.op a • f.hom (ULift.up (1 : Rᵐᵒᵖ))
  rw [one_mul]
  have h :
      (ULift.up (MulOpposite.op a) : rightRegular.{u, v} R) =
        MulOpposite.op a • (ULift.up (1 : Rᵐᵒᵖ) : rightRegular.{u, v} R) := by
    apply ULift.ext
    exact (mul_one (MulOpposite.op a)).symm
  rw [h, f.hom.map_smul]

/-- The native degree-zero Ext group from the regular right module is
the additive coefficient group, by ordinary Hom evaluation at one. -/
def regularExtZeroIso :
    AddCommGrpCat.of (Ext.{max u v} (rightRegular.{u, v} R) M 0) ≅
      (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).obj M :=
  (Ext.addEquiv₀.trans (regularHomEquiv R M)).toAddCommGrpIso

/-- The degree-zero comparison sends the class of a right-linear map to
its value at one. -/
@[simp]
theorem regularExtZeroIso_mk₀ (f : rightRegular.{u, v} R ⟶ M) :
    (regularExtZeroIso R M).hom.hom (Ext.mk₀ f) = f.hom (ULift.up (1 : Rᵐᵒᵖ)) :=
  congrArg (fun g : rightRegular.{u, v} R ⟶ M =>
    g.hom (ULift.up (1 : Rᵐᵒᵖ))) (Ext.addEquiv₀.right_inv f)

/-- For left-regular a, the degree-zero Ext arrow of its short exact right-quotient
presentation becomes right multiplication by a on M. Its target is an additive group. -/
@[reassoc]
theorem regularExtZeroIso_leftMultiplication (a : R) (ha : IsLeftRegular a) :
    ((sequence_shortExact.{u, v} R a ha).extPresentationSequence M).f ≫
        (regularExtZeroIso R M).hom =
      (regularExtZeroIso R M).hom ≫
        AddCommGrpCat.ofHom (coefficientRightAction R a M) := by
  apply AddCommGrpCat.ext
  intro e
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (rightRegular.{u, v} R) M).2 e
  change (regularExtZeroIso R M).hom.hom
      ((Ext.mk₀ (leftMultiplication.{u, v} R a)).comp (Ext.mk₀ f) (zero_add 0)) =
    coefficientRightAction R a M ((regularExtZeroIso R M).hom.hom (Ext.mk₀ f))
  rw [Ext.mk₀_comp_mk₀, regularExtZeroIso_mk₀, regularExtZeroIso_mk₀]
  exact regularHomEquiv_leftMultiplication R M a f

/-- For an arbitrary ring R and a left-regular a, first Ext from the
principal right quotient R/aR to M is the additive cokernel of m ↦ m*a.
The two free regular objects in the shared presentation supply the
projectivity; there is no coefficient-injectivity or flatness premise. -/
def quotientExtOneIso (a : R) (ha : IsLeftRegular a) :
    AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R a) M 1) ≅
      coefficientRightCokernel R a M := by
  letI : Projective (sequence.{u, v} R a).X₂ :=
    (projectiveResolution.{u, v} R a ha).projective 0
  let hS := sequence_shortExact.{u, v} R a ha
  let E := regularExtZeroIso R M
  exact (hS.extPresentationCokernelIso M).symm ≪≫
    cokernel.mapIso (hS.extPresentationSequence M).f
      (AddCommGrpCat.ofHom (coefficientRightAction R a M)) E E
      (regularExtZeroIso_leftMultiplication R M a ha)

/-- For a left-regular element a, push out the short exact presentation
R --a·→ R → R/aR along the right-linear map with value m at one.
The resulting Yoneda extension is the Ext¹ class represented by m. -/
def quotientExtOneClass (a : R) (ha : IsLeftRegular a) (m : M) :
    Ext.{max u v} (quotient.{u, v} R a) M 1 :=
  (sequence_shortExact.{u, v} R a ha).extClass.comp
    (Ext.mk₀ (regularHomFrom R M m)) (add_zero 1)

/-- For left-regular a, the first Ext comparison for its short exact presentation
sends the Yoneda pushout represented by m to the additive coefficient cokernel class of m. -/
theorem quotientExtOneIso_class (a : R) (ha : IsLeftRegular a) (m : M) :
    (quotientExtOneIso R M a ha).hom.hom (quotientExtOneClass R M a ha m) =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m := by
  letI : Projective (sequence.{u, v} R a).X₂ :=
    (projectiveResolution.{u, v} R a ha).projective 0
  let hS := sequence_shortExact.{u, v} R a ha
  let C := hS.extPresentationCokernelIso M
  let E := regularExtZeroIso R M
  let K := cokernel.mapIso (hS.extPresentationSequence M).f
    (AddCommGrpCat.ofHom (coefficientRightAction R a M)) E E
    (regularExtZeroIso_leftMultiplication R M a ha)
  let x := (cokernel.π (hS.extPresentationSequence M).f).hom
    (Ext.mk₀ (regularHomFrom R M m))
  have hx : C.hom.hom x = quotientExtOneClass R M a ha m :=
    hS.extPresentationCokernelIso_apply M (Ext.mk₀ (regularHomFrom R M m))
  have hcx : C.inv.hom (quotientExtOneClass R M a ha m) = x :=
    (congrArg C.inv.hom hx.symm).trans (ConcreteCategory.congr_hom C.hom_inv_id x)
  have hK :
      cokernel.π (hS.extPresentationSequence M).f ≫ K.hom =
        E.hom ≫ cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) := by
    dsimp only [K, cokernel.mapIso, cokernel.map]
    exact cokernel.π_desc _ _ _
  change K.hom.hom (C.inv.hom (quotientExtOneClass R M a ha m)) = _
  rw [hcx]
  have h := ConcreteCategory.congr_hom hK (Ext.mk₀ (regularHomFrom R M m))
  change K.hom.hom x =
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom
      ((regularExtZeroIso R M).hom.hom (Ext.mk₀ (regularHomFrom R M m))) at h
  rw [regularExtZeroIso_mk₀, regularHomFrom_apply, one_smul] at h
  exact h

/-- For left-regular a, the inverse Ext comparison of its short exact presentation
sends the additive cokernel representative m to its prescribed Yoneda pushout class. -/
theorem quotientExtOneIso_inv_mk (a : R) (ha : IsLeftRegular a) (m : M) :
    (quotientExtOneIso R M a ha).inv.hom
        ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m) =
      quotientExtOneClass R M a ha m := by
  rw [← quotientExtOneIso_class R M a ha m]
  exact ConcreteCategory.congr_hom (quotientExtOneIso R M a ha).hom_inv_id _

end CommonCarrier

/-- For a left-regular element a, lift a right coefficient M in universe w
to T=max(u,w,t). First Ext from the principal right quotient R/aR at that same
height is the additive cokernel of right multiplication by a on the lifted M.
The ring and original coefficient universes are independent. -/
def quotientExtOneIsoAt (a : R) (ha : IsLeftRegular a) (M : ModuleCat.{w} Rᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ
    AddCommGrpCat.of
      (Ext.{max u w t} (quotient.{u, max w t} R a) (L.obj M) 1) ≅
        coefficientRightCokernel R a (L.obj M) :=
  quotientExtOneIso.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} Rᵐᵒᵖ).obj M) a ha

end ModuleCat.RegularElement
