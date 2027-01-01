/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import MathlibExt.CategoryTheory.Waldhausen.ArrowPushout
public import MathlibExt.KTheory.Waldhausen.K0.WaldhausenExactFunctor
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.Tactic.Abel

/-!
# The index of an arrow in native Waldhausen K₀

In an abelian category with monomorphisms as cofibrations, the two cofiber sequences
of the image factorization identify the difference of the kernel and cokernel classes
with the difference of the source and target classes. On the category of all arrows
with pointwise cofibrations and pointwise isomorphisms, this difference is induced by the
two exact evaluations. Neither kernel nor cokernel is required to be exact.
-/

public section

open CategoryTheory Limits ZeroObject CategoryTheory.Waldhausen

universe v u

namespace WaldhausenKTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [WaldhausenCategoryWithoutGluing C]

private theorem cofiber_of_isCokernel {A B Q : C} {i : A ⟶ B} {q : B ⟶ Q}
    (hi : IsCofibration i) {w : i ≫ q = 0}
    (hq : IsColimit (CokernelCofork.ofπ q w)) : IsCofibrationSequence i q := by
  refine ⟨hi, 0, 0, ?_⟩
  have comm : (0 : A ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ Q) = i ≫ q := by simp [w]
  have vanishes (s : PushoutCocone (0 : A ⟶ (0 : C)) i) : i ≫ s.inr = 0 := by
    rw [← s.condition, zero_comp]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
    (fun s => (CokernelCofork.IsColimit.desc' hq s.inr (vanishes s)).1) ?_ ?_ ?_)
  · intro s
    exact (isZero_zero C).eq_of_src _ _
  · intro s
    exact (CokernelCofork.IsColimit.desc' hq s.inr (vanishes s)).2
  · intro s m _ hm
    apply Cofork.IsColimit.hom_ext hq
    exact hm.trans (CokernelCofork.IsColimit.desc' hq s.inr (vanishes s)).2.symm

/-- The kernel-minus-cokernel class is the source-minus-target class. Only the inclusion
of monomorphisms among the cofibrations is needed. -/
theorem K0.mk_kernel_sub_mk_cokernel
    (mono_cof : ∀ {A B : C} (i : A ⟶ B), Mono i → IsCofibration i)
    {X Y : C} (f : X ⟶ Y) :
    K0.mk (kernel f) - K0.mk (cokernel f) = K0.mk X - K0.mk Y := by
  have hπ : cokernel.π (kernel.ι f) ≫ (Abelian.coimageIsoImage f).hom =
      Abelian.factorThruImage f := by
    simp [Abelian.coimageImageComparison]
  have w : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← hπ, ← Category.assoc, cokernel.condition, zero_comp]
  have hq : IsColimit (CokernelCofork.ofπ (Abelian.factorThruImage f) w) :=
    IsColimit.ofIsoColimit (cokernelIsCokernel (kernel.ι f))
      (Cofork.ext (Abelian.coimageIsoImage f) hπ)
  have h₁ : K0.mk X = K0.mk (kernel f) + K0.mk (Abelian.image f) :=
    K0.mk_eq_of_cofibrationSequence
      (cofiber_of_isCokernel (mono_cof (kernel.ι f) inferInstance) hq)
  have h₂ : K0.mk Y = K0.mk (Abelian.image f) + K0.mk (cokernel f) :=
    K0.mk_eq_of_cofibrationSequence
      (cofiber_of_isCokernel (mono_cof (Abelian.image.ι f) inferInstance)
        (Abelian.epiIsCokernelOfKernel
          (KernelFork.ofι (kernel.ι (cokernel.π f)) (kernel.condition _))
          (kernelIsKernel (cokernel.π f))))
  rw [h₁, h₂]
  abel

attribute [local instance] arrowHasZeroObject

omit [WaldhausenCategoryWithoutGluing C] in
private theorem isZero_arrow_left {X : Arrow C} (h : IsZero X) : IsZero X.left :=
  (isZero_zero C).of_iso (Arrow.leftFunc.mapIso (h.iso (arrowZero_isZero C)))

omit [WaldhausenCategoryWithoutGluing C] in
private theorem isZero_arrow_right {X : Arrow C} (h : IsZero X) : IsZero X.right :=
  (isZero_zero C).of_iso (Arrow.rightFunc.mapIso (h.iso (arrowZero_isZero C)))

private theorem cofibration_from_isZero {A B : C} (hA : IsZero A) (f : A ⟶ B) :
    IsCofibration f := by
  let e := hA.isoZero
  let p := (isZero_zero C).to_ B
  have h := (WaldhausenCategoryWithoutGluing.cofibrations (C := C)).comp_mem e.hom p
    ((WaldhausenCategoryWithoutGluing.cofibrations (C := C)).of_isIso e.hom)
    (WaldhausenCategoryWithoutGluing.zero_isCofibration B p)
  rw [hA.eq_of_src (e.hom ≫ p) f] at h
  exact h

private abbrev pointwiseIsomorphisms (C : Type u) [Category.{v} C] :
    MorphismProperty (Arrow C) :=
  ((MorphismProperty.isomorphisms C).inverseImage Arrow.leftFunc) ⊓
    ((MorphismProperty.isomorphisms C).inverseImage Arrow.rightFunc)

/-- The pointwise native Waldhausen dictionary on all arrows. Cofibrations are
pointwise base cofibrations; weak equivalences are isomorphisms in both components. -/
@[instance_reducible]
noncomputable def pointwiseArrowWaldhausen (C : Type u) [Category.{v} C] [Abelian C]
    [WaldhausenCategoryWithoutGluing C] : WaldhausenCategoryWithoutGluing (Arrow C) where
  cofibrations := arrowCofibrations C
  weakEquivalences := pointwiseIsomorphisms C
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f :=
    ⟨cofibration_from_isZero (isZero_arrow_left (isZero_zero (Arrow C))) f.left,
      cofibration_from_isZero (isZero_arrow_right (isZero_zero (Arrow C))) f.right⟩
  cofibration_pushout i hi _ f := by
    let P := ArrowPushoutPresentation.ofPointwiseCofibration i f hi
    exact ⟨P.apex, P.inl, P.inr, P.isPushout, P.inl_cofibration⟩

attribute [local instance] pointwiseArrowWaldhausen

/-- A square is a cofibration precisely when both components are base cofibrations. -/
theorem pointwiseArrow_isCofibration_iff {X Y : Arrow C} (s : X ⟶ Y) :
    IsCofibration s ↔ IsCofibration s.left ∧ IsCofibration s.right :=
  Iff.rfl

/-- A square is a weak equivalence precisely when both components are isomorphisms. -/
theorem pointwiseArrow_isWeakEquivalence_iff {X Y : Arrow C} (s : X ⟶ Y) :
    IsWeakEquivalence s ↔ IsIso s.left ∧ IsIso s.right :=
  Iff.rfl

/-- Source evaluation is exact for the pointwise Waldhausen dictionary. -/
theorem arrowLeft_isWaldhausenExact : (Arrow.leftFunc : Arrow C ⥤ C).IsWaldhausenExact where
  map_isZero := isZero_arrow_left
  map_cofibration _ h := h.1
  map_weakEquivalence s h := by
    let _ : IsIso s.left := h.1
    exact WaldhausenCategoryWithoutGluing.weakEquivalences.of_isIso s.left
  map_pushout _ _ _ _ _ h := h.map Arrow.leftFunc

/-- Target evaluation is exact for the pointwise Waldhausen dictionary. -/
theorem arrowRight_isWaldhausenExact : (Arrow.rightFunc : Arrow C ⥤ C).IsWaldhausenExact where
  map_isZero := isZero_arrow_right
  map_cofibration _ h := h.2
  map_weakEquivalence s h := by
    let _ : IsIso s.right := h.2
    exact WaldhausenCategoryWithoutGluing.weakEquivalences.of_isIso s.right
  map_pushout _ _ _ _ _ h := h.map Arrow.rightFunc

/-- The difference of the actual source and target evaluation maps on Waldhausen K₀. -/
noncomputable def K0.arrowIndex : K0 (Arrow C) →+ K0 C :=
  K0.mapOfWaldhausenExact Arrow.leftFunc arrowLeft_isWaldhausenExact -
    K0.mapOfWaldhausenExact Arrow.rightFunc arrowRight_isWaldhausenExact

/-- On the class of an arrow, the index is its source class minus its target class. -/
@[simp] theorem K0.arrowIndex_mk (f : Arrow C) :
    K0.arrowIndex (K0.mk f) = K0.mk f.left - K0.mk f.right := by
  simp [K0.arrowIndex]

/-- The index of the actual arrow class is its kernel class minus its cokernel class. -/
theorem K0.arrowIndex_mk_eq_kernel_sub_cokernel
    (mono_cof : ∀ {A B : C} (i : A ⟶ B), Mono i → IsCofibration i) (f : Arrow C) :
    K0.arrowIndex (K0.mk f) = K0.mk (kernel f.hom) - K0.mk (cokernel f.hom) :=
  (K0.arrowIndex_mk f).trans (K0.mk_kernel_sub_mk_cokernel mono_cof f.hom).symm

end WaldhausenKTheory
