/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExtTest.KTheory.Waldhausen.K0.BasicTests
import MathlibExt.CategoryTheory.Waldhausen.ArrowPushout
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Vertical kernels need not be additive on Waldhausen K₀

Take a cofiber sequence of arrows whose component rows are split. Its middle
vertical sends `(a, b)` to `((b, 0), (0, 0))`; the outer verticals are zero.
All three kernels are lines, so their classes violate the cofiber relation.
-/

open CategoryTheory Limits ZeroObject Waldhausen WaldhausenKTheory
open MathlibExtTest.WaldhausenK0

namespace MathlibExtTest.WaldhausenK0.VerticalKernel

noncomputable section

-- Reinstall the landed fixture's local mono/iso structure without changing it.
private local instance : WaldhausenCategoryWithoutGluing Vect :=
  MathlibExtTest.WaldhausenK0.instWaldhausenCategoryWithoutGluingVect

private local instance : HasZeroObject (Arrow Vect) := arrowHasZeroObject Vect

private theorem zeroLeft : IsZero ((0 : Arrow Vect).left) :=
  (isZero_zero Vect).of_iso (Arrow.leftFunc.mapIso
    ((isZero_zero (Arrow Vect)).iso (arrowZero_isZero Vect)))

private theorem zeroRight : IsZero ((0 : Arrow Vect).right) :=
  (isZero_zero Vect).of_iso (Arrow.rightFunc.mapIso
    ((isZero_zero (Arrow Vect)).iso (arrowZero_isZero Vect)))

private local instance : WaldhausenCategoryWithoutGluing (Arrow Vect) where
  cofibrations := arrowCofibrations Vect
  weakEquivalences := arrowWeakEquivalences Vect
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f :=
    ⟨mono_of_source_iso_zero f.left zeroLeft.isoZero,
      mono_of_source_iso_zero f.right zeroRight.isoZero⟩
  cofibration_pushout i hi _ g :=
    let P := ArrowPushoutPresentation.ofPointwiseCofibration i g hi
    ⟨P.apex, P.inl, P.inr, P.isPushout, P.inl_cofibration⟩

private abbrev pair (V W : Vect) : Vect := FGModuleCat.of ℚ (V × W)

private abbrev inFirst (V W : Vect) : V ⟶ pair V W :=
  FGModuleCat.ofHom (LinearMap.inl ℚ V W)

private abbrev inSecond (V W : Vect) : W ⟶ pair V W :=
  FGModuleCat.ofHom (LinearMap.inr ℚ V W)

private abbrev second (V W : Vect) : pair V W ⟶ W :=
  FGModuleCat.ofHom (LinearMap.snd ℚ V W)

private theorem inFirst_mono (V W : Vect) : Mono (inFirst V W) := by
  let F := forget₂ Vect (ModuleCat ℚ)
  have hmono : Mono (F.map (inFirst V W)) := (ModuleCat.mono_iff_injective _).mpr
    (fun _ _ h => congrArg Prod.fst h)
  exact F.mono_of_mono_map hmono

private theorem productPushout (V W O : Vect) (hO : IsZero O) :
    IsPushout (0 : V ⟶ O) (inFirst V W) (0 : O ⟶ W) (second V W) := by
  have comm : (0 : V ⟶ O) ≫ (0 : O ⟶ W) = inFirst V W ≫ second V W := by
    rw [zero_comp]
    apply FGModuleCat.hom_ext
    rfl
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
    (fun s => inSecond V W ≫ s.inr) (fun s => hO.eq_of_src _ _) ?_ ?_)
  · intro s
    have hz : inFirst V W ≫ s.inr = 0 := s.condition.symm.trans zero_comp
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (congrArg (fun f : V ⟶ s.pt => f.hom.hom) hz) x.1
    change s.inr.hom.hom (x.1, 0) = 0 at h
    change s.inr.hom.hom (0, x.2) = s.inr.hom.hom x
    calc
      _ = s.inr.hom.hom (x.1, 0) + s.inr.hom.hom (0, x.2) := by rw [h, zero_add]
      _ = _ := (map_add s.inr.hom.hom (x.1, 0) (0, x.2)).symm.trans (by simp)
  · intro s m _ hm
    have hs : inSecond V W ≫ second V W = 𝟙 W := by
      apply FGModuleCat.hom_ext
      rfl
    rw [← hm, ← Category.assoc, hs, Category.id_comp]

private abbrev line : Vect := FGModuleCat.of ℚ ℚ
private abbrev plane : Vect := pair line line
private abbrev space : Vect := pair plane plane

private abbrev outside : Arrow Vect := Arrow.mk (0 : line ⟶ plane)

private abbrev middle : Arrow Vect := Arrow.mk (show plane ⟶ space from FGModuleCat.ofHom
  ((LinearMap.inl ℚ plane plane).comp ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ))))

private def i : outside ⟶ middle := Arrow.homMk (inFirst line line) (inFirst plane plane) (by
  apply FGModuleCat.hom_ext
  rfl)

private def q : middle ⟶ outside := Arrow.homMk (second line line) (second plane plane) (by
  apply FGModuleCat.hom_ext
  rfl)

private theorem actualCofiber : IsCofibrationSequence i q := by
  have hi : IsCofibration i := by
    change Mono (inFirst line line) ∧ Mono (inFirst plane plane)
    exact ⟨inFirst_mono line line, inFirst_mono plane plane⟩
  let toZero : outside ⟶ (0 : Arrow Vect) := Arrow.homMk 0 0 (by rw [zero_comp, comp_zero])
  let fromZero : (0 : Arrow Vect) ⟶ outside := Arrow.homMk 0 0 (by rw [zero_comp, comp_zero])
  let P : ArrowPushoutPresentation Vect i toZero :=
    { apex := outside
      inl := fromZero
      inr := q
      isPushout_left := productPushout line line _ zeroLeft
      isPushout_right := productPushout plane plane _ zeroRight
      inl_cofibration := ⟨mono_of_source_iso_zero fromZero.left zeroLeft.isoZero,
        mono_of_source_iso_zero fromZero.right zeroRight.isoZero⟩ }
  exact ⟨hi, toZero, fromZero, P.isPushout⟩

private abbrev verticalKernel (X : Arrow Vect) : Vect :=
  FGModuleCat.of ℚ ↥X.hom.hom.hom.ker

private theorem kernelRankOutside : Module.finrank ℚ (verticalKernel outside) = 1 := by
  change Module.finrank ℚ ↥(0 : ℚ →ₗ[ℚ] (ℚ × ℚ)).ker = 1
  rw [LinearMap.ker_zero, finrank_top, Module.finrank_self]

private theorem kernelRankMiddle : Module.finrank ℚ (verticalKernel middle) = 1 := by
  let f : ℚ →ₗ[ℚ] (verticalKernel middle : Type) :=
    (LinearMap.inl ℚ ℚ ℚ).codRestrict _ (fun _ => rfl)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact congrArg (fun v : verticalKernel middle => v.1.1) h
    · intro y
      have hy : middle.hom.hom.hom y.1 = 0 := LinearMap.mem_ker.mp y.2
      have hy' : y.1.2 = 0 := by
        exact congrArg (fun x : (ℚ × ℚ) × (ℚ × ℚ) => x.1.1) hy
      exact ⟨y.1.1, Subtype.ext (Prod.ext rfl hy'.symm)⟩
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self]

private theorem dimMk (V : Vect) :
    dimensionLift (K0.mk V) = (Module.finrank ℚ V : ℤ) := by
  rw [dimensionLift, K0.lift_mk]
  rfl

/-- The middle vertical kernel class is not the sum of the end kernel classes. -/
private theorem kernelClassesNotAdditive :
    (K0.mk (verticalKernel middle) : K0 Vect) ≠
      K0.mk (verticalKernel outside) + K0.mk (verticalKernel outside) := by
  intro h
  have hr := congrArg (fun x => dimensionLift x) h
  simp only [map_add, dimMk, kernelRankOutside, kernelRankMiddle] at hr
  norm_num at hr

/-- No additive map on the arrow-category K₀ sends each arrow class to the
class of the kernel of its vertical map. It already fails on `i` and `q`. -/
private theorem noVerticalKernelMap :
    ¬ ∃ F : K0 (Arrow Vect) →+ K0 Vect,
      ∀ X : Arrow Vect, F (K0.mk X) = K0.mk (verticalKernel X) := by
  rintro ⟨F, hF⟩
  have h := congrArg (fun x => F x) (K0.mk_eq_of_cofibrationSequence actualCofiber)
  simp only [map_add, hF] at h
  exact kernelClassesNotAdditive h

end

end MathlibExtTest.WaldhausenK0.VerticalKernel
