/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-! # The universal property of split Waldhausen K₀ -/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe v u w

namespace WaldhausenKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [WaldhausenCategoryWithoutGluing C]

/-- The class of an actual binary biproduct is the sum of the two summand classes. -/
lemma K0.mk_biprod (X Z : C) [HasBinaryBiproduct X Z] :
    (K0.mk (X ⊞ Z) : K0 C) = K0.mk X + K0.mk Z := by
  have hSum : IsPushout (0 : (0 : C) ⟶ X) (0 : (0 : C) ⟶ Z)
      (biprod.inl : X ⟶ X ⊞ Z) (biprod.inr : Z ⟶ X ⊞ Z) := by
    apply IsPushout.mk'
    · exact (isZero_zero C).eq_of_src _ _
    · intro T a b ha hb
      exact biprod.hom_ext' a b ha hb
    · intro T a b _
      exact ⟨biprod.desc a b, biprod.inl_desc _ _, biprod.inr_desc _ _⟩
  have hInl : IsCofibration (biprod.inl : X ⟶ X ⊞ Z) :=
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout hSum
      (WaldhausenCategoryWithoutGluing.zero_isCofibration Z _)
  have hQuot : IsPushout (0 : X ⟶ (0 : C)) (biprod.inl : X ⟶ X ⊞ Z)
      (0 : (0 : C) ⟶ Z) (biprod.snd : X ⊞ Z ⟶ Z) := by
    apply IsPushout.mk'
    · simp only [zero_comp, biprod.inl_snd]
    · intro T a b _ hab
      simpa only [← Category.assoc, biprod.inr_snd, Category.id_comp] using
        congrArg (fun f : X ⊞ Z ⟶ T => (biprod.inr : Z ⟶ X ⊞ Z) ≫ f) hab
    · intro T a b hab
      refine ⟨(biprod.inr : Z ⟶ X ⊞ Z) ≫ b, (isZero_zero C).eq_of_src _ _, ?_⟩
      apply biprod.hom_ext'
      · simpa only [← Category.assoc, biprod.inl_snd, zero_comp] using hab
      · simp only [← Category.assoc, biprod.inr_snd, Category.id_comp]
  exact K0.mk_eq_of_cofibrationSequence
    ⟨hInl, (0 : X ⟶ (0 : C)), (0 : (0 : C) ⟶ Z), hQuot⟩

variable [HasBinaryBiproducts C] {A : Type w} [AddCommGroup A]

/-- If weak equivalences connect isomorphic objects and each cofiber sequence has middle term
isomorphic to the biproduct of its ends, functions on isomorphism classes lift uniquely to
`K0` exactly when they preserve biproduct sums. No separate zero-preservation hypothesis is
needed. In particular, compatible splittings of the cofiber sequences provide the required
object isomorphisms; the equations for the legs are not needed at the level of classes. -/
lemma K0.existsUnique_lift_iff_biprod
    (hweak : ∀ {X Y : C} (f : X ⟶ Y), IsWeakEquivalence f → Nonempty (X ≅ Y))
    (hMiddle : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z),
      IsCofibrationSequence i p → Nonempty (Y ≅ X ⊞ Z))
    (φ : Skeleton C → A) :
    (∃! F : K0 C →+ A, ∀ X : C, F (K0.mk X) = φ (toSkeleton X)) ↔
      ∀ X Z : C, φ (toSkeleton (X ⊞ Z)) = φ (toSkeleton X) + φ (toSkeleton Z) := by
  constructor
  · rintro ⟨F, hF, _⟩ X Z
    rw [← hF, ← hF, ← hF, K0.mk_biprod, map_add]
  · intro hadd
    have hφ_we : ∀ {X Y : C} (f : X ⟶ Y), IsWeakEquivalence f →
        φ (toSkeleton X) = φ (toSkeleton Y) := fun f h =>
      congrArg φ (Quotient.sound (hweak f h))
    have hφ_cofib : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z),
        IsCofibrationSequence i p →
          φ (toSkeleton Y) = φ (toSkeleton X) + φ (toSkeleton Z) := by
      intro X Y Z i p h
      have he : toSkeleton Y = toSkeleton (X ⊞ Z) := Quotient.sound (hMiddle i p h)
      exact (congrArg φ he).trans (hadd X Z)
    refine ⟨K0.lift φ hφ_we hφ_cofib, K0.lift_mk φ hφ_we hφ_cofib, ?_⟩
    intro F hF
    exact K0.lift_unique φ hφ_we hφ_cofib F hF

end WaldhausenKTheory
