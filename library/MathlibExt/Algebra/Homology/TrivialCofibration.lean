/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.SmallObject.CellularClass
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# Monomorphic quasi-isomorphisms of complexes

The monomorphisms of cochain complexes of an abelian category that are quasi-isomorphisms
(`trivCof`) are stable under retracts and cobase change, and, in a Grothendieck abelian category,
under coproducts and transfinite composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty

namespace MathlibExt.TrivialCofibration

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (C) in
/-- **Monomorphic quasi-isomorphisms.** The class of the morphisms of cochain complexes of an
abelian category that are both monomorphisms and quasi-isomorphisms. -/
def trivCof : MorphismProperty (CochainComplex C ℤ) :=
  monomorphisms _ ⊓ HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

instance instIsStableUnderRetractsTrivCof : (trivCof C).IsStableUnderRetracts := by
  unfold trivCof
  infer_instance

instance instRespectsIsoTrivCof : (trivCof C).RespectsIso := by
  unfold trivCof
  infer_instance

instance instIsStableUnderCobaseChangeTrivCof : (trivCof C).IsStableUnderCobaseChange :=
  IsStableUnderCobaseChange.mk' fun A B A' f g _ hf => by
    have hm : Mono f := hf.1
    have hq : QuasiIso f := hf.2
    have sq : IsPushout f g (pushout.inl f g) (pushout.inr f g) := IsPushout.of_hasPushout f g
    have hm' : Mono (pushout.inr f g) := inferInstance
    refine ⟨hm', ?_⟩
    have h1 : IsIso (cokernel.map f (pushout.inr f g) g (pushout.inl f g) sq.w) :=
      isIso_cokernel_map_of_isPushout sq.flip.flip
    have e := asIso (cokernel.map f (pushout.inr f g) g (pushout.inl f g) sq.w)
    have hS : ∀ {K L : CochainComplex C ℤ} (φ : K ⟶ L) [Mono φ],
        (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition _)).ShortExact := fun φ _ =>
      { exact := ShortComplex.exact_cokernel _
        mono_f := inferInstance
        epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
    refine (hS (pushout.inr f g)).quasiIso_f_iff.2 fun n => ?_
    exact ((hS f).quasiIso_f_iff.1 hq n).of_iso e

variable [IsGrothendieckAbelian.{w} C]

instance instIsStableUnderCoproductsTrivCof : IsStableUnderCoproducts.{w} (trivCof C) where
  isStableUnderCoproductsOfShape J := by
    apply IsStableUnderCoproductsOfShape.mk
    intro X₁ X₂ _ _ f hf
    have h2 : (monomorphisms (CochainComplex C ℤ)).IsStableUnderCoproductsOfShape J := inferInstance
    refine ⟨?_, ?_⟩
    · exact MorphismProperty.colimMap (W := monomorphisms (CochainComplex C ℤ)) _
        fun j => (hf j.as).1
    · have : HasColimitsOfShape (Discrete J) (CochainComplex C ℤ) := inferInstance
      have : HasColimitsOfShape (Discrete J) C := inferInstance
      have : HasExactColimitsOfShape (Discrete J) C := inferInstance
      exact CochainComplex.quasiIso_sigmaMap C X₁ X₂ f fun j => (hf j).2

instance instIsStableUnderTransfiniteCompositionTrivCof :
    IsStableUnderTransfiniteComposition.{w} (trivCof C) where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    have h1 : (HomologicalComplex.quasiIso C
        (ComplexShape.up ℤ)).IsStableUnderTransfiniteCompositionOfShape J := by
      apply IsStableUnderTransfiniteCompositionOfShape.of_isStableUnderColimitsOfShape
      intro J _ _ _ _
      have : IsFiltered J := inferInstance
      have : HasColimitsOfShape J (CochainComplex C ℤ) := HasColimitsOfShape.of_small.{w, w} _ J
      infer_instance
    refine ⟨fun A B f hf => ?_⟩
    obtain ⟨t⟩ := hf
    exact ⟨(monomorphisms (CochainComplex C ℤ)).transfiniteCompositionsOfShape_le J _
      ⟨t.ofLE inf_le_left⟩, (HomologicalComplex.quasiIso C
        (ComplexShape.up ℤ)).transfiniteCompositionsOfShape_le J _ ⟨t.ofLE inf_le_right⟩⟩

end MathlibExt.TrivialCofibration
