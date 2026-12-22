/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CycleSequence
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The actual injective resolution cut out of an acyclic cochain tail

Restricting a cochain complex to degrees `i, i + 1, ...` introduces no
shift signs. Its zero-degree cycles are the original cycles in degree `i`.
For a complex of injectives whose cohomology vanishes above `a`, the tail
starting at any `i ≥ a` is therefore an actual injective resolution of
those cycles. The augmentation and positive-degree comparisons are
constructed from native restriction and single-object maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C] (I : CochainComplex C ℤ)

/-- The unsigned actual tail of `I`, indexed by the nonnegative integers. -/
abbrev cycleTail (i : ℤ) : CochainComplex C ℕ :=
  I.restriction (ComplexShape.embeddingUpIntGE i)

/-- The zero-degree cycles of the actual tail are the original cycles. -/
def cycleTailCyclesIso (i : ℤ) : (cycleTail I i).cycles 0 ≅ I.cycles i :=
  I.restrictionCyclesIso (ComplexShape.embeddingUpIntGE i) 0 1 rfl
    (by simp [ComplexShape.embeddingUpIntGE])
    (by simp [ComplexShape.embeddingUpIntGE]) (by simp)

/-- The actual cycle augmentation of the unsigned tail. -/
def cycleTailAugmentation (i : ℤ) :
    (CochainComplex.single₀ C).obj (I.cycles i) ⟶ cycleTail I i :=
  (CochainComplex.fromSingle₀Equiv (cycleTail I i) (I.cycles i)).symm
    ⟨(cycleTailCyclesIso I i).inv ≫ (cycleTail I i).iCycles 0,
      by simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]⟩

/-- The tail augmentation retains the actual cycles inclusion in degree zero. -/
@[simp] lemma cycleTailAugmentation_f_zero (i : ℤ) :
    (cycleTailAugmentation I i).f 0 =
      (cycleTailCyclesIso I i).inv ≫ (cycleTail I i).iCycles 0 := by
  apply CochainComplex.fromSingle₀Equiv_symm_apply_f_zero

/-- The original term chart recovers the original degree-`i` cycle inclusion. -/
lemma cycleTailAugmentation_original_inclusion (i : ℤ) :
    (cycleTailAugmentation I i).f 0 ≫
        (I.restrictionXIso (ComplexShape.embeddingUpIntGE i)
          (i := 0) (i' := i) (by simp [ComplexShape.embeddingUpIntGE])).hom =
      I.iCycles i := by
  rw [cycleTailAugmentation_f_zero]
  dsimp only [cycleTailCyclesIso]
  rw [I.restrictionCyclesIso_inv_iCycles]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native positive-degree tail homology comparison, with the original
integer degree `i + p + 1` displayed explicitly. -/
def cycleTailPositiveHomologyIso (i : ℤ) (p : ℕ) :
    (cycleTail I i).homology (p + 1) ≅ I.homology (i + (p : ℤ) + 1) :=
  I.restrictionHomologyIso (ComplexShape.embeddingUpIntGE i) p (p + 1) (p + 2)
    (by simp) (by simp; omega)
    (i' := i + (p : ℤ)) (j' := i + (p : ℤ) + 1) (k' := i + (p : ℤ) + 2)
    (by simp [ComplexShape.embeddingUpIntGE])
    (by simp [ComplexShape.embeddingUpIntGE]; omega)
    (by simp [ComplexShape.embeddingUpIntGE]; omega)
    (by simp; omega) (by simp; omega)

/-- The tail augmentation is exact and monic at degree zero, without any
acyclicity or injectivity assumption on the original complex. -/
lemma cycleTailAugmentation_exact_mono (i : ℤ) :
    (ShortComplex.mk ((cycleTailAugmentation I i).f 0) ((cycleTail I i).d 0 1)
      (by rw [cycleTailAugmentation_f_zero];
          simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero])).Exact ∧
      Mono ((cycleTailAugmentation I i).f 0) := by
  let J := cycleTail I i
  let α := (cycleTailCyclesIso I i).inv ≫ J.iCycles 0
  have hα : α ≫ J.d 0 1 = 0 := by
    simp only [α, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hLift : J.liftCycles α 1 (by simp) hα = (cycleTailCyclesIso I i).inv := by
    apply (cancel_mono (J.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hIso : IsIso (J.liftCycles α 1 (by simp) hα) := by
    rw [hLift]
    infer_instance
  have h := (CochainComplex.isIso_liftCycles_iff J α hα).1 hIso
  simpa only [cycleTailAugmentation_f_zero] using h

variable [∀ j : ℤ, Injective (I.X j)]

/-- The actual tail of a termwise-injective complex is an injective
resolution of its initial cycles when the positive tail is acyclic. -/
def cycleTailInjectiveResolution (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (i : ℤ) (hi : a ≤ i) : InjectiveResolution (I.cycles i) where
  cocomplex := cycleTail I i
  injective p := by
    change Injective (I.X (i + (p : ℤ)))
    infer_instance
  hasHomology p := by infer_instance
  ι := cycleTailAugmentation I i
  quasiIso := by
    constructor
    intro p
    cases p with
    | zero =>
      apply (CochainComplex.quasiIsoAt₀_iff (cycleTailAugmentation I i)).2
      apply (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
        ((cycleTail I i).shape 0 0 (by decide))).2
      simpa only [HomologicalComplex.shortComplexFunctor', HomologicalComplex.comp_f] using
        cycleTailAugmentation_exact_mono I i
    | succ p =>
      have hSingle : ((CochainComplex.single₀ C).obj (I.cycles i)).ExactAt (p + 1) := by
        apply CochainComplex.exactAt_succ_single_obj
      apply (HomologicalComplex.quasiIsoAt_iff_exactAt (cycleTailAugmentation I i)
        (p + 1) hSingle).2
      apply ((cycleTail I i).exactAt_iff_isZero_homology (p + 1)).2
      exact (hI (i + (p : ℤ) + 1) (by omega)).of_iso
        (cycleTailPositiveHomologyIso I i p)

/-- The constructed resolution uses the actual unsigned tail complex. -/
lemma cycleTailInjectiveResolution_cocomplex (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j)) (i : ℤ) (hi : a ≤ i) :
    (cycleTailInjectiveResolution I a hI i hi).cocomplex = cycleTail I i := rfl

end CochainComplex.OrdinaryRightDerivedAmplitude
