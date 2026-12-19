/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexIntrinsicRestrictionExactness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Discrete.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Non-surjective original object restriction can hide nonexactness

The actual unbounded integer complex has zero differential. A
two-object original family sequence has identity as first map at the
visible object and zero first map at the omitted object, with zero
second map everywhere. The first component is exact; the second has
nonzero middle object and both maps zero. Native assembly retains the
actual failure, while restriction to the first object hides it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeFunctorComplexNoncoveringExactnessControl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

abbrev C := ModuleCat.{0} ℤ
abbrev J := Discrete Bool
abbrev I := Discrete PUnit

/-- The original unbounded integer complex retains all integer degrees and zero differentials. -/
def originalComplex : CochainComplex C ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

/-- The original complex object is nonzero, as witnessed by its actual degree-zero unit. -/
theorem originalComplex_not_isZero : ¬ IsZero originalComplex := by
  intro h
  have hi : (𝟙 originalComplex) = (0 : originalComplex ⟶ originalComplex) :=
    h.eq_of_src _ _
  have hf := congrArg (fun f => f.f 0) hi
  have hx := congrArg (fun f : originalComplex.X 0 ⟶ originalComplex.X 0 =>
    f.hom (1 : ℤ)) hf
  change (1 : ℤ) = 0 at hx
  norm_num at hx

/-- The actual two-object complex family is the native constant functor. -/
abbrev originalFamily : J ⥤ CochainComplex C ℤ := (Functor.const J).obj originalComplex

/-- The original first map is identity at false and zero at true. -/
def firstMap : originalFamily ⟶ originalFamily :=
  Discrete.natTrans (fun j => if j.as then 0 else 𝟙 originalComplex)

/-- The original sequence retains the actual first map and zero second map. -/
def originalSequence : ShortComplex (J ⥤ CochainComplex C ℤ) :=
  ShortComplex.mk firstMap (0 : originalFamily ⟶ originalFamily) (by simp)

/-- The actual visible degreewise family row is exact. -/
theorem false_component_exact :
    (originalSequence.map ((evaluation J (CochainComplex C ℤ)).obj ⟨false⟩)).Exact := by
  apply (ShortComplex.exact_iff_epi _ (show
    (originalSequence.map ((evaluation J (CochainComplex C ℤ)).obj ⟨false⟩)).g = 0
      from rfl)).mpr
  change Epi (𝟙 originalComplex)
  infer_instance

/-- The actual omitted family row is nonexact, with nonzero original middle object. -/
theorem true_component_not_exact :
    ¬ (originalSequence.map ((evaluation J (CochainComplex C ℤ)).obj ⟨true⟩)).Exact := by
  intro h
  have hz := h.isZero_X₂ (show
    (originalSequence.map ((evaluation J (CochainComplex C ℤ)).obj ⟨true⟩)).f = 0
      from rfl) (show
    (originalSequence.map ((evaluation J (CochainComplex C ℤ)).obj ⟨true⟩)).g = 0
      from rfl)
  exact originalComplex_not_isZero hz

/-- The original two-object family sequence is nonexact before assembly. -/
theorem originalSequence_not_exact : ¬ originalSequence.Exact := by
  intro h
  exact true_component_not_exact
    ((ShortComplex.exact_iff_evaluations originalSequence).mp h ⟨true⟩)

/-- Actual native assembly preserves the original intrinsic nonexactness. -/
theorem assembled_originalSequence_not_exact :
    ¬ (originalSequence.map functorToComplexOfFunctors).Exact := by
  intro h
  exact originalSequence_not_exact ((ofFunctorShortComplex_exact_iff originalSequence).mp h)

/-- The actual original index functor selects only the false object. -/
def selectFalse : I ⥤ J := (Functor.const I).obj ⟨false⟩

/-- The actual original selection fails surjectivity of object coverage. -/
theorem selectFalse_not_surjective : ¬ Function.Surjective selectFalse.obj := by
  intro h
  obtain ⟨i, hi⟩ := h ⟨true⟩
  have hbool := congrArg Discrete.as hi
  change false = true at hbool
  cases hbool

/-- The actual selected original sequence is exact because every visible first map is identity. -/
theorem selectedSequence_exact :
    (originalSequence.map
      ((Functor.whiskeringLeft I J (CochainComplex C ℤ)).obj selectFalse)).Exact := by
  apply (ShortComplex.exact_iff_evaluations _).mpr
  intro i
  simpa only [] using false_component_exact

/-- Native assembly of the actual non-surjective restriction hides the original failure. -/
theorem selectedAssembly_exact :
    ((originalSequence.map
      ((Functor.whiskeringLeft I J (CochainComplex C ℤ)).obj selectFalse)).map
        functorToComplexOfFunctors).Exact :=
  (ofFunctorShortComplex_exact_iff _).mpr selectedSequence_exact

end NativeFunctorComplexNoncoveringExactnessControl
