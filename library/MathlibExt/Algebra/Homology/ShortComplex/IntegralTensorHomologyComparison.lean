/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonObstruction
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonZeroMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Tactic

/-!
# A nonflat tensor coefficient creates new homology cycles

The actual integral short complex `0 → ℤ → ℤ`, with last map multiplication
by two, has zero homology. Tensoring with `ZMod 2` is right exact and maps
that last map to zero. The image homology is the actual tensor middle
object, whose native right-unitor chart reads the unit residue. The general
comparison is consequently zero and fails to be epic. No flatness or
nonzero image-homology premise is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

namespace CategoryTheory.ShortComplex.IntegralTensorComparison

local notation "C" => ModuleCat.{0} ℤ

/-- The integral rank-one tensor unit used by the actual scalar short complexes. -/
abbrev rankOne : C := 𝟙_ C

/-- The actual two-residue module, with its native integral module structure. -/
abbrev residueTwo : C := ModuleCat.of ℤ (ZMod 2)

/-- Native tensoring by the residue module is the actual coefficient functor. -/
abbrev tensorTwo : C ⥤ C := MonoidalCategory.tensorLeft residueTwo

/-- The native closed structure makes tensoring right exact. -/
instance tensorTwo_preservesFiniteColimits : PreservesFiniteColimits tensorTwo := by
  infer_instance

/-- The native tensor functor is additive on actual module maps. -/
instance tensorTwo_additive : tensorTwo.Additive := by
  infer_instance

/-- The actual scalar short complex has zero first map and integral scalar last map. -/
def scalarShortComplex (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (0 : (0 : C) ⟶ rankOne) ((n : ℤ) • 𝟙 rankOne) (by simp)

/-- The original multiplication-by-two morphism on the integral rank-one object is monic. -/
lemma scalarTwo_mono : Mono (scalarShortComplex 2).g := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- The actual original scalar-two short complex is exact. -/
lemma scalarTwo_exact : (scalarShortComplex 2).Exact :=
  (ShortComplex.exact_iff_mono (S := scalarShortComplex 2) rfl).2 scalarTwo_mono

/-- Original scalar-two homology is zero by the earned exactness of the native short complex. -/
lemma scalarTwo_homology_isZero : IsZero (scalarShortComplex 2).homology :=
  scalarTwo_exact.isZero_homology

/-- The mapped first differential remains the original zero module map. -/
lemma mapped_scalar_first_zero (n : ℤ) : ((scalarShortComplex n).map tensorTwo).f = 0 := by
  change tensorTwo.map (0 : (0 : C) ⟶ rankOne) = 0
  exact tensorTwo.map_zero

/-- Scalar two kills every actual residue in the tensor coefficient module. -/
lemma two_smul_residue (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  norm_num [zsmul_eq_mul]

/-- The native tensor right-unitor chart detects the zero mapped scalar-two differential. -/
lemma mapped_scalar_two_last_zero : ((scalarShortComplex 2).map tensorTwo).g = 0 := by
  change tensorTwo.map ((2 : ℤ) • 𝟙 rankOne) = 0
  rw [Functor.map_zsmul, Functor.map_id]
  apply (cancel_mono (ρ_ residueTwo).hom).mp
  simp only [Preadditive.zsmul_comp, Category.id_comp, zero_comp]
  apply ModuleCat.hom_ext
  intro x
  change (2 : ℤ) • (ρ_ residueTwo).hom x = 0
  exact two_smul_residue _

/-- The actual image homology is the residue module through zero-map and tensor-unit charts. -/
def tensorTwoHomologyIso : ((scalarShortComplex 2).map tensorTwo).homology ≅ residueTwo :=
  homologyMiddleIsoOfZeros ((scalarShortComplex 2).map tensorTwo)
    (mapped_scalar_first_zero 2) mapped_scalar_two_last_zero ≪≫ ρ_ residueTwo

/-- The actual residue class is represented through the inverse native homology chart. -/
def tensorTwoHomologyClass (x : ZMod 2) : ((scalarShortComplex 2).map tensorTwo).homology :=
  tensorTwoHomologyIso.inv x

/-- The native image-homology chart reads the original residue of every constructed class. -/
@[simp]
lemma tensorTwoHomologyClass_read (x : ZMod 2) :
    tensorTwoHomologyIso.hom (tensorTwoHomologyClass x) = x := by
  have h := congrArg (fun f : residueTwo ⟶ residueTwo => f x)
    tensorTwoHomologyIso.inv_hom_id
  simpa only [tensorTwoHomologyClass, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The actual unit residue yields a nonzero image-homology class. -/
lemma tensorTwoHomologyClass_one_ne_zero : tensorTwoHomologyClass 1 ≠ 0 := by
  intro h
  have h' := congrArg (fun x => tensorTwoHomologyIso.hom x) h
  simpa only [tensorTwoHomologyClass_read, map_zero, one_ne_zero] using h'

/-- Nonzero image homology is earned from the unit class, with no nonzero outcome premise. -/
lemma tensorTwoHomology_not_isZero : ¬ IsZero ((scalarShortComplex 2).map tensorTwo).homology := by
  intro h
  have h' := congrArg (fun f : ((scalarShortComplex 2).map tensorTwo).homology ⟶
    ((scalarShortComplex 2).map tensorTwo).homology => f (tensorTwoHomologyClass 1))
    (h.eq_of_src (𝟙 _) 0)
  exact tensorTwoHomologyClass_one_ne_zero
    (by simpa only [ModuleCat.id_apply, ModuleCat.zero_apply] using h')

/-- The actual general homology comparison for this nonflat tensor coefficient is zero. -/
lemma tensorTwo_comparison_zero :
    homologyCokernelComparison (scalarShortComplex 2) tensorTwo = 0 :=
  homologyCokernelComparison_eq_zero_of_exact (scalarShortComplex 2) tensorTwo scalarTwo_exact

/-- The earned image class obstructs comparison epimorphy despite native right exactness. -/
lemma tensorTwo_comparison_not_epi :
    ¬ Epi (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) :=
  homologyCokernelComparison_not_epi_of_exact (scalarShortComplex 2) tensorTwo
    scalarTwo_exact tensorTwoHomology_not_isZero

/-- This actual tensor homology comparison is not invertible. -/
lemma tensorTwo_comparison_not_isIso :
    ¬ IsIso (homologyCokernelComparison (scalarShortComplex 2) tensorTwo) :=
  homologyCokernelComparison_not_isIso_of_exact (scalarShortComplex 2) tensorTwo
    scalarTwo_exact tensorTwoHomology_not_isZero

/-- No original homology element can represent the actual new unit cycle class. -/
lemma tensorTwo_unit_not_comparison_image :
    ¬ ∃ x : tensorTwo.obj (scalarShortComplex 2).homology,
      homologyCokernelComparison (scalarShortComplex 2) tensorTwo x = tensorTwoHomologyClass 1 := by
  rintro ⟨x, hx⟩
  rw [tensorTwo_comparison_zero, ModuleCat.zero_apply] at hx
  exact tensorTwoHomologyClass_one_ne_zero hx.symm

/-- The cycle comparison itself cannot be epic, since its homology quotient is not epic. -/
lemma tensorTwo_cycles_comparison_not_epi :
    ¬ Epi (homologyCyclesComparison (scalarShortComplex 2) tensorTwo) := by
  intro h
  letI := h
  exact tensorTwo_comparison_not_epi
    (homologyCokernelComparison_epi_of_cycles (scalarShortComplex 2) tensorTwo)

end CategoryTheory.ShortComplex.IntegralTensorComparison
