/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Homology
public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Completion
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# An integral odd product column and its actual graded class

The original vertical cochain has differential multiplication by three.
The opposite first-quadrant bicomplex has two such columns and the
identity horizontal map. Its first odd product column and its actual
first tail quotient both have differential negative three. A native
homology readout to `ZMod 3` detects a nonzero class of that actual graded
quotient. All maps use the original partial-total and kernel projections.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex
open HomologicalComplex₂ FirstQuadrantProductPrefix

namespace FirstQuadrantProductPrefixIntegerThree

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Z₃ := ModuleCat.of ℤ (ZMod 3)

private def verticalObjects : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def verticalDifferential : (n : ℕ) → verticalObjects n ⟶ verticalObjects (n + 1)
  | 0 => (3 : ℤ) • 𝟙 Z
  | _ + 1 => 0

private abbrev vertical : CochainComplex C ℕ :=
  CochainComplex.of verticalObjects verticalDifferential (by
    intro n
    cases n <;> simp only [verticalDifferential, Limits.comp_zero, Limits.zero_comp])

private def horizontalObjects : ℕ → ChainComplex Cᵒᵖ ℕ
  | 0 => vertical.op
  | 1 => vertical.op
  | _ + 2 => 0

private def horizontalDifferential :
    (n : ℕ) → horizontalObjects (n + 1) ⟶ horizontalObjects n
  | 0 => 𝟙 vertical.op
  | _ + 1 => 0

private abbrev K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of horizontalObjects horizontalDifferential (by
    intro n
    cases n <;> simp only [horizontalDifferential, Limits.comp_zero, Limits.zero_comp])

private abbrev oddColumn := column K 1
private abbrev lowerChart := columnXIso K 1 0 1 rfl
private abbrev upperChart := columnXIso K 1 1 2 rfl
private abbrev actualGrade := graded K 0
private abbrev gradedLowerChart := gradedXIso K 0 0 1 rfl
private abbrev gradedUpperChart := gradedXIso K 0 1 2 rfl

private lemma vertical_three : vertical.d 0 1 = (3 : ℤ) • 𝟙 Z := by
  change CochainComplex.of.d verticalObjects verticalDifferential 0 1 = _
  rw [CochainComplex.of_d]
  rfl

private lemma oddColumn_signed :
    lowerChart.inv ≫ oddColumn.d 1 2 ≫ upperChart.hom = -((3 : ℤ) • 𝟙 Z) := by
  have hc := column_one_differential K 0
  change lowerChart.inv ≫ oddColumn.d 1 2 ≫ upperChart.hom =
    -((vertical.d 0 1).op).unop at hc
  rw [Quiver.Hom.unop_op, vertical_three] at hc
  exact hc

/-- The original odd-column differential sends the displayed integer generator to negative three. -/
theorem oddColumn_signed_value :
    ((lowerChart.inv ≫ oddColumn.d 1 2 ≫ upperChart.hom).hom (1 : ℤ)) = -3 := by
  have hc := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) oddColumn_signed
  simpa using hc

/-- The actual odd-column differential is nonzero. -/
theorem oddColumn_differential_nonzero : oddColumn.d 1 2 ≠ 0 := by
  intro h
  have hc := oddColumn_signed_value
  simp only [h, Limits.comp_zero, Limits.zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
  norm_num at hc

private lemma graded_signed :
    gradedLowerChart.inv ≫ actualGrade.d 1 2 ≫ gradedUpperChart.hom =
      -((3 : ℤ) • 𝟙 Z) := by
  have hc := graded_zero_differential K 0
  change gradedLowerChart.inv ≫ actualGrade.d 1 2 ≫ gradedUpperChart.hom =
    -((vertical.d 0 1).op).unop at hc
  rw [Quiver.Hom.unop_op, vertical_three] at hc
  exact hc

/-- The actual categorical tail quotient retains the original negative-three differential. -/
theorem actualGraded_signed_value :
    ((gradedLowerChart.inv ≫ actualGrade.d 1 2 ≫ gradedUpperChart.hom).hom (1 : ℤ)) = -3 := by
  have hc := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) graded_signed
  simpa using hc

/-- The actual categorical graded differential is nonzero. -/
theorem actualGraded_differential_nonzero : actualGrade.d 1 2 ≠ 0 := by
  intro h
  have hc := actualGraded_signed_value
  simp only [h, Limits.comp_zero, Limits.zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
  norm_num at hc

private def residue : Z ⟶ Z₃ :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 3) (1 : ZMod 3))

private lemma residue_one : residue.hom (1 : ℤ) = (1 : ZMod 3) := by
  simp [residue]

private lemma negative_three_residue : -((3 : ℤ) • 𝟙 Z) ≫ residue = 0 := by
  ext z
  change ((-3 : ℤ) * z : ℤ) • (1 : ZMod 3) = 0
  norm_num [zsmul_eq_mul, Int.cast_mul]

private lemma oddColumn_d_residue : oddColumn.d 1 2 ≫ upperChart.hom ≫ residue = 0 := by
  apply (cancel_epi lowerChart.inv).1
  rw [← Category.assoc, ← Category.assoc, oddColumn_signed,
    negative_three_residue, Limits.comp_zero]

private lemma oddColumn_degree_three_zero : IsZero (oddColumn.X 3) := by
  have hz : IsZero (unop ((K.X 1).X 2)) := by
    change IsZero (0 : C)
    exact isZero_zero C
  exact hz.of_iso (columnXIso K 1 2 3 rfl)

private lemma upperChart_cycle : upperChart.inv ≫ oddColumn.d 2 3 = 0 :=
  oddColumn_degree_three_zero.eq_of_tgt _ _

private def cycleGenerator : Z ⟶ oddColumn.cycles 2 :=
  oddColumn.liftCycles upperChart.inv 3 (by simp) upperChart_cycle

private def originalClass : Z ⟶ oddColumn.homology 2 :=
  cycleGenerator ≫ oddColumn.homologyπ 2

private def cycleResidue : oddColumn.cycles 2 ⟶ Z₃ :=
  oddColumn.iCycles 2 ≫ upperChart.hom ≫ residue

private lemma cycleResidue_boundary : (oddColumn.sc 2).toCycles ≫ cycleResidue = 0 := by
  change (oddColumn.sc 2).toCycles ≫ (oddColumn.sc 2).iCycles ≫
    upperChart.hom ≫ residue = 0
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change oddColumn.d ((ComplexShape.up ℕ).prev 2) 2 ≫ upperChart.hom ≫ residue = 0
  rw [CochainComplex.prev_nat_succ 1]
  exact oddColumn_d_residue

private def originalReadout : oddColumn.homology 2 ⟶ Z₃ :=
  (oddColumn.sc 2).descHomology cycleResidue cycleResidue_boundary

private lemma originalClass_readout : originalClass ≫ originalReadout = residue := by
  change cycleGenerator ≫ (oddColumn.sc 2).homologyπ ≫
    (oddColumn.sc 2).descHomology cycleResidue cycleResidue_boundary = residue
  rw [ShortComplex.π_descHomology]
  change cycleGenerator ≫ oddColumn.iCycles 2 ≫ upperChart.hom ≫ residue = residue
  rw [← Category.assoc, HomologicalComplex.liftCycles_i, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- A native homology readout detects the actual odd-column class of the integer generator. -/
theorem originalClass_value :
    ((originalClass ≫ originalReadout).hom (1 : ℤ)) = (1 : ZMod 3) := by
  rw [originalClass_readout]
  exact residue_one

/-- The original odd-column homology class is nonzero. -/
theorem originalClass_nonzero : originalClass ≠ 0 := by
  intro h
  have hc := originalClass_value
  simp only [h, Limits.zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
  exact (by decide : (0 : ZMod 3) ≠ 1) hc

private def gradedClass : Z ⟶ actualGrade.homology 2 :=
  originalClass ≫ (gradedHomologyIso K 0 2).inv

private def gradedReadout : actualGrade.homology 2 ⟶ Z₃ :=
  (gradedHomologyIso K 0 2).hom ≫ originalReadout

private lemma gradedClass_readout : gradedClass ≫ gradedReadout = residue := by
  simp only [gradedClass, gradedReadout, Category.assoc,
    Iso.inv_hom_id_assoc, originalClass_readout]

/-- The actual graded quotient has a nonzero class detected by the native residue-three readout. -/
theorem actualGraded_class_value :
    ((gradedClass ≫ gradedReadout).hom (1 : ℤ)) = (1 : ZMod 3) := by
  rw [gradedClass_readout]
  exact residue_one

/-- The native homology class belongs to the actual categorical quotient of the original tails. -/
theorem actualGraded_class_nonzero : gradedClass ≠ 0 := by
  intro h
  have hc := actualGraded_class_value
  simp only [h, Limits.zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
  exact (by decide : (0 : ZMod 3) ≠ 1) hc

/-- The original tail quotient is read through the actual prefix-one projection. -/
theorem actualGraded_original_prefix_character :
    gradedπ K 0 ≫ (gradedColumnIso K 0).hom ≫ columnInclusion K 0 =
      tailι K 0 ≫ projection K 1 :=
  gradedColumnIso_original_projection K 0

/-- The actual zero-to-one finite window is the same signed odd-column kernel. -/
theorem actualWindow_column_character :
    (adjacentWindowIso K 0).hom ≫ columnInclusion K 0 = windowι K (Nat.le_succ 0) :=
  adjacentWindowIso_hom_inclusion K 0

/-- The inverse-limit chart retains the original actual prefix-zero projection. -/
theorem actualCompletion_prefix_zero :
    (limitIso K).hom ≫ limit.π (diagram K) (op 0) = projection K 0 :=
  limitIso_hom_π K 0

/-- The degree-zero original total is already recovered at prefix zero. -/
theorem actualPrefix_zero_stable : IsIso ((projection K 0).f 0) :=
  projection_f_isIso K 0 0 (le_refl 0)

/-- The first actual graded quotient has no degree-zero term. -/
theorem actualGrade_degree_zero : IsZero (actualGrade.X 0) :=
  graded_X_isZero_of_le K 0 0 (le_refl 0)


private abbrev tensorThree : C ⥤ C := MonoidalCategory.tensorLeft Z₃

private abbrev tensorUnitIso : tensorThree.obj Z ≅ Z₃ :=
  MonoidalCategoryStruct.rightUnitor Z₃

private lemma triple_identity_on_residue : (3 : ℤ) • (𝟙 Z₃) = 0 := by
  ext z
  change (3 : ℤ) • z = 0
  norm_num [zsmul_eq_mul]

private lemma tensor_three_identity : tensorThree.map ((3 : ℤ) • 𝟙 Z) = 0 := by
  rw [Functor.map_zsmul, Functor.map_id]
  apply (cancel_mono tensorUnitIso.hom).1
  rw [Preadditive.zsmul_comp, Category.id_comp, Limits.zero_comp]
  have hc := congrArg (fun f : Z₃ ⟶ Z₃ => tensorUnitIso.hom ≫ f)
    triple_identity_on_residue
  simpa only [Preadditive.comp_zsmul, Category.comp_id, Limits.comp_zero] using hc

private lemma tensor_negative_three_identity : tensorThree.map (-((3 : ℤ) • 𝟙 Z)) = 0 := by
  rw [Functor.map_neg, tensor_three_identity, neg_zero]

/-- Native tensoring by the residue-three module kills the actual nonzero graded differential. -/
theorem tensor_actualGraded_differential_zero : tensorThree.map (actualGrade.d 1 2) = 0 := by
  have hc := congrArg tensorThree.map graded_signed
  simp only [Functor.map_comp, tensor_negative_three_identity] at hc
  apply (cancel_epi (tensorThree.map gradedLowerChart.inv)).1
  apply (cancel_mono (tensorThree.map gradedUpperChart.hom)).1
  simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using hc

/-- The original nonzero graded differential is lost by this native coefficient functor. -/
theorem tensor_actualGraded_differential_loss :
    actualGrade.d 1 2 ≠ 0 ∧ tensorThree.map (actualGrade.d 1 2) = 0 :=
  ⟨actualGraded_differential_nonzero, tensor_actualGraded_differential_zero⟩

private lemma integral_triple_mono : Mono ((3 : ℤ) • (𝟙 Z)) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (3 : ℤ) * x = 3 * y at h
  omega

private lemma residue_identity_nonzero : (𝟙 Z₃) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Z₃ ⟶ Z₃ => f.hom (1 : ZMod 3)) h
  change (1 : ZMod 3) = 0 at hc
  exact (by decide : (1 : ZMod 3) ≠ 0) hc

private lemma tensor_image_not_mono : ¬ Mono (tensorThree.map ((3 : ℤ) • 𝟙 Z)) := by
  intro hmono
  letI := hmono
  have hid : (𝟙 (tensorThree.obj Z)) = 0 := by
    apply (cancel_mono (tensorThree.map ((3 : ℤ) • 𝟙 Z))).1
    rw [tensor_three_identity, Limits.comp_zero, Limits.zero_comp]
  have hresidue : (𝟙 Z₃) = 0 := by
    calc
      _ = tensorUnitIso.inv ≫ (𝟙 (tensorThree.obj Z)) ≫ tensorUnitIso.hom := by
        simp only [Category.id_comp, Iso.inv_hom_id]
      _ = 0 := by rw [hid, Limits.comp_zero, Limits.zero_comp]
  exact residue_identity_nonzero hresidue

/-- The native residue-three coefficient functor fails to preserve the original integral mono. -/
theorem tensor_nonflat_mono_loss :
    Mono ((3 : ℤ) • (𝟙 Z)) ∧ ¬ Mono (tensorThree.map ((3 : ℤ) • 𝟙 Z)) :=
  ⟨integral_triple_mono, tensor_image_not_mono⟩

/-- The actual graded class retains its residue-three value while the
native coefficient functor kills its differential. -/
theorem original_class_and_coefficient_loss :
    gradedClass ≠ 0 ∧ tensorThree.map (actualGrade.d 1 2) = 0 :=
  ⟨actualGraded_class_nonzero, tensor_actualGraded_differential_zero⟩

end FirstQuadrantProductPrefixIntegerThree
