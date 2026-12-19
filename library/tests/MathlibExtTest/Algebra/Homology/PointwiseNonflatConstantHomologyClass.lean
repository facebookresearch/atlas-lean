/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyMorphisms
public import MathlibExtTest.Algebra.Homology.NonflatWideComparisonOriginalHomologyClass
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# A genuine nonflat class in an actual constant two-point homology diagram

The published nonzero two-torsion tensor class defines an original free
source morphism. Native constant-functor homology comparison transfers
that morphism to the actual two-point diagram row. It remains nonzero,
while the original scalar-two row map kills it. Native evaluation detects
the resulting nonmonic actual homology map without a supplied class model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.PointwiseNonflatConstantClass

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint
open MathlibExtTest.NonflatWideComparisonHomology

/-- The actual original row retains the published nonflat tensor comparison. -/
abbrev originalRow := wideKernelComparisonRow F equations kernels

/-- The exact native constant functor supplies the actual two-point diagram coefficient. -/
abbrev constantCoefficient : ModuleCat.{0} ℤ ⥤ Discrete Bool ⥤ ModuleCat.{0} ℤ :=
  Functor.const (Discrete Bool)

/-- The actual native constant coefficient retains pointwise addition of original maps. -/
instance constantCoefficient_additive : constantCoefficient.Additive where
  map_add := by
    intros
    rfl

/-- The actual diagram row is the original row mapped by the native constant functor. -/
abbrev diagramRow := originalRow.map constantCoefficient

/-- The original four-class gives an actual morphism from the free integer source. -/
def originalFourHom : Z ⟶ originalRow.homology :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ originalRow.homology originalHomologyFour)

/-- The original unit integer retains the actual nonzero tensor homology class. -/
theorem originalFourHom_unit : originalFourHom (1 : ℤ) = originalHomologyFour := by
  change (1 : ℤ) • originalHomologyFour = originalHomologyFour
  exact one_smul _ _

/-- The original free-source class morphism is nonzero. -/
theorem originalFourHom_nonzero : originalFourHom ≠ 0 := by
  intro h
  exact originalHomologyFour_nonzero
    (originalFourHom_unit.symm.trans (by rw [h]; rfl))

/-- Native constant homology comparison transfers the actual original class to the diagram row. -/
def diagramFourHom : constantCoefficient.obj Z ⟶ diagramRow.homology :=
  constantCoefficient.map originalFourHom ≫ (originalRow.mapHomologyIso constantCoefficient).inv

/-- The actual native diagram homology chart retains the original constant class morphism. -/
theorem diagramFourHom_chart :
    diagramFourHom ≫ (originalRow.mapHomologyIso constantCoefficient).hom =
      constantCoefficient.map originalFourHom := by
  simp only [diagramFourHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual diagram class morphism is genuinely nonzero, detected at the first point. -/
theorem diagramFourHom_nonzero : diagramFourHom ≠ 0 := by
  intro h
  have hm : constantCoefficient.map originalFourHom = 0 := by
    rw [← diagramFourHom_chart, h, zero_comp]
  have hc := congrArg (fun a => a.app (Discrete.mk false)) hm
  change originalFourHom = 0 at hc
  exact originalFourHom_nonzero hc

/-- The original scalar-two row coefficient is a native integer multiple of identity. -/
def originalScalarTwo : originalRow ⟶ originalRow := (2 : ℤ) • 𝟙 originalRow

/-- The native constant functor maps the actual original scalar-two row morphism. -/
def diagramScalarTwo : diagramRow ⟶ diagramRow :=
  constantCoefficient.mapShortComplex.map originalScalarTwo

/-- Native additive homology retains the original scalar-two identity coefficient. -/
theorem originalScalarTwo_homology :
    ShortComplex.homologyMap originalScalarTwo = (2 : ℤ) • 𝟙 originalRow.homology := by
  change (ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)).map
    ((2 : ℤ) • 𝟙 originalRow) = (2 : ℤ) • 𝟙 originalRow.homology
  rw [Functor.map_zsmul, Functor.map_id]

/-- The original scalar-two homology map kills the actual free-source four-class morphism. -/
theorem originalFourHom_scalarTwo_zero :
    originalFourHom ≫ ShortComplex.homologyMap originalScalarTwo = 0 := by
  rw [originalScalarTwo_homology]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • (x • originalHomologyFour) = 0
  rw [smul_smul, mul_comm, ← smul_smul, originalHomologyFour_two_zero, smul_zero]

/-- The actual diagram scalar coefficient kills the same genuine nonzero class morphism. -/
theorem diagramFourHom_scalarTwo_zero :
    diagramFourHom ≫ ShortComplex.homologyMap diagramScalarTwo = 0 := by
  let e := originalRow.mapHomologyIso constantCoefficient
  have hn := ShortComplex.mapHomologyIso_hom_naturality originalScalarTwo constantCoefficient
  apply (cancel_mono e.hom).mp
  change (constantCoefficient.map originalFourHom ≫ e.inv) ≫
    ShortComplex.homologyMap diagramScalarTwo ≫ e.hom = 0 ≫ e.hom
  rw [Category.assoc, Category.assoc, hn, ← Category.assoc, Iso.inv_hom_id_assoc,
    ← constantCoefficient.map_comp, originalFourHom_scalarTwo_zero,
    constantCoefficient.map_zero, zero_comp]

/-- The actual native homology morphism is not monic on the original diagram row. -/
theorem diagramScalarTwo_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap diagramScalarTwo) := by
  intro h
  letI := h
  have hc : diagramFourHom = 0 := (cancel_mono
    (ShortComplex.homologyMap diagramScalarTwo)).mp
      (diagramFourHom_scalarTwo_zero.trans (zero_comp _).symm)
  exact diagramFourHom_nonzero hc

/-- Native evaluation detects a point where the actual scalar homology morphism is not monic. -/
theorem diagramScalarTwo_has_nonmonic_evaluation :
    ¬ ∀ j : Discrete Bool, Mono (ShortComplex.homologyMap
      (((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj j).mapShortComplex.map
        diagramScalarTwo)) := by
  intro h
  exact diagramScalarTwo_homology_not_mono
    ((ShortComplex.mono_homologyMap_iff_evaluations diagramScalarTwo).mpr h)

/-- The original nonflat class and its evaluated scalar-homology failure remain actual maps. -/
theorem original_pointwise_nonflat_controls :
    diagramFourHom ≠ 0 ∧
      diagramFourHom ≫ ShortComplex.homologyMap diagramScalarTwo = 0 ∧
        ¬ Mono (ShortComplex.homologyMap diagramScalarTwo) :=
  ⟨diagramFourHom_nonzero, diagramFourHom_scalarTwo_zero,
    diagramScalarTwo_homology_not_mono⟩

end MathlibExtTest.PointwiseNonflatConstantClass
