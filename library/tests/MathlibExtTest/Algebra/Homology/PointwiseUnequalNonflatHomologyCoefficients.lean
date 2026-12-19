/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.PointwiseNonflatConstantHomologyClass
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Unequal actual diagram coefficients retain nonzero and nonmonic homology

The constant two-point original row has scalar two at the first point
and scalar three at the second. Native Discrete.natTrans supplies the
actual coefficient components. The published nonzero two-torsion class
is killed at the first point and fixed at the second. Native pointwise
detection gives a nonzero, nonmonic original diagram homology map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.PointwiseUnequalNonflatCoefficients

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.PointwiseNonflatConstantClass
open MathlibExtTest.NonflatWideComparisonHomology

/-- The actual pointwise integer coefficient is two at false and three at true. -/
def scalarAt (j : Discrete Bool) : ℤ := if j.as then 3 else 2

/-- Native discrete natural transformations give the actual unequal original row coefficients. -/
def unequalCoefficient : diagramRow ⟶ diagramRow where
  τ₁ := Discrete.natTrans (fun j => scalarAt j • 𝟙 (diagramRow.X₁.obj j))
  τ₂ := Discrete.natTrans (fun j => scalarAt j • 𝟙 (diagramRow.X₂.obj j))
  τ₃ := Discrete.natTrans (fun j => scalarAt j • 𝟙 (diagramRow.X₃.obj j))
  comm₁₂ := by
    apply NatTrans.ext
    funext j
    change (scalarAt j • 𝟙 _) ≫ diagramRow.f.app j =
      diagramRow.f.app j ≫ (scalarAt j • 𝟙 _)
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]
  comm₂₃ := by
    apply NatTrans.ext
    funext j
    change (scalarAt j • 𝟙 _) ≫ diagramRow.g.app j =
      diagramRow.g.app j ≫ (scalarAt j • 𝟙 _)
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]

/-- Actual native evaluation retains the original row with its literal pointwise scalar. -/
theorem unequalCoefficient_evaluation (j : Discrete Bool) :
    ((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj j).mapShortComplex.map
      unequalCoefficient = scalarAt j • 𝟙 originalRow := by
  let e₁ : (originalRow ⟶ originalRow) →+ (originalRow.X₁ ⟶ originalRow.X₁) :=
    AddMonoidHom.mk' (fun a => a.τ₁) (fun _ _ => rfl)
  let e₂ : (originalRow ⟶ originalRow) →+ (originalRow.X₂ ⟶ originalRow.X₂) :=
    AddMonoidHom.mk' (fun a => a.τ₂) (fun _ _ => rfl)
  let e₃ : (originalRow ⟶ originalRow) →+ (originalRow.X₃ ⟶ originalRow.X₃) :=
    AddMonoidHom.mk' (fun a => a.τ₃) (fun _ _ => rfl)
  apply ShortComplex.hom_ext
  · change scalarAt j • 𝟙 _ = e₁ (scalarAt j • 𝟙 originalRow)
    rw [e₁.map_zsmul]
    all_goals rfl
  · change scalarAt j • 𝟙 _ = e₂ (scalarAt j • 𝟙 originalRow)
    rw [e₂.map_zsmul]
    all_goals rfl
  · change scalarAt j • 𝟙 _ = e₃ (scalarAt j • 𝟙 originalRow)
    rw [e₃.map_zsmul]
    all_goals rfl

/-- Native evaluated homology retains the literal original scalar at each point. -/
theorem unequalCoefficient_homology_evaluation (j : Discrete Bool) :
    ShortComplex.homologyMap
      (((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj j).mapShortComplex.map
        unequalCoefficient) = scalarAt j • 𝟙 originalRow.homology := by
  rw [unequalCoefficient_evaluation]
  change (ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)).map
    (scalarAt j • 𝟙 originalRow) = scalarAt j • 𝟙 originalRow.homology
  rw [Functor.map_zsmul, Functor.map_id]

/-- The first actual point kills the original nonzero nonflat class. -/
theorem unequalCoefficient_first_class_zero :
    ShortComplex.homologyMap
      (((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj (Discrete.mk false)).
        mapShortComplex.map unequalCoefficient) originalHomologyFour = 0 := by
  rw [unequalCoefficient_homology_evaluation]
  change (2 : ℤ) • originalHomologyFour = 0
  exact originalHomologyFour_two_zero

/-- The second actual point fixes the same original nonzero nonflat class. -/
theorem unequalCoefficient_second_class_fixed :
    ShortComplex.homologyMap
      (((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj (Discrete.mk true)).
        mapShortComplex.map unequalCoefficient) originalHomologyFour = originalHomologyFour := by
  rw [unequalCoefficient_homology_evaluation]
  change ((2 : ℤ) + 1) • originalHomologyFour = originalHomologyFour
  rw [add_smul, originalHomologyFour_two_zero, one_smul, zero_add]

/-- The original evaluated homology map at the first point is not monic. -/
theorem unequalCoefficient_first_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap
      (((evaluation (Discrete Bool) (ModuleCat.{0} ℤ)).obj (Discrete.mk false)).
        mapShortComplex.map unequalCoefficient)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  exact originalHomologyFour_nonzero
    (hi (unequalCoefficient_first_class_zero.trans (map_zero _).symm))

/-- Native pointwise detection proves the actual original diagram homology map is not monic. -/
theorem unequalCoefficient_homology_not_mono :
    ¬ Mono (ShortComplex.homologyMap unequalCoefficient) := by
  intro h
  exact unequalCoefficient_first_homology_not_mono
    ((ShortComplex.mono_homologyMap_iff_evaluations unequalCoefficient).mp h (Discrete.mk false))

/-- The actual original diagram homology map is nonzero, detected at its second point. -/
theorem unequalCoefficient_homology_nonzero :
    ShortComplex.homologyMap unequalCoefficient ≠ 0 := by
  intro h
  have hz := (ShortComplex.homologyMap_eq_zero_iff_evaluations unequalCoefficient).mp h
    (Discrete.mk true)
  exact originalHomologyFour_nonzero
    (unequalCoefficient_second_class_fixed.symm.trans (by rw [hz]; exact map_zero _))

/-- The original unequal row coefficient is itself nonzero. -/
theorem unequalCoefficient_nonzero : unequalCoefficient ≠ 0 := by
  intro h
  exact unequalCoefficient_homology_nonzero (by rw [h, ShortComplex.homologyMap_zero])

/-- Actual unequal coefficients retain a nonzero, nonmonic original diagram homology map. -/
theorem actual_unequal_nonflat_pointwise_controls :
    unequalCoefficient ≠ 0 ∧ ShortComplex.homologyMap unequalCoefficient ≠ 0 ∧
      ¬ Mono (ShortComplex.homologyMap unequalCoefficient) :=
  ⟨unequalCoefficient_nonzero, unequalCoefficient_homology_nonzero,
    unequalCoefficient_homology_not_mono⟩

end MathlibExtTest.PointwiseUnequalNonflatCoefficients
