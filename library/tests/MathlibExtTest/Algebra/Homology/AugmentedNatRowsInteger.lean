/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.CoordinateRetracts
public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Tactic.NormNum

/-!
# An integer augmentation with nonzero coefficient two

The unaugmented row complex consists of an integer complex in row zero.
The target is the integer complex concentrated in horizontal degree
zero, and the augmentation is multiplication by two. This augmentation
is nonzero and its degree-zero component is not surjective.

The augmented total and its signed cofiber chart are constructed using
the preceding general API. The target inclusion in degree zero is
nonzero because the target coordinate projection retracts it. In degree
one the unaugmented-row chart has sign one.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex
open HomologicalComplex₂.NatRowAugmentation

namespace AugmentedNatRowsInteger

/-- The coefficient object is the additive integer module. -/
abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The target complex is concentrated in horizontal degree zero. -/
abbrev A : ChainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℤ) 0).obj Z

/-- The unaugmented natural-number row complex is concentrated in row zero. -/
abbrev P : ChainComplex (ChainComplex (ModuleCat ℤ) ℤ) ℕ :=
  (ChainComplex.single₀ (ChainComplex (ModuleCat ℤ) ℤ)).obj A

/-- The augmentation acts by multiplication by two. -/
def twice : P.X 0 ⟶ A := 𝟙 A + 𝟙 A

/-- The unaugmented row differential is zero, so the augmentation condition holds. -/
theorem twice_boundary : P.d 1 0 ≫ twice = 0 := by
  simp only [P, ChainComplex.single₀, HomologicalComplex.single_obj_d, zero_comp]

/-- The degree-zero augmentation sends the integer one to two. -/
theorem twice_degree_zero_one : ((twice.f 0).hom (1 : ℤ) : ℤ) = (2 : ℤ) := by
  change (1 : ℤ) + 1 = 2
  rfl

/-- The augmentation is a nonzero chain map. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have h' := congrArg (fun f : P.X 0 ⟶ A => (f.f 0).hom (1 : ℤ)) h
  change (2 : ℤ) = 0 at h'
  norm_num at h'

/-- The degree-zero augmentation does not hit the integer one. -/
theorem twice_degree_zero_not_surjective : ¬ Function.Surjective (twice.f 0).hom := by
  change ¬ Function.Surjective (fun x : ℤ => x + x)
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  change x + x = 1 at hx
  omega

/-- The unaugmented total exists from the colimits of integer modules. -/
instance originalHasTotal : (originalBicomplex P).HasTotal (ComplexShape.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct
    ((originalBicomplex P).toGradedObject.mapObjFun (fun pq : ℤ × ℤ => pq.1 + pq.2) n)
  intro n
  infer_instance

/-- Each diagonal binary biproduct exists in the category of integer modules. -/
instance diagonalHasBinaryBiproduct (n : ℤ) :
    HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n) := by infer_instance

/-- The nonzero integer augmentation has the constructed augmented total. -/
abbrev augmented : ChainComplex (ModuleCat ℤ) ℤ :=
  augmentedTotal P A twice twice_boundary

/-- The signed cofiber chart is defined in every integer degree. -/
def chart (n : ℤ) :
    augmented.X n ≅ (totalCofiber P A twice twice_boundary).X n :=
  degreeIso P A twice twice_boundary n

/-- In degree one, the unaugmented-row chart has unit sign one. -/
theorem original_inclusion_degree_one :
    originalInclusion P A twice twice_boundary 1 ≫ (chart 1).hom =
      HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A twice twice_boundary)
        0 1 (by change (0 : ℤ) + 1 = 1; rfl) := by
  let augmentation := totalAugmentation P A twice twice_boundary
  have previousDegree : (1 : ℤ) - 1 = 0 := by decide
  have relatedPrevious : (ComplexShape.down ℤ).Rel 1 ((1 : ℤ) - 1) := by
    change ((1 : ℤ) - 1) + 1 = 1
    decide
  have relatedZero : (ComplexShape.down ℤ).Rel 1 0 := by
    change (0 : ℤ) + 1 = 1
    rfl
  have inclusionAt (j : ℤ) (hj : (1 : ℤ) - 1 = j)
      (related : (ComplexShape.down ℤ).Rel 1 j) :
      HEq
        (HomologicalComplex.homotopyCofiber.inlX augmentation ((1 : ℤ) - 1) 1 relatedPrevious)
        (HomologicalComplex.homotopyCofiber.inlX augmentation j 1 related) := by
    subst j
    rfl
  have sign : ((1 : ℤ) - 1).negOnePow = 1 :=
    (congrArg Int.negOnePow previousDegree).trans Int.negOnePow_zero
  have h := originalInclusion_toCofiber P A twice twice_boundary 1
  change originalInclusion P A twice twice_boundary 1 ≫ (chart 1).hom =
    ((1 : ℤ) - 1).negOnePow •
      HomologicalComplex.homotopyCofiber.inlX augmentation ((1 : ℤ) - 1) 1 relatedPrevious at h
  rw [sign, one_smul] at h
  exact h.trans (eq_of_heq (inclusionAt 0 previousDegree relatedZero))

/-- The degree-zero target inclusion is retracted by its target coordinate. -/
theorem target_degree_zero_retract :
    targetInclusion P A twice twice_boundary 0 ≫
        targetRetraction P A twice twice_boundary 0 = 𝟙 (A.X 0) :=
  targetInclusion_targetRetraction P A twice twice_boundary 0

/-- The target inclusion is nonzero in the integer augmented total. -/
theorem target_degree_zero_ne_zero : targetInclusion P A twice twice_boundary 0 ≠ 0 := by
  intro h
  have h' := target_degree_zero_retract
  rw [h, zero_comp] at h'
  have h'' := congrArg (fun f : A.X 0 ⟶ A.X 0 => f.hom (1 : ℤ)) h'
  change (0 : ℤ) = 1 at h''
  norm_num at h''

end AugmentedNatRowsInteger
