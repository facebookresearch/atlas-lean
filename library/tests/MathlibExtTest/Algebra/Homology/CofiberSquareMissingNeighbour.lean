/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.CofiberSquareIntegerCoefficients

/-!
# A cofiber square at a missing incoming neighbour

The shape up Nat has no incoming edge at degree zero. The original doubling
and quadrupling arrows nevertheless have a commuting square and a native
cofiber square map with nonzero target readout. After integer reduction, its
source identity coordinate remains nonzero while its target value vanishes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.CofiberSquareMissingNeighbour

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberSquare
open CofiberSquareMatrixControls CofiberSquareIntegerCoefficients

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
attribute [local instance] mappedCofiberData

/-- The actual rank-one zero-differential cochain complex indexed by Nat. -/
abbrev Q : CochainComplex C ℕ := zeroComplex (ComplexShape.up ℕ) Z

/-- Original doubling on the native complex. -/
def α : Q ⟶ Q := (2 : ℤ) • 𝟙 Q

/-- Original quadrupling on the same native complex. -/
def β : Q ⟶ Q := (4 : ℤ) • 𝟙 Q

/-- The actual identity/two square from doubling to quadrupling. -/
def square : Arrow.mk α ⟶ Arrow.mk β :=
  Arrow.homMk (𝟙 Q) ((2 : ℤ) • 𝟙 Q) (by
    simp only [α, β, Category.id_comp, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.comp_id, smul_smul]
    norm_num)

/-- The all-shape construction gives the original square map at degree zero. -/
def directMap : homotopyCofiber α ⟶ homotopyCofiber β := mapSquare α β square

/-- There is no global incoming-neighbour argument for the existing native square map. -/
theorem no_native_hc : ¬ (∀ j : ℕ, ∃ i, (ComplexShape.up ℕ).Rel i j) := by
  intro h
  obtain ⟨i, hi⟩ := h 0
  simp only [ComplexShape.up_Rel] at hi
  omega

/-- The direct map retains scalar two on the original target coordinate. -/
theorem directMap_target_readout :
    (homotopyCofiber.inrX α 0 ≫ directMap.f 0) ≫ homotopyCofiber.sndX β 0 = two := by
  unfold directMap
  rw [inrX_mapSquare]
  change (((2 : ℤ) • 𝟙 Z) ≫ homotopyCofiber.inrX β 0) ≫
      homotopyCofiber.sndX β 0 = two
  rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id]
  rfl

/-- The actual boundary-degree square map is nonzero. -/
theorem directMap_nonzero : directMap ≠ 0 := by
  intro h
  have he := congrArg (fun f : homotopyCofiber α ⟶ homotopyCofiber β =>
    (homotopyCofiber.inrX α 0 ≫ f.f 0) ≫ homotopyCofiber.sndX β 0) h
  rw [directMap_target_readout] at he
  have ht : two = 0 := by simpa only [Limits.comp_zero, Limits.zero_comp] using he
  exact two_nonzero ht

/-- Degree zero has its actual outgoing edge to degree one. -/
theorem up_zero_one : (ComplexShape.up ℕ).Rel 0 1 := by simp [ComplexShape.up_Rel]

/-- The mapped source coordinate retains the original identity value. -/
theorem mapped_source_identity :
    (mappedInlX coefficient α 1 0 up_zero_one ≫
        (mappedSquare coefficient α β square).f 0) ≫
      mappedFstX coefficient β 0 1 up_zero_one = 𝟙 (coefficient.obj Z) := by
  rw [mappedInlX_mappedSquare]
  change (coefficient.map (𝟙 Z) ≫ mappedInlX coefficient β 1 0 up_zero_one) ≫
      mappedFstX coefficient β 0 1 up_zero_one = 𝟙 (coefficient.obj Z)
  rw [Functor.map_id, Category.id_comp]
  exact homotopyCofiber.inlX_fstX
    ((coefficient.mapHomologicalComplex (.up ℕ)).map β) 1 0 up_zero_one

/-- The mapped target coordinate has the computed zero scalar-two value. -/
theorem mapped_target_zero :
    (mappedInrX coefficient α 0 ≫ (mappedSquare coefficient α β square).f 0) ≫
      mappedSndX coefficient β 0 = 0 := by
  rw [mappedInrX_mappedSquare]
  change (coefficient.map two ≫ mappedInrX coefficient β 0) ≫
      mappedSndX coefficient β 0 = 0
  rw [mapped_two]
  simp only [Limits.zero_comp]

/-- The mapped square stays nonzero through its surviving source identity coordinate. -/
theorem mapped_square_nonzero : mappedSquare coefficient α β square ≠ 0 := by
  intro h
  have he := congrArg (fun f : mappedCofiber coefficient α ⟶ mappedCofiber coefficient β =>
    (mappedInlX coefficient α 1 0 up_zero_one ≫ f.f 0) ≫
      mappedFstX coefficient β 0 1 up_zero_one) h
  rw [mapped_source_identity] at he
  have hi : (𝟙 (coefficient.obj Z)) = 0 := by
    simpa only [Limits.comp_zero, Limits.zero_comp] using he
  exact mapped_identity_nonzero hi

/-- The coefficient comparison is natural for this actual missing-neighbour square. -/
theorem boundary_coefficient_naturality :
    (coefficient.mapHomologicalComplex (.up ℕ)).map directMap ≫
        (coefficientIso coefficient β).hom =
      (coefficientIso coefficient α).hom ≫ mappedSquare coefficient α β square :=
  coefficient_naturality coefficient α β square

/-- The same map exists and remains nonzero despite the missing native incoming argument. -/
theorem missing_neighbour_and_nonzero_values :
    ¬ (∀ j : ℕ, ∃ i, (ComplexShape.up ℕ).Rel i j) ∧ directMap ≠ 0 ∧
      mappedSquare coefficient α β square ≠ 0 ∧
      (mappedInrX coefficient α 0 ≫ (mappedSquare coefficient α β square).f 0) ≫
        mappedSndX coefficient β 0 = 0 :=
  ⟨no_native_hc, directMap_nonzero, mapped_square_nonzero, mapped_target_zero⟩

end MathlibExtTest.CofiberSquareMissingNeighbour
