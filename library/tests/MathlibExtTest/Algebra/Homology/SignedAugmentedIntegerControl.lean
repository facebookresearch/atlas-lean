/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.ShortExactSequence
public import MathlibExtTest.Algebra.Homology.AugmentedNatRowsInteger
public import Mathlib.Tactic.NormNum

/-!
# A degreewise split augmentation sequence with no chain retraction

The integer augmentation by two has a signed cofiber chain isomorphism
and a split augmentation sequence in every degree. Its target inclusion
has no chain retraction: the degree-one augmentation term would force
multiplication by two to be zero in degree zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex
open HomologicalComplex₂.NatRowAugmentation AugmentedNatRowsInteger

namespace SignedAugmentedIntegerControl

/-- The signed chain chart for the nonzero integer augmentation. -/
def fullChart : augmented ≅ totalCofiber P A twice twice_boundary :=
  chainIso P A twice twice_boundary

/-- The augmented integer sequence is split in every degree. -/
def degreeSplitting (n : ℤ) :
    ((augmentedSequence P A twice twice_boundary).map
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℤ) n)).Splitting :=
  augmentedSequenceSplitting P A twice twice_boundary n

/-- The integer augmentation sequence is short exact as a sequence of complexes. -/
theorem sequence_shortExact : (augmentedSequence P A twice twice_boundary).ShortExact :=
  augmentedSequence_shortExact P A twice twice_boundary

private theorem original_horizontal_zero :
    ((originalBicomplex P).d 0 (-1)).f 0 = 0 := by
  apply (cancel_mono (originalPointIso P (-1) 0).hom).1
  rw [← originalPointIso_hom_horizontal]
  simp only [A, HomologicalComplex.single_obj_d, comp_zero, zero_comp]

@[reassoc]
private theorem original_zero_summand_negative_d :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫
      (originalTotal P).d 0 (-1) = 0 := by
  change (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫
    ((originalBicomplex P).D₁ (ComplexShape.down ℤ) 0 (-1) +
      (originalBicomplex P).D₂ (ComplexShape.down ℤ) 0 (-1)) = 0
  rw [Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁ (K := originalBicomplex P) (c₁₂ := ComplexShape.down ℤ)
      0 (-1) 0 0 (by simp),
    HomologicalComplex₂.ι_D₂ (K := originalBicomplex P) (c₁₂ := ComplexShape.down ℤ)
      0 (-1) 0 0 (by simp)]
  rw [HomologicalComplex₂.d₁_eq (K := originalBicomplex P) (c₁₂ := ComplexShape.down ℤ)
    (i₁ := (0 : ℤ)) (i₁' := (-1 : ℤ)) (by change (-1 : ℤ) + 1 = 0; rfl)
    0 (-1) (by simp)]
  rw [HomologicalComplex₂.d₂_eq (K := originalBicomplex P) (c₁₂ := ComplexShape.down ℤ)
    (i₁ := (0 : ℤ)) (i₂ := (0 : ℤ)) (i₂' := (-1 : ℤ))
    (by change (-1 : ℤ) + 1 = 0; rfl) (-1) (by simp)]
  have hv : ((originalBicomplex P).X 0).d 0 (-1) = 0 :=
    (originalPoint_negative P 0 (-1) (by omega)).eq_of_tgt _ _
  rw [original_horizontal_zero, hv, zero_comp, zero_comp, smul_zero, zero_add]

private theorem original_zero_summand_augmentation_term :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫
        (originalInclusion P A twice twice_boundary 1 ≫ augmented.d 1 0) =
      (originalPointIso P 0 0).hom ≫ twice.f 0 ≫
        targetInclusion P A twice twice_boundary 0 := by
  have h := congrArg
    (fun f => (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫ f)
    (originalInclusion_d P A twice twice_boundary 1)
  simpa only [Preadditive.comp_add, Category.assoc, original_zero_summand_negative_d_assoc,
    zero_comp, zero_add, CategoryTheory.Linear.comp_units_smul,
    original_zero_totalAugmentation_assoc, sub_self, Int.negOnePow_zero, one_smul] using h

/-- The target inclusion has no retraction in the category of chain complexes. -/
theorem no_target_chain_retraction :
    ¬ ∃ r : augmented ⟶ A,
      targetInclusionChainMap P A twice twice_boundary ≫ r = 𝟙 A := by
  rintro ⟨r, hr⟩
  have hret : targetInclusion P A twice twice_boundary 0 ≫ r.f 0 = 𝟙 (A.X 0) := by
    exact congrArg (fun f : A ⟶ A => f.f 0) hr
  have hz : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫
      (originalInclusion P A twice twice_boundary 1 ≫ augmented.d 1 0) ≫ r.f 0 = 0 := by
    simp only [Category.assoc, ← r.comm 1 0, A,
      HomologicalComplex.single_obj_d, comp_zero]
  have hπ : (originalPointIso P 0 0).hom ≫ twice.f 0 = 0 := by
    calc
      (originalPointIso P 0 0).hom ≫ twice.f 0 =
          (originalPointIso P 0 0).hom ≫ twice.f 0 ≫
            (targetInclusion P A twice twice_boundary 0 ≫ r.f 0) := by
              rw [hret, Category.comp_id]
      _ = (originalBicomplex P).ιTotal (ComplexShape.down ℤ) 0 0 0 (by simp) ≫
          (originalInclusion P A twice twice_boundary 1 ≫ augmented.d 1 0) ≫ r.f 0 := by
            rw [original_zero_summand_augmentation_term]
            simp only [Category.assoc]
      _ = 0 := hz
  have hzero : twice.f 0 = 0 := (cancel_epi (originalPointIso P 0 0).hom).1
    (by simpa only [comp_zero] using hπ)
  have h := congrArg (fun f : A.X 0 ⟶ A.X 0 => f.hom (1 : ℤ)) hzero
  rw [twice_degree_zero_one] at h
  change (2 : ℤ) = 0 at h
  norm_num at h

end SignedAugmentedIntegerControl
