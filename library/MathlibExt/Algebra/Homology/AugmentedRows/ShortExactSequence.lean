/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.SignedChainIso
public import MathlibExt.Algebra.Homology.AugmentedRows.CoordinateRetracts
public import MathlibExt.Algebra.Homology.HomotopyCofiberSequence

/-!
# The augmentation sequence with its degreewise splitting

The target complex includes into the augmented total, which maps to the
negative shift of the original total. The signed cofiber isomorphism
identifies this short complex with the cofiber sequence. In each degree
the target projection and inverse-signed original inclusion give a
splitting. The sequence is therefore short exact in an abelian category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]

/-- The augmented total maps to the negative original-total shift through the cofiber projection. -/
def shiftedOriginalProjection :
    augmentedTotal P A ε hε ⟶ HomologicalComplex.cofiberShift (originalTotal P) :=
  (chainIso P A ε hε).hom ≫
    HomologicalComplex.cofiberProjection (totalAugmentation P A ε hε)

/-- The projection kills the target subcomplex inclusion. -/
theorem targetInclusionChainMap_shiftedOriginalProjection :
    targetInclusionChainMap P A ε hε ≫ shiftedOriginalProjection P A ε hε = 0 := by
  rw [shiftedOriginalProjection, ← Category.assoc,
    targetInclusionChainMap_chainIso_hom]
  have h : HomologicalComplex.homotopyCofiber.inr (totalAugmentation P A ε hε) =
      HomologicalComplex.cofiberInr (totalAugmentation P A ε hε) := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  rw [h, HomologicalComplex.cofiberInr_projection]

/-- The short complex of target inclusion and shifted original projection. -/
def augmentedSequence : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (targetInclusionChainMap P A ε hε)
    (shiftedOriginalProjection P A ε hε)
    (targetInclusionChainMap_shiftedOriginalProjection P A ε hε)

/-- The augmented sequence is identified with the cofiber sequence by the signed chain Iso. -/
def augmentedSequenceIso :
    augmentedSequence P A ε hε ≅
      HomologicalComplex.cofiberSequence (totalAugmentation P A ε hε) :=
  ShortComplex.isoMk (Iso.refl A) (chainIso P A ε hε)
    (Iso.refl (HomologicalComplex.cofiberShift (originalTotal P)))
    (by
      simp only [Category.id_comp]
      change HomologicalComplex.cofiberInr (totalAugmentation P A ε hε) =
        targetInclusionChainMap P A ε hε ≫ (chainIso P A ε hε).hom
      rw [targetInclusionChainMap_chainIso_hom]
      apply HomologicalComplex.hom_ext
      intro n
      rfl)
    (by
      change (chainIso P A ε hε).hom ≫
          HomologicalComplex.cofiberProjection (totalAugmentation P A ε hε) =
        shiftedOriginalProjection P A ε hε ≫ 𝟙 _
      rw [Category.comp_id]
      rfl)

/-- The shifted projection is the signed original coordinate retraction in each degree. -/
theorem shiftedOriginalProjection_f (n : ℤ) :
    (shiftedOriginalProjection P A ε hε).f n =
      (n - 1).negOnePow • originalRetraction P A ε hε n := by
  change toCofiber P A ε hε n ≫
      HomologicalComplex.homotopyCofiber.fstX (totalAugmentation P A ε hε)
        n (n - 1) (by change (n - 1) + 1 = n; omega) =
    (n - 1).negOnePow • originalRetraction P A ε hε n
  simp only [originalRetraction, smul_smul, mul_inv_cancel, one_smul]

/-- The augmented sequence has its two coordinate retractions as a splitting in each degree. -/
def augmentedSequenceSplitting (n : ℤ) :
    ((augmentedSequence P A ε hε).map
      (HomologicalComplex.eval C (ComplexShape.down ℤ) n)).Splitting where
  r := targetRetraction P A ε hε n
  s := ((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n
  f_r := by
    exact targetInclusion_targetRetraction P A ε hε n
  s_g := by
    change (((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n) ≫
      (shiftedOriginalProjection P A ε hε).f n = 𝟙 _
    rw [shiftedOriginalProjection_f, CategoryTheory.Linear.units_smul_comp,
      CategoryTheory.Linear.comp_units_smul, smul_smul,
      originalInclusion_originalRetraction, inv_mul_cancel, one_smul]
  id := by
    change targetRetraction P A ε hε n ≫ targetInclusion P A ε hε n +
        (shiftedOriginalProjection P A ε hε).f n ≫
          (((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n) = 𝟙 _
    rw [shiftedOriginalProjection_f, CategoryTheory.Linear.units_smul_comp,
      CategoryTheory.Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
      add_comm, coordinateRetractions_total]

/-- The augmented sequence is short exact by its identification with the cofiber sequence. -/
theorem augmentedSequence_shortExact : (augmentedSequence P A ε hε).ShortExact :=
  ShortComplex.shortExact_of_iso (augmentedSequenceIso P A ε hε).symm
    (HomologicalComplex.cofiberSequence_shortExact (totalAugmentation P A ε hε))

end HomologicalComplex₂.NatRowAugmentation
