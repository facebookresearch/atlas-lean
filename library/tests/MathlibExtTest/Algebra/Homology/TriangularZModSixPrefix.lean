/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefix
public import MathlibExtTest.Algebra.Homology.CountableTriangularZModSix

/-!
# Changing the tail preserves the original inverse prefix

The original all-ones input and an input with only three initial ones differ
as maps to the countable product of ℤ/6. Their actual triangular inverse
images nevertheless have the same first three coordinates, namely 1, 5, 3.
The difference has zero initial rows before and after the same inverse.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.TriangularZModSixPrefix

open CountableTriangularZModSix

/-- The changed input is the original unit in only its first three product coordinates. -/
def firstThreeOnes : integers ⟶ P :=
  Pi.lift fun n => if n < 3 then unitCoefficient else 0

/-- The changed input has the same original unit on its initial projections. -/
@[reassoc]
theorem firstThreeOnes_π (n : ℕ) (hn : n < 3) :
    firstThreeOnes ≫ Pi.π family n = unitCoefficient := by
  rw [firstThreeOnes, Pi.lift_comp_π, if_pos hn]

/-- The two original inputs have the same actual finite-prefix product map. -/
theorem same_prefix : allOnes ≫ (Pi.map' (f := family) (g := (fun k : Fin 3 =>
  family k.val)) (fun k => k.val) (fun _ => 𝟙 _)) = firstThreeOnes ≫ (Pi.map' (f := family) (g :=
  (fun k : Fin 3 => family k.val)) (fun k => k.val) (fun _ => 𝟙 _)) := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
    allOnes_π, firstThreeOnes_π k.val k.isLt]

/-- The original inverse preserves equality of the actual finite-prefix maps. -/
theorem inverse_same_prefix :
    (allOnes ≫ triangularIso.inv) ≫ (Pi.map' (f := family) (g := (fun k : Fin 3 =>
      family k.val)) (fun k => k.val) (fun _ => 𝟙 _)) = (firstThreeOnes ≫ triangularIso.inv) ≫
      (Pi.map' (f := family) (g := (fun k : Fin 3 => family k.val)) (fun k => k.val) (fun _ =>
      𝟙 _)) :=
  Pi.lowerTriangularIso_inv_finitePrefix family family diagonal lowerEntry 3
    allOnes firstThreeOnes same_prefix

/-- The actual inverse applied to the changed input before coordinate decoding. -/
def inverseFirstThree : P := triangularIso.inv (firstThreeOnes (1 : ℤ))

/-- Each of the first three inverse projections is the original inverse projection. -/
theorem inverseFirstThree_π (k : Fin 3) :
    Pi.π family k.val inverseFirstThree = Pi.π family k.val inverseInput := by
  have hp := congrArg (fun f : integers ⟶ ∏ᶜ (fun k : Fin 3 => family k.val) =>
    f ≫ Pi.π (fun k : Fin 3 => family k.val) k) inverse_same_prefix
  have hr : allOnes ≫ triangularIso.inv ≫ Pi.π family k.val =
      firstThreeOnes ≫ triangularIso.inv ≫ Pi.π family k.val := by
    simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using hp
  exact (congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hr).symm

/-- The original inverse values 1, 5, 3 survive the genuine tail change. -/
theorem inverseFirstThree_coordinates :
    Pi.π family 0 inverseFirstThree = 1 ∧ Pi.π family 1 inverseFirstThree = 5 ∧
      Pi.π family 2 inverseFirstThree = 3 := by
  rcases inverseInput_first_three with ⟨h0, h1, h2⟩
  exact ⟨(inverseFirstThree_π ⟨0, by decide⟩).trans h0,
    (inverseFirstThree_π ⟨1, by decide⟩).trans h1,
    (inverseFirstThree_π ⟨2, by decide⟩).trans h2⟩

/-- The changed input is genuinely different, as the fourth original projection detects. -/
theorem allOnes_ne_firstThreeOnes : allOnes ≠ firstThreeOnes := by
  intro he
  have hp := congrArg (fun f : integers ⟶ P => f ≫ Pi.π family 3) he
  simp only [allOnes_π, firstThreeOnes, Pi.lift_comp_π, if_neg (by decide : ¬3 < 3)] at hp
  have hr := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hp
  rw [unitCoefficient_apply] at hr
  exact (by decide : (1 : ZMod 6) ≠ 0) hr

/-- The input difference has zero initial inverse rows by the same structural support law. -/
theorem inverse_difference_zero_prefix :
    ∀ n, n < 3 → ((allOnes - firstThreeOnes) ≫ triangularIso.inv) ≫ Pi.π family n = 0 := by
  apply Pi.lowerTriangularIso_inv_zero_prefix family family diagonal lowerEntry
    (allOnes - firstThreeOnes) 3
  intro n hn
  rw [Preadditive.sub_comp, allOnes_π, firstThreeOnes_π n hn, sub_self]

/-- The actual all-ones input in the specified finite three-coordinate product. -/
def finiteOnes : integers ⟶ ∏ᶜ (fun k : Fin 3 => family k.val) :=
  Pi.lift fun _ => unitCoefficient

/-- The finite input is the native prefix of the original countable input. -/
theorem allOnes_prefix_eq_finite : allOnes ≫ (Pi.map' (f := family) (g := (fun k : Fin 3 =>
  family k.val)) (fun k => k.val) (fun _ => 𝟙 _)) = finiteOnes := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
    allOnes_π, finiteOnes, Pi.lift_comp_π]

/-- The finite isomorphism's inverse uses the original finite input before decoding. -/
def finiteInverseInput : ↥(∏ᶜ (fun k : Fin 3 => family k.val) : ModuleCat.{0} ℤ) :=
  (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3).inv (finiteOnes (1 : ℤ))

/-- The finite inverse is the actual prefix of the original infinite inverse. -/
theorem finiteOnes_inverse_eq_prefix : finiteOnes ≫
  (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3).inv = allOnes ≫
  triangularIso.inv ≫ (Pi.map' (f := family) (g := (fun k : Fin 3 => family k.val)) (fun k =>
  k.val) (fun _ => 𝟙 _)) := by
  calc
    _ = (allOnes ≫ (Pi.map' (f := family) (g := (fun k : Fin 3 => family k.val)) (fun k =>
      k.val) (fun _ => 𝟙 _))) ≫ (Pi.lowerTriangularFinitePrefixIso
      family family diagonal lowerEntry 3).inv := by rw [allOnes_prefix_eq_finite]
    _ = _ := by rw [Category.assoc, Pi.lowerTriangularFinitePrefixIso_inv_comm, triangularIso]

/-- Every finite inverse coordinate is the same original inverse coordinate. -/
theorem finiteInverseInput_π (k : Fin 3) :
    Pi.π (fun k : Fin 3 => family k.val) k finiteInverseInput = Pi.π family k.val inverseInput := by
  have hp := congrArg (fun f : integers ⟶ ∏ᶜ (fun k : Fin 3 => family k.val) =>
    f ≫ Pi.π (fun k : Fin 3 => family k.val) k) finiteOnes_inverse_eq_prefix
  have hr : finiteOnes ≫ (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry
    3).inv ≫ Pi.π (fun k : Fin 3 => family k.val) k =
      allOnes ≫ triangularIso.inv ≫ Pi.π family k.val := by
    simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using hp
  exact congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hr

/-- The actual finite-block inverse retains the original values 1, 5, 3. -/
theorem finiteInverseInput_coordinates :
    Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩ finiteInverseInput = 1 ∧
      Pi.π (fun k : Fin 3 => family k.val) ⟨1, by decide⟩ finiteInverseInput = 5 ∧
      Pi.π (fun k : Fin 3 => family k.val) ⟨2, by decide⟩ finiteInverseInput = 3 := by
  rcases inverseInput_first_three with ⟨h0, h1, h2⟩
  exact ⟨(finiteInverseInput_π ⟨0, by decide⟩).trans h0,
    (finiteInverseInput_π ⟨1, by decide⟩).trans h1,
    (finiteInverseInput_π ⟨2, by decide⟩).trans h2⟩

end MathlibExtTest.TriangularZModSixPrefix
