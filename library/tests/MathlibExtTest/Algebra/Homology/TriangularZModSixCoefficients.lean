/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefixNaturality
public import MathlibExtTest.Algebra.Homology.TriangularZModSixPrefix
public meta import Mathlib.Tactic.NormNum

/-!
# Noninvertible coefficients commute with the original finite inverse

The actual coefficient transformation is multiplication by two on each copy
of ℤ/6. It commutes with the prescribed diagonal and earlier-row entries.
Finite-prefix naturality sends the original inverse coordinates 1, 5, 3 to
2, 4, 0. The same coefficient map kills a nonzero input and is
neither monic nor invertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.TriangularZModSixCoefficients

open CountableTriangularZModSix TriangularZModSixPrefix

/-- The original, noninvertible scalar-two coefficient family. -/
def twice (n : ℕ) : family n ⟶ family n := (2 : ℕ) • 𝟙 _

private theorem twice_diagonal (n : ℕ) :
    twice n ≫ (diagonal n).hom = (diagonal n).hom ≫ twice n := by
  simp only [twice, diagonal, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem twice_lowerEntry (n : ℕ) (k : Fin n) :
    twice k.val ≫ lowerEntry n k = lowerEntry n k ≫ twice n := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    by_cases hk : k = Fin.last n
    · simp only [twice, lowerEntry, if_pos hk]
    · simp only [twice, lowerEntry, if_neg hk, comp_zero, zero_comp]

/-- The actual native finite-product coefficient map. -/
def scalarTwo : (∏ᶜ (fun k : Fin 3 => family k.val)) ⟶ (∏ᶜ (fun k : Fin 3 => family k.val)) :=
  CategoryTheory.Limits.Pi.map
    (show ∀ k : Fin 3, family k.val ⟶ family k.val from fun k => twice k.val)

/-- Each original projection sees scalar two on its own coefficient. -/
@[reassoc]
theorem scalarTwo_π (k : Fin 3) :
    scalarTwo ≫ Pi.π (fun k : Fin 3 => family k.val) k =
      (2 : ℕ) • Pi.π (fun k : Fin 3 => family k.val) k := by
  rw [scalarTwo, Pi.map_π]
  simp only [twice, Preadditive.comp_nsmul, Category.comp_id]

/-- Actual commuting coefficient data intertwine the original finite inverse. -/
theorem scalarTwo_inverse_commute : scalarTwo ≫
  (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3).inv =
  (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3).inv ≫ scalarTwo := by
  simpa only [scalarTwo] using
    Pi.lowerTriangularFinitePrefixIso_inv_naturality family family family family
      diagonal lowerEntry diagonal lowerEntry twice twice twice_diagonal twice_lowerEntry 3

/-- The doubled original finite input is formed before applying the same inverse. -/
def doubledInverseInput : ↥(∏ᶜ (fun k : Fin 3 => family k.val) : ModuleCat.{0} ℤ) :=
  (Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3).inv (scalarTwo (finiteOnes
  (1 : ℤ)))

/-- The original naturality square identifies the doubled inverse class. -/
theorem doubledInverseInput_eq : doubledInverseInput = scalarTwo finiteInverseInput :=
  congrArg (fun f : (∏ᶜ (fun k : Fin 3 => family k.val)) ⟶ (∏ᶜ (fun k : Fin 3 => family k.val)) =>
    f (finiteOnes (1 : ℤ))) scalarTwo_inverse_commute

/-- Every doubled readout is twice the same original inverse readout. -/
theorem doubledInverseInput_π (k : Fin 3) :
    Pi.π (fun k : Fin 3 => family k.val) k doubledInverseInput =
      (2 : ℕ) • Pi.π (fun k : Fin 3 => family k.val) k finiteInverseInput := by
  rw [doubledInverseInput_eq]
  exact congrArg (fun f : (∏ᶜ (fun k : Fin 3 => family k.val)) ⟶ coefficient =>
    f finiteInverseInput) (scalarTwo_π k)

/-- The actual coefficient square changes the original inverse values to 2, 4, 0. -/
theorem doubledInverseInput_coordinates :
    Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩ doubledInverseInput = 2 ∧
      Pi.π (fun k : Fin 3 => family k.val) ⟨1, by decide⟩ doubledInverseInput = 4 ∧
      Pi.π (fun k : Fin 3 => family k.val) ⟨2, by decide⟩ doubledInverseInput = 0 := by
  rcases finiteInverseInput_coordinates with ⟨h0, h1, h2⟩
  constructor
  · rw [doubledInverseInput_π, h0]
    norm_num [nsmul_eq_mul]
  · constructor
    · rw [doubledInverseInput_π, h1]
      exact (by decide : (2 : ℕ) • (5 : ZMod 6) = 4)
    · rw [doubledInverseInput_π, h2]
      exact (by decide : (2 : ℕ) • (3 : ZMod 6) = 0)

/-- A nonzero input killed by coefficient two. -/
def killedInput : integers ⟶ (∏ᶜ (fun k : Fin 3 => family k.val)) := (3 : ℕ) • finiteOnes

/-- The original input is genuinely nonzero, detected at its first projection. -/
theorem killedInput_ne_zero : killedInput ≠ 0 := by
  intro hz
  have hp := congrArg (fun f : integers ⟶ (∏ᶜ (fun k : Fin 3 => family k.val)) =>
    f ≫ Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩) hz
  simp only [killedInput, Preadditive.nsmul_comp, finiteOnes, Pi.lift_comp_π, zero_comp] at hp
  have hr := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hp
  change (3 : ℕ) • unitCoefficient (1 : ℤ) = (0 : ZMod 6) at hr
  rw [unitCoefficient_apply] at hr
  norm_num [nsmul_eq_mul] at hr
  exact (by decide : (3 : ZMod 6) ≠ 0) hr

/-- The same actual coefficient map kills the original nonzero input. -/
theorem killedInput_scalarTwo_zero : killedInput ≫ scalarTwo = 0 := by
  apply Pi.hom_ext
  intro k
  rw [Category.assoc, scalarTwo_π, Preadditive.comp_nsmul,
    killedInput, Preadditive.nsmul_comp, finiteOnes, Pi.lift_comp_π]
  simp only [zero_comp, smul_smul]
  change (6 : ℕ) • unitCoefficient = (0 : integers ⟶ coefficient)
  exact unitCoefficient_six_smul

/-- The actual coefficient transformation is not monic. -/
theorem scalarTwo_not_mono : ¬ Mono scalarTwo := by
  intro hm
  letI := hm
  exact killedInput_ne_zero ((cancel_mono scalarTwo).mp
    (by simpa only [zero_comp] using killedInput_scalarTwo_zero))

/-- The coefficient transformation commutes with the inverse while remaining noninvertible. -/
theorem scalarTwo_not_isIso : ¬ IsIso scalarTwo := by
  intro hi
  letI := hi
  exact scalarTwo_not_mono inferInstance

end MathlibExtTest.TriangularZModSixCoefficients
