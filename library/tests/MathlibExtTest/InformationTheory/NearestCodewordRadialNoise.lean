/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NearestCodewordRadialNoise
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open scoped BigOperators ENNReal
open MathlibExt.InformationTheory

private abbrev Word := Fin 2 → ZMod 2

private def w00 : Word := ![0, 0]
private def w01 : Word := ![0, 1]
private def w10 : Word := ![1, 0]
private def w11 : Word := ![1, 1]

private def twoEncoder (m : Fin 2) : Word := if m = 0 then w00 else w11
private def duplicateEncoder (m : Fin 3) : Word := if m = 2 then w11 else w00
private def outsideEncoder (m : Fin 3) : Word :=
  if m = 0 then w00 else if m = 1 then w11 else w10

private def decodeTwo (y : Word) : Fin 2 := if y = w11 then 1 else 0

private def nearest {k : ℕ} (E : Fin k → Word) (y : Word) : Finset (Fin k) :=
  Finset.univ.filter fun m => ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y

private def noiseWord (i : Fin 2) : Word := if i = 0 then w01 else w10

private noncomputable def noiseOne : PMF Word := (PMF.uniformFintype (Fin 2)).map noiseWord

private noncomputable def joint {k : ℕ} [NeZero k] (E : Fin k → Word) (N : PMF Word) :=
  (PMF.uniformFintype (Fin k)).bind fun m => N.map fun z => (m, E m + z)

-- Enumerate the two equally likely noise words directly, without using radial symmetry.
private theorem joint_noiseOne {k : ℕ} [NeZero k] (E : Fin k → Word) (m : Fin k) (y : Word) :
    joint E noiseOne (m, y) = (k : ℝ≥0∞)⁻¹ *
      ((if y = E m + w01 then (2 : ℝ≥0∞)⁻¹ else 0) +
       (if y = E m + w10 then (2 : ℝ≥0∞)⁻¹ else 0)) := by
  classical
  simp only [joint, noiseOne, PMF.bind_apply, PMF.map_comp]
  rw [tsum_eq_single m]
  · simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply,
      Fintype.card_fin, Function.comp_apply, Prod.mk.injEq, true_and, Nat.cast_ofNat,
      show noiseWord 0 = w01 by decide, show noiseWord 1 = w10 by decide]
  · intro i hi
    simp [PMF.map_apply, Ne.symm hi]

private theorem joint_pure {k : ℕ} [NeZero k] (E : Fin k → Word) (z : Word) (m : Fin k) (y : Word) :
    joint E (PMF.pure z) (m, y) = if y = E m + z then (k : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp only [joint, PMF.bind_apply, ← PMF.bind_pure_comp, PMF.pure_bind, Function.comp_apply]
  rw [tsum_eq_single m]
  · by_cases h : y = E m + z <;> simp [h]
  · intro i hi
    simp [Ne.symm hi]

private theorem two_atoms (y : Word) (hy : y = w01 ∨ y = w10) (m : Fin 2) :
    (joint twoEncoder noiseOne (m, y)).toReal = 1 / 4 := by
  have hex : ∀ (j : Fin 2) (a : Word), a = w01 ∨ a = w10 →
      (a = twoEncoder j + w01 ↔ a ≠ twoEncoder j + w10) := by decide
  rw [joint_noiseOne]
  by_cases ha : y = twoEncoder m + w01
  · have hb := (hex m y hy).mp ha
    norm_num [ite_eq_left ha, ite_eq_right hb, ENNReal.toReal_mul, ENNReal.toReal_inv]
  · have hb : y = twoEncoder m + w10 := not_not.mp (mt (hex m y hy).mpr ha)
    norm_num [ite_eq_right ha, ite_eq_left hb, ENNReal.toReal_mul, ENNReal.toReal_inv]

-- Both received words at weight one have two nearest messages with mass 1/4 each.
-- The conditional success is 1/2, and the two errors together have probability 1/2.
example : let T := nearest twoEncoder w01
    T = Finset.univ ∧
    (joint twoEncoder noiseOne (decodeTwo w01, w01)).toReal /
      (∑ m ∈ T, (joint twoEncoder noiseOne (m, w01)).toReal) = (1 : ℝ) / 2 := by
  intro T
  have hT : T = Finset.univ := by decide
  refine ⟨hT, ?_⟩
  rw [hT]
  simp_rw [two_atoms w01 (Or.inl rfl)]
  norm_num [Fin.sum_univ_two]

private def twoSlice (w : ℕ) (y : Word) : Finset (Fin 2) :=
  let T := nearest twoEncoder y
  if T.card = 2 then T.filter fun m => hammingNorm (y - twoEncoder m) = w else ∅

example :
    (∑ y, ∑ m ∈ twoSlice 1 y, (joint twoEncoder noiseOne (m, y)).toReal) = 1 ∧
    (∑ y, ∑ m ∈ (twoSlice 1 y).erase (decodeTwo y),
      (joint twoEncoder noiseOne (m, y)).toReal) = (1 : ℝ) / 2 ∧
    (∑ y, ∑ m ∈ twoSlice 0 y, (joint twoEncoder noiseOne (m, y)).toReal) = 0 := by
  have hs : ∀ y, twoSlice 1 y = if y = w01 ∨ y = w10 then Finset.univ else ∅ := by decide
  have hzero : ∀ y, twoSlice 0 y = ∅ := by decide
  have hsplit : ∀ y, y ∈ ({w01, w10} : Finset Word) ↔ y = w01 ∨ y = w10 := by simp
  have hne : w01 ≠ w10 := by decide
  have hs₀ : (twoSlice 1 w01).erase (decodeTwo w01) = {1} := by decide
  have hs₁ : (twoSlice 1 w10).erase (decodeTwo w10) = {1} := by decide
  refine ⟨?_, ?_, by simp [hzero]⟩
  · rw [← Finset.sum_subset (Finset.subset_univ ({w01, w10} : Finset Word))]
    · rw [Finset.sum_pair hne]
      simp only [hs, true_or, eq_self, or_true, ite_true]
      simp_rw [two_atoms w01 (Or.inl rfl), two_atoms w10 (Or.inr rfl)]
      norm_num [Fin.sum_univ_two]
    · intro y _ hy
      simp [hs, mt (hsplit y).2 hy]
  · rw [← Finset.sum_subset (Finset.subset_univ ({w01, w10} : Finset Word))]
    · rw [Finset.sum_pair hne, hs₀, hs₁]
      simp_rw [Finset.sum_singleton, two_atoms w01 (Or.inl rfl), two_atoms w10 (Or.inr rfl)]
      norm_num
    · intro y _ hy
      simp [hs, mt (hsplit y).2 hy]

-- The first two messages share an encoding, but all three messages count in the tie.
example : let T := nearest duplicateEncoder w01
    T = Finset.univ ∧
    (joint duplicateEncoder noiseOne (0, w01)).toReal /
      (∑ m ∈ T, (joint duplicateEncoder noiseOne (m, w01)).toReal) = (1 : ℝ) / 3 := by
  intro T
  have hT : T = Finset.univ := by decide
  have hm : ∀ m : Fin 3, (joint duplicateEncoder noiseOne (m, w01)).toReal = 1 / 6 := by
    intro m
    rw [joint_noiseOne]
    split_ifs with h₀ h₁ h₁
    · exact False.elim ((by decide : ∀ i : Fin 3,
          ¬ (w01 = duplicateEncoder i + w01 ∧ w01 = duplicateEncoder i + w10)) m ⟨h₀, h₁⟩)
    · norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
    · norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
    · exact False.elim ((by decide : ∀ i : Fin 3,
          w01 = duplicateEncoder i + w01 ∨ w01 = duplicateEncoder i + w10) m |>.elim h₀ h₁)
  refine ⟨hT, ?_⟩
  rw [hT]
  simp_rw [hm]
  norm_num [Fin.sum_univ_three]

-- Weight two has just the noise word 11. For message 2 this yields 01, a tie
-- between messages 0 and 1, so all of the 1/3 mass on this atom is erroneous.
example : let T := nearest outsideEncoder w01
    T = {0, 1} ∧ (∀ d ∈ T, d ≠ (2 : Fin 3)) ∧
    (joint outsideEncoder (PMF.pure w11) (2, w01)).toReal = (1 : ℝ) / 3 := by
  intro T
  refine ⟨by decide, by decide, ?_⟩
  rw [joint_pure, ite_eq_left (by decide : w01 = outsideEncoder 2 + w11)]
  norm_num [ENNReal.toReal_inv]

-- A unique nearest message succeeds surely with no noise. The same nearest
-- event at 00 under weight-one noise has zero mass, so the ratio is not used.
example : let T := nearest twoEncoder w00
    T = {0} ∧ (∑ m ∈ T, (joint twoEncoder noiseOne (m, w00)).toReal) = 0 ∧
      (joint twoEncoder (PMF.pure w00) (0, w00)).toReal /
        (∑ m ∈ T, (joint twoEncoder (PMF.pure w00) (m, w00)).toReal) = 1 := by
  intro T
  have hT : T = {0} := by decide
  refine ⟨hT, ?_, ?_⟩
  · rw [hT, Finset.sum_singleton, joint_noiseOne]
    norm_num [ite_eq_right (by decide : w00 ≠ twoEncoder 0 + w01),
      ite_eq_right (by decide : w00 ≠ twoEncoder 0 + w10)]
  · rw [hT, Finset.sum_singleton, joint_pure, ite_eq_left (by decide : w00 = twoEncoder 0 + w00)]
    norm_num [ENNReal.toReal_inv]

private theorem noiseOne_radial (z z' : Word) (h : hammingNorm z = hammingNorm z') :
    noiseOne z = noiseOne z' := by
  have hchar : ∀ a : Word, hammingNorm a = 1 ↔ a = w01 ∨ a = w10 := by decide
  have hne : w01 ≠ w10 := by decide
  have hmass (a : Word) : noiseOne a = if hammingNorm a = 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
    classical
    simp only [noiseOne, PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, hchar,
      show noiseWord 0 = w01 by decide, show noiseWord 1 = w10 by decide]
    by_cases ha : a = w01
    · simp [ha, hne]
    · by_cases hb : a = w10
      · simp [hb, hne.symm]
      · simp [ha, hb]
  rw [hmass, hmass, h]

-- Client example: apply the public conditional formula to the two-way tie at 01.
example : let T := nearest twoEncoder w01
    (joint twoEncoder noiseOne (decodeTwo w01, w01)).toReal /
      (∑ m ∈ T, (joint twoEncoder noiseOne (m, w01)).toReal) = (1 : ℝ) / 2 := by
  intro T
  have hT : T = Finset.univ := by decide
  have hμ : ∀ m m' : Fin 2, PMF.uniformFintype (Fin 2) m = PMF.uniformFintype (Fin 2) m' := by
    intro m m'
    rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  have hD : ∀ y m, hammingDist (twoEncoder (decodeTwo y)) y ≤ hammingDist (twoEncoder m) y :=
    by decide
  have hpos : 0 < ∑ m ∈ T, (joint twoEncoder noiseOne (m, w01)).toReal := by
    rw [hT]
    simp_rw [two_atoms w01 (Or.inl rfl)]
    norm_num [Fin.sum_univ_two]
  have h := (nearest_codeword_success_of_radial_noise twoEncoder (PMF.uniformFintype (Fin 2)) hμ
    noiseOne noiseOne_radial decodeTwo hD).2.1 w01 hpos
  change (joint twoEncoder noiseOne (decodeTwo w01, w01)).toReal /
    (∑ m ∈ T, (joint twoEncoder noiseOne (m, w01)).toReal) = 1 / (T.card : ℝ) at h
  simpa only [hT, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h

-- The public slice formula applies both at weight one and at the zero-mass weight zero.
example :
    let sliceMass (w : ℕ) := ∑ y, ∑ m ∈ twoSlice w y, (joint twoEncoder noiseOne (m, y)).toReal
    let errorMass (w : ℕ) := ∑ y, ∑ m ∈ (twoSlice w y).erase (decodeTwo y),
      (joint twoEncoder noiseOne (m, y)).toReal
    errorMass 1 = sliceMass 1 / 2 ∧ errorMass 0 = sliceMass 0 / 2 := by
  intro sliceMass errorMass
  have hμ : ∀ m m' : Fin 2, PMF.uniformFintype (Fin 2) m = PMF.uniformFintype (Fin 2) m' := by
    intro m m'
    rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  have hD : ∀ y m, hammingDist (twoEncoder (decodeTwo y)) y ≤ hammingDist (twoEncoder m) y :=
    by decide
  have h := (nearest_codeword_success_of_radial_noise twoEncoder (PMF.uniformFintype (Fin 2)) hμ
    noiseOne noiseOne_radial decodeTwo hD).2.2.1
  -- Align the decidability instances for the theorem's generic filter and the finite fixture.
  have hnearest (y : Word) (d : DecidablePred fun m : Fin 2 =>
      ∀ m', hammingDist (twoEncoder m) y ≤ hammingDist (twoEncoder m') y) :
      @Finset.filter _ _ d Finset.univ = nearest twoEncoder y := by
    unfold nearest
    ext m
    simp only [Finset.mem_filter]
  simp only [hnearest] at h
  change ∀ w, errorMass w = sliceMass w / 2 at h
  exact ⟨h 1, h 0⟩
