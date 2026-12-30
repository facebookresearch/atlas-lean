/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGroupBasePermutationGroupBaseMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for permutation group base certificates

The three transpositions on three letters have a certificate at bound two.
At bound one, the transposition of the other two letters defeats each proposed base.
An empty generator list and a malformed generator exercise the other input checks.
-/

namespace CSLibExtTest.Complexity.NPComplete.PermutationGroupBasePermutationGroupBaseMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

private abbrev instanceAt (k : Nat) : PermutationGroupBaseInstance :=
  (3, [[1, 0, 2], [2, 1, 0], [0, 2, 1]], k)

private theorem two_accepts : permutationGroupBaseDec (bitEncode (instanceAt 2)) = true := by
  simp only [permutationGroupBaseDec, bitDecode_bitEncode, decide_eq_true_eq]
  let B : Finset (Fin 3) := {0, 1}
  have hB : B.card ≤ 2 := by
    dsimp [B]
    decide
  refine ⟨by unfold WellFormed instanceAt; decide, B, hB, le_antisymm ?_ bot_le⟩
  intro g hg
  apply Subgroup.mem_bot.mpr
  have hg' : g ∈ fixingSubgroup (Equiv.Perm (Fin 3)) (B : Set (Fin 3)) := hg.2
  rw [mem_fixingSubgroup_iff] at hg'
  have h₀ : g 0 = 0 := hg' 0 (by simp [B])
  have h₁ : g 1 = 1 := hg' 1 (by simp [B])
  have h₂ : g 2 = 2 := by
    have hn₀ : g 2 ≠ 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (g.injective (h.trans h₀.symm))
    have hn₁ : g 2 ≠ 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (g.injective (h.trans h₁.symm))
    have hall : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
    exact hall _ hn₀ hn₁
  apply Equiv.ext
  intro x
  change g x = x
  fin_cases x <;> assumption

private theorem one_rejects : permutationGroupBaseDec (bitEncode (instanceAt 1)) = false := by
  have h : ¬ PermutationGroupBaseFeasible (instanceAt 1) := by
    rintro ⟨B, hcard, hbot⟩
    have hw : ∃ a : Fin 3, ∀ b ∈ B, b = a := by
      by_cases h : B.Nonempty
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, fun b hb => Finset.card_le_one.mp hcard b hb a ha⟩
      · exact ⟨0, fun b hb => (h ⟨b, hb⟩).elim⟩
    obtain ⟨a, ha⟩ := hw
    have hm : ∀ a : Fin 3, ∃ g ∈ generators (instanceAt 1), g a = a ∧ g ≠ 1 := by
      intro a
      fin_cases a
      · refine ⟨Equiv.swap (1 : Fin 3) 2, ⟨[0, 2, 1], by decide, by decide⟩, by decide, ?_⟩
        exact fun he => (by decide : (1 : Fin 3) ≠ 2) (Equiv.swap_eq_one_iff.mp he)
      · refine ⟨Equiv.swap (0 : Fin 3) 2, ⟨[2, 1, 0], by decide, by decide⟩, by decide, ?_⟩
        exact fun he => (by decide : (0 : Fin 3) ≠ 2) (Equiv.swap_eq_one_iff.mp he)
      · refine ⟨Equiv.swap (0 : Fin 3) 1, ⟨[1, 0, 2], by decide, by decide⟩, by decide, ?_⟩
        exact fun he => (by decide : (0 : Fin 3) ≠ 1) (Equiv.swap_eq_one_iff.mp he)
    obtain ⟨g, hgen, hfix, hne⟩ := hm a
    have hmem : g ∈ group (instanceAt 1) ⊓ fixingSubgroup (Equiv.Perm (Fin 3))
        (B : Set (Fin 3)) := by
      have hf : g ∈ fixingSubgroup (Equiv.Perm (Fin 3)) (B : Set (Fin 3)) := by
        rw [mem_fixingSubgroup_iff]
        exact fun b hb => (ha b hb).symm ▸ hfix
      exact ⟨Subgroup.subset_closure hgen, hf⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hne hmem
  simp [permutationGroupBaseDec, bitDecode_bitEncode, h]

example :
    ∃ p : Polynomial Nat, ∃ R : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime R ∧
        (∃ w, w.length ≤ p.eval (bitEncode (instanceAt 2)).length ∧
          R (bitEncode (instanceAt 2), w) = true) ∧
        (∀ w, w.length ≤ p.eval (bitEncode (instanceAt 1)).length →
          R (bitEncode (instanceAt 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := permutationGroupBase_mem_NP
  refine ⟨p, R, hR, (h _).mp two_accepts, ?_⟩
  intro w hw
  apply Bool.eq_false_iff.mpr
  intro hy
  have hn := (h _).mpr ⟨w, hw, hy⟩
  simp [one_rejects] at hn

private abbrev noGenerators : PermutationGroupBaseInstance := (1024, [], 1)

private abbrev duplicateImage : PermutationGroupBaseInstance := (3, [[0, 0, 2]], 2)

private theorem accepts_noGenerators : permutationGroupBaseDec (bitEncode noGenerators) = true := by
  simp only [permutationGroupBaseDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed noGenerators; decide, ∅, by decide, ?_⟩
  have h : generators noGenerators = ∅ := by
    ext p
    simp [generators, noGenerators]
  simp [group, h]

private theorem rejects_duplicateImage :
    permutationGroupBaseDec (bitEncode duplicateImage) = false := by
  have h : ¬ WellFormed duplicateImage := by unfold WellFormed duplicateImage; decide
  simp [permutationGroupBaseDec, bitDecode_bitEncode, h]

example :
    ∃ p : Polynomial Nat, ∃ R : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime R ∧
        (∃ w, w.length ≤ p.eval (bitEncode noGenerators).length ∧
          R (bitEncode noGenerators, w) = true) ∧
        (∀ w, w.length ≤ p.eval (bitEncode duplicateImage).length →
          R (bitEncode duplicateImage, w) = false) := by
  obtain ⟨p, R, hR, hs⟩ := permutationGroupBase_mem_NP
  refine ⟨p, R, hR, (hs _).mp accepts_noGenerators, ?_⟩
  intro w hw
  apply Bool.eq_false_iff.mpr
  intro hy
  have h := (hs _).mpr ⟨w, hw, hy⟩
  simp [rejects_duplicateImage] at h

end CSLibExtTest.Complexity.NPComplete.PermutationGroupBasePermutationGroupBaseMemNP
