/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BCHOddSyndromes
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Distinguishing a forced even syndrome from a new odd constraint -/

namespace Cslib.CodingTheory.BCHMomentTests

open BCHMoment LinearCode Module Finset

private abbrev B := ZMod 2
private abbrev E := GaloisField 2 2
private noncomputable local instance : Fintype E := Fintype.ofFinite E
private noncomputable local instance : DecidableEq E := Classical.decEq _
private lemma four : Fintype.card E = 4 :=
  Fintype.card_eq_nat_card.trans (GaloisField.card 2 2 (by decide))
private noncomputable def a : Fin 3 ≃ Eˣ := (Fintype.equivFinOfCardEq (show Fintype.card Eˣ = 3 by
  rw [Fintype.card_units, four])).symm

private lemma moment_one (j : ℕ) : moment a j 1 = if 3 ∣ j then -1 else 0 := by
  classical
  have he := Equiv.sum_comp a (fun x : Eˣ ↦ (x : E) ^ j)
  rw [FiniteField.sum_pow_units, four] at he
  simpa [moment, LinearMap.sum_apply] using he

-- All ones passes exponents 1 and 2 but fails at 3. Redundant doubling does not
-- authorize skipping the next odd check. The distance-three code has a weight-three word.
example : moment a 1 1 = 0 ∧ moment a 2 1 = 0 ∧ moment a 3 1 ≠ 0 ∧
    (1 : Fin 3 → B) ∈ oddCode a 3 ∧ (1 : Fin 3 → B) ∉ oddCode a 4 ∧ (oddCode a 3).minDist = 3 := by
  have h1 : moment a 1 1 = 0 := by rw [moment_one]; norm_num
  have h2 : moment a 2 1 = 0 := by simpa [h1] using moment_double a 1 1
  have h3 : moment a 3 1 ≠ 0 := by rw [moment_one]; simp
  have hc : (1 : Fin 3 → B) ∈ oddCode a 3 := by
    apply (mem_oddCode_iff ..).mpr
    intro j hj hl
    interval_cases j <;> assumption
  refine ⟨h1, h2, h3, hc, fun h ↦ h3 ((mem_oddCode_iff ..).mp h 3 (by decide) (by decide)), ?_⟩
  apply le_antisymm _ (oddCode_parameters a a.injective 3).1
  have hu := minDist_le hc (oddCode a 3).zero_mem (by decide)
  exact hu.trans (by decide)

-- Seven labels over GF(8). At designed distance four the first odd moment plus a single
-- parity bit leaves at least three binary dimensions; two extension checks would guarantee one.
example (α : Fin 7 ↪ (GaloisField 2 3)ˣ) :
    let C := oddCode α 3 ⊓ (∑ i : Fin 7, LinearMap.proj (R := B) (φ := fun _ ↦ B) i).ker
    4 ≤ C.minDist ∧ 3 ≤ finrank B C := by
  intro C
  have ⟨hd, hr⟩ := even_parameters α α.injective 1
  change 7 ≤ finrank B C + finrank B (GaloisField 2 3) * 1 + 1 at hr
  rw [GaloisField.finrank 2 (by decide : 3 ≠ 0)] at hr
  exact ⟨hd, by omega⟩

end Cslib.CodingTheory.BCHMomentTests
