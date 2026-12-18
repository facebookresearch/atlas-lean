/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.JustesenGeneratorEntries
import Mathlib.FieldTheory.Finite.GaloisField
meta import CSLibExt.Coding.JustesenGeneratorEntries
meta import Mathlib.Data.ZMod.Defs

/-! # Binary powering charges and generator columns over the four-element field -/

namespace Cslib.CodingTheory.JustesenTests.GeneratorEntries

open Justesen LinearCode Module

private abbrev K := ZMod 2
private def binary := (LinearEquiv.funUnique (Fin 1) K K).symm

-- 13 has four bits with three ones: seven powering products, then the coefficient product.
#guard generatorEntry binary 13 0 1 false 0 == (1, 8)
#guard generatorEntry binary 13 0 1 true 0 == (1, 9)
#guard generatorEntry binary 0 0 1 false 0 == (1, 1)

private abbrev E := GaloisField 2 2
private noncomputable def φ : E ≃ₗ[K] (Fin 2 → K) :=
  (finBasisOfFinrankEq K E (GaloisField.finrank 2 (by decide : 2 ≠ 0))).equivFun

private lemma card_four : Nat.card E = 4 := GaloisField.card 2 2 (by decide)

-- At maximal outer dimension, the binary generator has six rows and twelve columns; its range
-- equals the existing code, not just a subspace of dimension six in the same ambient space.
example : Nat.card (Eˣ × Fin (2 + 2)) = 12 ∧
    ofGenerator (generatorMatrix φ 3) = code φ.toAddEquiv 3 (by rw [card_four]) ∧
    finrank K (ofGenerator (generatorMatrix φ 3)) = 6 := by
  refine ⟨?_, ofGenerator_generatorMatrix φ (by rw [card_four])⟩
  rw [Justesen.length, card_four]

-- At degree two, the second side multiplies by a third power. Every nonzero evaluation point
-- of GF(4) has cube one, so that particular two-bit output recovers the unit vector exactly.
example (a : Eˣ) (j b : Fin 2) :
    generatorMatrix φ 3 (2, j) (a, Fin.natAdd 2 b) = (Pi.single j 1 : Fin 2 → K) b := by
  let : Fintype E := Fintype.ofFinite _
  have ha : (a : E) ^ 3 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (a : E) a.ne_zero
    rwa [Fintype.card_eq_nat_card, card_four] at h
  simp only [generatorMatrix, Fin.addCases_right]
  rw [(generatorEntry_spec φ _ _ _ true _).1]
  change φ (φ.symm (Pi.single j 1) * (a : E) ^ 3) b = _
  simp [ha]

end Cslib.CodingTheory.JustesenTests.GeneratorEntries
