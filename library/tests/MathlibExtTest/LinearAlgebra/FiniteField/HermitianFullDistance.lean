/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.HermitianFullDistance
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

namespace Matrix.FullDistanceTests

private abbrev K := ZMod 2
private abbrev F := GaloisField 2 2
private abbrev Small := Matrix (Fin 1) (Fin 1) F

private theorem base_order : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
private theorem quadratic : Module.finrank K F = 2 := GaloisField.finrank 2 (by decide)

-- The four scalar seeds and the additional word give five words in dimension two.
example : (hermitianBlockCode 2 (Set.univ : Set Small)).ncard = 5 := by
  have hZ : (Set.univ : Set Small).Pairwise fun A B => IsUnit (A - B) := by
    intro A _ B _ hn
    rw [isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero]; apply sub_ne_zero.mpr
    intro he; apply hn; ext i j; fin_cases i; fin_cases j; exact he
  have hc := (hermitianBlockCode_fullDistance K F quadratic (by decide : 0 < 1) Set.univ hZ).1
  rw [base_order, Set.ncard_univ] at hc
  have h : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  have hS : Nat.card Small = 4 := by
    change Nat.card (Fin 1 → Fin 1 → F) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, h]; decide
  simpa only [hS] using hc

-- In dimension four the 17 words are Hermitian for squaring in 𝔽₄, and all differences are units.
example : ∃ Y : Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F), Y.ncard = 17 ∧
    (∀ A ∈ Y, ∀ i j, A i j = A j i ^ 2) ∧ Y.Pairwise fun A B => IsUnit (A - B) := by
  have size : (2 : ℕ) ^ (2 * 2) + 1 = 17 := by decide
  simpa only [base_order, size] using exists_hermitian_fullDistance_code K F quadratic 2 (by decide)

end Matrix.FullDistanceTests
