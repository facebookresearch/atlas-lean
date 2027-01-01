/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomial

namespace MathlibExtTest.Combinatorics.MatroidReducedCharacteristicPolynomial

open MathlibExt.Combinatorics.MatroidCharacteristicPolynomialLogConcaveAMR156Problem0026Wanted
open MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomialWanted
open scoped Matroid

/-- The Boolean matroid of rank four, with reduced characteristic polynomial `(λ - 1)³`. -/
private abbrev booleanFour := Matroid.freeOn (Set.univ : Set (Fin 4))

private theorem booleanFour_finRank : finRank booleanFour booleanFour.E = 4 := by
  simp [finRank, booleanFour]

private theorem booleanFour_coeffs :
    reducedCharPolyCoeff booleanFour 0 = 1 ∧ reducedCharPolyCoeff booleanFour 1 = 3 ∧
      reducedCharPolyCoeff booleanFour 2 = 3 ∧ reducedCharPolyCoeff booleanFour 3 = 1 := by
  classical
  simp [reducedCharPolyCoeff, charPolyCoeff, finRank, booleanFour, Matroid.eRk_freeOn,
    Finset.sum_range_succ]
  decide

/- At `k = 1` the theorem gives `μ₀ μ₂ ≤ μ₁²`, that is `1 · 3 ≤ 3²`. -/
example : reducedCharPolyCoeff booleanFour 0 * reducedCharPolyCoeff booleanFour 2 ≤
    reducedCharPolyCoeff booleanFour 1 ^ 2 := by
  have h := reducedCharPolyCoeff_logConcave booleanFour 1 (by decide)
    (by rw [booleanFour_finRank]; decide)
  simpa using h

/- At `k = 2` the theorem gives `μ₁ μ₃ ≤ μ₂²`, that is `3 · 1 ≤ 3²`, a strict inequality. -/
example : reducedCharPolyCoeff booleanFour 1 * reducedCharPolyCoeff booleanFour 3 <
    reducedCharPolyCoeff booleanFour 2 ^ 2 := by
  have h := reducedCharPolyCoeff_logConcave booleanFour 2 (by decide)
    (by rw [booleanFour_finRank]; decide)
  obtain ⟨-, h1, h2, h3⟩ := booleanFour_coeffs
  rw [h1, h2, h3] at h ⊢
  decide

/-- A rank-four matroid with a loop: the free matroid on `{0, 1, 2, 3}` with the loop `4`
added. -/
private abbrev freeWithLoop :=
  Matroid.freeOn ({0, 1, 2, 3} : Set (Fin 5)) ↾ Set.univ

private theorem freeWithLoop_finRank : finRank freeWithLoop freeWithLoop.E = 4 := by
  simp [finRank, freeWithLoop, Set.encard_insert_of_notMem]
  rfl

/- The theorem also covers matroids with a loop, where every `μ_k` vanishes. -/
example : reducedCharPolyCoeff freeWithLoop 0 * reducedCharPolyCoeff freeWithLoop 2 ≤
    reducedCharPolyCoeff freeWithLoop 1 ^ 2 :=
  reducedCharPolyCoeff_logConcave freeWithLoop 1 (by decide)
    (by rw [freeWithLoop_finRank]; decide)

/- For every finite matroid, the three consecutive coefficients around any interior index
satisfy the log-concavity inequality. -/
example {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) (hk : 0 < k)
    (hkr : k + 1 < finRank M M.E) :
    reducedCharPolyCoeff M (k - 1) * reducedCharPolyCoeff M (k + 1) ≤
      reducedCharPolyCoeff M k ^ 2 :=
  reducedCharPolyCoeff_logConcave M k hk hkr

end MathlibExtTest.Combinatorics.MatroidReducedCharacteristicPolynomial
