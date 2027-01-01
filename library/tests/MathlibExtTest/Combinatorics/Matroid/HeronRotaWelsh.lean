/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.HeronRotaWelsh

open scoped Matroid

namespace MathlibExtTest.Combinatorics.Matroid.HeronRotaWelsh

open MathlibExt.Combinatorics.MatroidCharacteristicPolynomialLogConcaveAMR156Problem0026Wanted

/- For every finite matroid, the absolute coefficients around any `k ≥ 1` satisfy the log-concavity
inequality. -/
example {α : Type} (M : Matroid α) [M.Finite] (k : ℕ) (hk : 1 ≤ k) :
    charPolyAbsCoeff M (k - 1) * charPolyAbsCoeff M (k + 1) ≤ charPolyAbsCoeff M k ^ 2 :=
  characteristicPolynomialLogConcave_holds α M k hk

/-- The Boolean matroid of rank three, with characteristic polynomial `(λ - 1)³`. -/
private abbrev booleanThree := Matroid.freeOn (Set.univ : Set (Fin 3))

private theorem booleanThree_coeffs :
    charPolyAbsCoeff booleanThree 0 = 1 ∧ charPolyAbsCoeff booleanThree 1 = 3 ∧
      charPolyAbsCoeff booleanThree 2 = 3 ∧ charPolyAbsCoeff booleanThree 3 = 1 ∧
        charPolyAbsCoeff booleanThree 4 = 0 := by
  classical
  simp [charPolyAbsCoeff, charPolyCoeff, finRank, booleanThree, Matroid.eRk_freeOn]
  decide

/- At `k = 1` the theorem gives `1 · 3 ≤ 3²`. -/
example : 1 * 3 ≤ 3 ^ 2 := by
  have h := characteristicPolynomialLogConcave_holds _ booleanThree 1 le_rfl
  obtain ⟨h0, h1, h2, -, -⟩ := booleanThree_coeffs
  rwa [Nat.sub_self, h0, h1, h2] at h

/- At the constant term, `k = 3`, the next coefficient is `0` and the theorem gives `3 · 0 ≤ 1²`. -/
example : 3 * 0 ≤ 1 ^ 2 := by
  have h := characteristicPolynomialLogConcave_holds _ booleanThree 3 (by decide)
  obtain ⟨-, -, h2, h3, h4⟩ := booleanThree_coeffs
  rwa [h2, h3, h4] at h

/-- A rank-two matroid with a loop: the free matroid on `{0, 1}` with the loop `2` added. -/
private abbrev freeWithLoop := Matroid.freeOn ({0, 1} : Set (Fin 3)) ↾ Set.univ

private theorem freeWithLoop_finRank (I : Finset (Fin 3)) :
    finRank freeWithLoop I = (I ∩ {0, 1}).card := by
  rw [finRank, Matroid.restrict_eRk_eq _ (Set.subset_univ _), ← Matroid.eRk_inter_ground,
    Matroid.freeOn_ground, Matroid.eRk_freeOn Set.inter_subset_right, ← Set.ncard_def,
    ← Set.ncard_coe_finset]
  simp

/- The theorem also covers matroids with a loop, where every coefficient is `0`. -/
example : charPolyAbsCoeff freeWithLoop 0 = 0 ∧ charPolyAbsCoeff freeWithLoop 1 = 0 ∧
    charPolyAbsCoeff freeWithLoop 2 = 0 := by
  classical
  have hE : finRank freeWithLoop freeWithLoop.E = 2 := by
    simpa using freeWithLoop_finRank Finset.univ
  simp only [charPolyAbsCoeff, charPolyCoeff, hE, freeWithLoop_finRank]
  simp
  decide

end MathlibExtTest.Combinatorics.Matroid.HeronRotaWelsh
