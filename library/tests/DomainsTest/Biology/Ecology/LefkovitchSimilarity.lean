/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LefkovitchSimilarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the similarity of Lefkovitch and pseudo-Leslie matrices

* For the Lefkovitch matrix with rows `1, 3` and `0.4, 0.55`, the conjugating matrix has rows
  `1, -1.375` and `0, 1`, and the first row of the pseudo-Leslie matrix is `1.55, 1.625`.
* With one stage class, the conjugating matrix is the identity and the first row of the
  pseudo-Leslie matrix is the fertility.
* With all stasis rates `0`, the Lefkovitch matrix is the Leslie matrix with the same fertilities
  and transition rates, the conjugating matrix is the identity, and the first row of the
  pseudo-Leslie matrix is the fertilities.
-/

namespace DomainsTest.Biology.Ecology.LefkovitchSimilarity

open Matrix Finset Domains.Biology.Ecology.LefkovitchSimilarity
open MathlibExt.Biology.Ecology.Leslie (leslieMatrix leslieMatrix_apply)

/-- For the Lefkovitch matrix with rows `1, 3` and `0.4, 0.55`, the conjugating matrix has rows
`1, -1.375` and `0, 1`. -/
example : simMatrix (![2 / 5, 0] : Fin 2 → ℝ) ![0, 11 / 20] = !![1, -11 / 8; 0, 1] := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  have p1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  have c01 : Ico (0 : Fin 2) 1 = {0} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [simMatrix_apply, stasisSum_def, Finset.esymm_map_val]
     norm_num [transitionProd_def, h0, h1, p1, c01])

/-- For the Lefkovitch matrix with rows `1, 3` and `0.4, 0.55`, the first row of the
pseudo-Leslie matrix is `1.55, 1.625`. -/
example : pseudoLeslieRow (![1, 3] : Fin 2 → ℝ) ![2 / 5, 0] ![0, 11 / 20] = ![31 / 20, 13 / 8] := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  have p1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  have p2 : (({1} : Finset (Fin 2)).powersetCard 2) = ∅ := by decide
  have i0 : Iic (0 : Fin 2) = {0} := by decide
  have i1 : Iic (1 : Fin 2) = {0, 1} := by decide
  have c01 : Ico (0 : Fin 2) 1 = {0} := by decide
  funext j
  fin_cases j
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    norm_num [transitionProd_def, h0, p1, i0]
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    norm_num [transitionProd_def, h0, h1, p1, p2, i1, c01]

/-- With one stage class, the conjugating matrix is the identity. -/
example (b c : Fin 1 → ℝ) : simMatrix b c = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [simMatrix_apply, stasisSum_def, Finset.esymm_map_val]
  simp [transitionProd_def]

/-- With one stage class, the first row of the pseudo-Leslie matrix is the fertility. -/
example (f b c : Fin 1 → ℝ) : pseudoLeslieRow f b c = f := by
  have p1 : ((∅ : Finset (Fin 1)).powersetCard 1) = ∅ := powersetCard_eq_empty.2 (by simp)
  have i0 : Iic (0 : Fin 1) = {0} := by decide
  funext j
  fin_cases j
  simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val, transitionProd_def]
  simp [p1, i0]

/-- With all stasis rates `0`, the Lefkovitch matrix is the Leslie matrix with the same fertilities
and transition rates. -/
example {n : ℕ} (f b : Fin n → ℝ) : lefkovitchMatrix f b 0 = leslieMatrix f b := by
  ext i j
  rw [lefkovitchMatrix_apply, leslieMatrix_apply]
  split_ifs <;> simp

/-- With all stasis rates `0`, the signed elementary symmetric sums of positive degree are `0`. -/
theorem stasisSum_zero_rates {n : ℕ} (i : Fin n) {p : ℕ} (hp : 0 < p) :
    stasisSum (0 : Fin n → ℝ) i p = 0 := by
  rw [stasisSum_def, Finset.esymm_map_val]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun t ht => ?_)
  obtain ⟨k, hk⟩ : t.Nonempty := by
    rw [← card_pos, (mem_powersetCard.1 ht).2]
    exact hp
  exact prod_eq_zero hk rfl

/-- With all stasis rates `0`, the conjugating matrix is the identity. -/
example {n : ℕ} (b : Fin n → ℝ) : simMatrix b 0 = 1 := by
  ext i j
  rw [simMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [stasisSum_def, transitionProd_def]
  · rw [ite_eq_right hij]
    split_ifs with hle
    · rw [stasisSum_zero_rates i (by rw [Fin.le_iff_val_le_val] at hle; omega), zero_div]
    · rfl

/-- With all stasis rates `0`, the first row of the pseudo-Leslie matrix is the fertilities. -/
example {n : ℕ} (f b : Fin n → ℝ) : pseudoLeslieRow f b 0 = f := by
  funext j
  rw [pseudoLeslieRow_def, stasisSum_zero_rates _ (Nat.succ_pos _), zero_div, neg_zero, zero_add,
    sum_eq_single j]
  · simp [stasisSum_def, transitionProd_def]
  · intro k hk hkj
    have hlt : k.val < j.val := by
      have := mem_Iic.1 hk
      rw [Fin.le_iff_val_le_val] at this
      exact lt_of_le_of_ne this (fun h => hkj (Fin.ext h))
    rw [stasisSum_zero_rates k (by omega), zero_div, zero_mul]
  · simp

end DomainsTest.Biology.Ecology.LefkovitchSimilarity
