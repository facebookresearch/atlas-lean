/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.HistoireDHermite
import Mathlib.Data.Fin.VecNotation

open DyckStep Finset
open scoped Nat

/-- The Dyck path `U U D U D D` of semilength `3`. -/
def uududd : DyckWord := ⟨[U, U, D, U, D, D], by decide, by
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp⟩

-- Its up-steps reach the heights `1`, `2`, `2`; there is no fourth up-step.
example : uududd.upStepHeight 0 = 1 ∧ uududd.upStepHeight 1 = 2 ∧
    uududd.upStepHeight 2 = 2 ∧ uududd.upStepHeight 3 = 0 := by
  decide

-- `(1, 2, 2)` is an up-step height sequence; `(1, 3)` and `(2, 2)` are not.
example : (![1, 2, 2] : Fin 3 → ℕ) ∈ DyckWord.upStepHeightSeqs 3 := by decide
example : (![1, 3] : Fin 2 → ℕ) ∉ DyckWord.upStepHeightSeqs 2 := by decide
example : (![2, 2] : Fin 2 → ℕ) ∉ DyckWord.upStepHeightSeqs 2 := by decide

-- The five Dyck paths of semilength `3` have the height sequences
-- `(1,1,1)`, `(1,1,2)`, `(1,2,1)`, `(1,2,2)`, `(1,2,3)`.
example : (DyckWord.upStepHeightSeqs 3).card = 5 := by decide

-- The histoires d'Hermite of sizes `1` to `4`: `1, 3, 15, 105` (perfect matchings).
example : Fintype.card (HistoireDHermite 1) = 1 := by
  rw [HistoireDHermite.card_histoireDHermite]; rfl
example : Fintype.card (HistoireDHermite 4) = 105 := by
  rw [HistoireDHermite.card_histoireDHermite]; rfl

-- The count, computed from the definition: `1 + 2 = 3` histoires of size `2`
-- (`U D U D` has labels `1, 1`, `U U D D` has labels `1, {1, 2}`).
example : Fintype.card (HistoireDHermite 2) = 3 := by decide +kernel

-- Indecomposable histoires of sizes `1, 2, 3, 4`: `1, 2, 10, 74`.
example : Nat.card {x : HistoireDHermite 1 // x.IsIndecomposable} = 1 := by
  rw [HistoireDHermite.card_indecomposable_histoireDHermite]; decide
example : Nat.card {x : HistoireDHermite 3 // x.IsIndecomposable} = 10 := by
  rw [HistoireDHermite.card_indecomposable_histoireDHermite]; decide
example : Nat.card {x : HistoireDHermite 4 // x.IsIndecomposable} = 74 := by
  rw [HistoireDHermite.card_indecomposable_histoireDHermite]; decide

-- The first-return decomposition for `n = 2`, `5‼ = h'₁ · 3‼ + h'₂ · 1‼ + h'₃ · 1`, recovers
-- `h'₃ = 15 - 3 - 2 = 10` from `h'₁ = 1` and `h'₂ = 2`.
example : Nat.card {x : HistoireDHermite 3 // x.IsIndecomposable} = 10 := by
  have h := HistoireDHermite.doubleFactorial_eq_sum_card_indecomposable 2
  have h1 : Nat.card {x : HistoireDHermite 1 // x.IsIndecomposable} = 1 := by
    rw [HistoireDHermite.card_indecomposable_histoireDHermite]; decide
  have h2 : Nat.card {x : HistoireDHermite 2 // x.IsIndecomposable} = 2 := by
    rw [HistoireDHermite.card_indecomposable_histoireDHermite]; decide
  simp only [sum_range_succ, range_zero, sum_empty, h1, h2] at h
  norm_num [Nat.doubleFactorial] at h
  change Nat.card {x : HistoireDHermite (2 + 1) // x.IsIndecomposable} = 10
  omega

-- The encoding by heights with weight `1` counts Dyck paths: `c₃ = 5`.
example : Fintype.card {p : DyckWord // p.semilength = 3} = 5 := by
  have h := DyckWord.sum_prod_upStepHeight (fun _ => 1) 3
  simp at h
  rw [h]
  decide
