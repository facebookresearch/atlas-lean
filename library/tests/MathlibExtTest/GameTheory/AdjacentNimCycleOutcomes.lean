/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AdjacentNimCycleOutcomes

open MathlibExt.GameTheory.AdjacentNim

namespace MathlibExtTest.GameTheory.AdjacentNimCycleOutcomes

-- Independent finite search over residual weights, not over parities of minimum indices.
private def search : ℕ → List ℕ → Bool
  | 0, _ | _ + 1, [] => false
  | n + 1, a :: t => (List.range a).any fun r => !search n (after t r)

private lemma search_correct (n : ℕ) (l : List ℕ) (h : l.sum ≤ n) : search n l = true ↔ Wins l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [search, not_wins_nil]
    | cons a t =>
      simp only [List.sum_cons] at h
      obtain rfl : a = 0 := by omega
      simp [search, wins_cons]
  | succ n ih =>
    cases l with
    | nil => simp [search, not_wins_nil]
    | cons a t =>
      have bound (r) (hr : r < a) : (after t r).sum ≤ n := by
        cases r <;> simp [after, List.sum_cons] at * <;> omega
      simp only [search, List.any_eq_true, List.mem_range, Bool.not_eq_true', wins_cons]
      constructor
      · rintro ⟨r, hr, hfalse⟩
        exact ⟨r, hr, fun hw => Bool.false_ne_true (hfalse ▸ (ih _ (bound r hr)).mpr hw)⟩
      · rintro ⟨r, hr, hlose⟩
        exact ⟨r, hr, Bool.eq_false_iff.mpr (mt (ih _ (bound r hr)).mp hlose)⟩

private lemma wins_iff_search (l : List ℕ) : Wins l ↔ search l.sum l = true :=
  (search_correct l.sum l (Nat.le_refl _)).symm

-- A deletion goes straight to the successor; a partial reduction keeps the residual for
-- the next lap. On a one-vertex circuit a partial reduction keeps the same vertex current.
example : after [3, 4] 0 = [3, 4] ∧ after [3, 4] 1 = [3, 4, 1] ∧ after [] 2 = [2] := by decide

-- Mixed unit and non-unit positions, including a forced loss with three surviving heaps.
example : ¬ Wins [] ∧ Wins [4] ∧ ¬ Wins [1, 2] ∧ Wins [2, 1] ∧ ¬ Wins [3, 2, 1] := by
  simp only [wins_iff_search]
  decide

-- The same tied minimum (2) occurs on both parities; rotating the start reverses the outcome.
example : Wins [3, 2, 2, 4] ∧ ¬ Wins [2, 2, 4, 3] ∧ Wins [2, 2, 2] := by
  simp only [wins_iff_search]
  decide

end MathlibExtTest.GameTheory.AdjacentNimCycleOutcomes
