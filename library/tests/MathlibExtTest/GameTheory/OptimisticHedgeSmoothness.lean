/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OptimisticHedgeSmoothness

/-!
# Tests for the higher-order smoothness of Optimistic Hedge

* In an asymmetric `2 × 2` game with losses in `[0, 1]`, played by Optimistic Hedge, every finite
  difference of order `h ≤ log₂ T` with `h ≤ t ≤ T - h` obeys the bound.
* The losses of round `0` are `0` and the strategies of round `1` are uniform; in round `2`, the
  first player, whose first action always loses `0` and second action `1`, moves its weight to its
  first action.
-/

namespace MathlibExtTest.GameTheory.OptimisticHedgeSmoothness

open MathlibExt.GameTheory.OptimisticHedgeSmoothness

/-- An asymmetric `2 × 2` game with losses in `[0, 1]`: player `0` loses `1` exactly when it plays
its second action, and player `1` loses `1` exactly when it matches player `0`. -/
def game : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun i s =>
  if i = 0 then (if s 0 = 0 then 0 else 1) else (if s 0 = s 1 then 1 else 0)

theorem game_mem (i : Fin 2) (s : Fin 2 → Fin 2) : 0 ≤ game i s ∧ game i s ≤ 1 := by
  unfold game
  split_ifs <;> norm_num

example : ∃ (c : ℝ) (C : ℕ), 0 < c ∧ 0 < C ∧ ∀ (T : ℕ) (η : ℝ), 1 ≤ T → 0 < η →
    η ≤ c / (2 * (Real.logb 2 T + 3)) → ∀ (h t : ℕ), (h : ℝ) ≤ Real.logb 2 T → 1 ≤ t → h ≤ t →
      t + h ≤ T → ∀ i (a : Fin 2),
        |(fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun (n := fun _ => 2) game η τ).2 i a) t|
          ≤ ((C : ℝ) * 2 * η) ^ h * ((h + 1 : ℕ) : ℝ) ^ (C * (h + 1)) := by
  obtain ⟨c, C, hc, hC, hall⟩ := abs_fwdDiff_iter_optimisticHedge_loss_le
  refine ⟨c, C, hc, hC, fun T η hT hη hηc h t hlog ht1 hht htT i a => ?_⟩
  have := hall 2 (fun _ => 2) game game_mem T η hT hη (by simpa using hηc) h t hlog ht1 hht htT
    i a
  simpa using this

example (η : ℝ) (i : Fin 2) (a : Fin 2) :
    (optimisticHedgeRun (n := fun _ => 2) game η 0).2 i a = 0 ∧
      (optimisticHedgeRun (n := fun _ => 2) game η 0).1 i a = 1 / 2 := by
  simp [optimisticHedgeRun]

theorem loss_one (η : ℝ) :
    (optimisticHedgeRun (n := fun _ => 2) game η 1).2 0 = ![0, 1] := by
  funext a
  simp only [optimisticHedgeRun, MathlibExt.GameTheory.CorrelatedEquilibrium.pureCost,
    MathlibExt.GameTheory.CorrelatedEquilibrium.othersWeight, game]
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp]
  fin_cases a
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

example (η : ℝ) :
    (optimisticHedgeRun (n := fun _ => 2) game η 1).1 0 0 = 1 / (1 + Real.exp (-2 * η)) := by
  have h := loss_one η
  simp only [optimisticHedgeRun] at h ⊢
  rw [h]
  simp [MathlibExt.GameTheory.OptimisticHedge.expWeight, Fin.sum_univ_two]
  field_simp

/-! ### The page's definition `optimisticHedge` -/

section Definition

open MathlibExt.GameTheory.OptimisticHedge MathlibExt.GameTheory.Regret

-- The plays and losses of `optimisticHedge` are those of the run.
example (η : ℝ) (hη : 0 < η) (t : ℕ) :
    (optimisticHedge 2 (fun _ => 2) game game_mem η hη).1.1 t =
        (optimisticHedgeRun (n := fun _ => 2) game η t).1 ∧
      (optimisticHedge 2 (fun _ => 2) game game_mem η hη).1.2 t =
        (optimisticHedgeRun (n := fun _ => 2) game η t).2 :=
  ⟨rfl, rfl⟩

-- Every play is a mixed strategy.
example (η : ℝ) (hη : 0 < η) (t : ℕ) (i : Fin 2) :
    IsSimplex ((optimisticHedge 2 (fun _ => 2) game game_mem η hη).1.1 t i) :=
  (optimisticHedge 2 (fun _ => 2) game game_mem η hη).2.1 t i

-- In round `1`, player `0` loses `0` with its first action and `1` with its second, so its play in
-- round `2` puts weight `1 / (1 + e^{-2η})` on the first action.
example (η : ℝ) (hη : 0 < η) :
    (optimisticHedge 2 (fun _ => 2) game game_mem η hη).1.2 1 0 = ![0, 1] ∧
      (optimisticHedge 2 (fun _ => 2) game game_mem η hη).1.1 1 0 0 =
        1 / (1 + Real.exp (-2 * η)) := by
  refine ⟨loss_one η, ?_⟩
  have h := loss_one η
  change (optimisticHedgeRun (n := fun _ => 2) game η 1).1 0 0 = _
  simp only [optimisticHedgeRun] at h ⊢
  rw [h]
  simp [expWeight, Fin.sum_univ_two]
  field_simp

end Definition

end MathlibExtTest.GameTheory.OptimisticHedgeSmoothness
