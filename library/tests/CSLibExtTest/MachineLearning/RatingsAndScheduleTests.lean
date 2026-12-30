/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RatingsAndSchedule

/-!
# The ranking of a Bradley–Terry fit depends on who plays whom: examples

* A cycle of three players with `q = 7/10`: with weight `2` on the pair `{0, 1}` and `1` on the
  two others there is a fit, and every fit has `s₁ < s₂ < s₀`; with equal weights every fit has
  equal ratings.
* Players `0` to `3` compared only with player `3`: player `0` beats every other player with probability
  `51/100`, and the two others beat player `3` with probability `99/100`; every fit rates player `0`
  below players `1` and `2`.
* Three players with `0` beating `1` and `2` and `1` beating `2`, the pair `{0, 1}` not compared:
  every fit rates player `1` above player `0`.
-/

namespace CSLibExtTest.RatingsAndSchedule

open Cslib.MachineLearning.EloRating

-- The cycle with `q = 7/10`.
private noncomputable abbrev cycleP : Fin 3 → Fin 3 → ℝ :=
  !![1 / 2, 7 / 10, 3 / 10; 3 / 10, 1 / 2, 7 / 10; 7 / 10, 3 / 10, 1 / 2]

-- Weight `2` on the pair `{0, 1}` and `1` on the two others: there is a fit, and every fit has
-- `s₁ < s₂ < s₀`.
example (σ : ℝ) (hσ : 0 < σ) :
    (∃ s, IsFit σ !![0, 2, 1; 2, 0, 1; 1, 1, 0] cycleP s) ∧
      ∀ s, IsFit σ !![0, 2, 1; 2, 0, 1; 1, 1, 0] cycleP s → s 1 < s 2 ∧ s 2 < s 0 := by
  have h := cycle_schedule_decides (q := 7 / 10) (a := 2) (c := 1) hσ
    (w := !![0, 2, 1; 2, 0, 1; 1, 1, 0]) (P := cycleP)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) rfl rfl rfl
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cycleP]) rfl rfl rfl
  exact ⟨h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun s hs ↦ (h.2 s hs).1 (by norm_num) (by norm_num) (by norm_num)⟩

-- Equal weights: every fit has equal ratings.
example (σ : ℝ) (hσ : 0 < σ) (s : EuclideanSpace ℝ (Fin 3))
    (hs : IsFit σ !![0, 1, 1; 1, 0, 1; 1, 1, 0] cycleP s) : s 0 = s 1 ∧ s 1 = s 2 := by
  have h := cycle_schedule_decides (q := 7 / 10) (a := 1) (c := 1) hσ
    (w := !![0, 1, 1; 1, 0, 1; 1, 1, 0]) (P := cycleP)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) rfl rfl rfl
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cycleP]) rfl rfl rfl
  exact (h.2 s hs).2 one_pos rfl

-- Player `0` beats players `1`, `2` and `3` with probability `51/100`; players `1` and `2` beat
-- player `3` with probability `99/100`.
private noncomputable abbrev strongP : Fin 4 → Fin 4 → ℝ :=
  !![1 / 2, 51 / 100, 51 / 100, 51 / 100;
     49 / 100, 1 / 2, 1 / 2, 99 / 100;
     49 / 100, 1 / 2, 1 / 2, 99 / 100;
     49 / 100, 1 / 100, 1 / 100, 1 / 2]

-- Compared only with player `3`, player `0` is rated below players `1` and `2`.
example (σ : ℝ) (hσ : 0 < σ) (s : EuclideanSpace ℝ (Fin 4))
    (hs : IsFit σ !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 0] strongP s) :
    (∀ j : Fin 4, j ≠ 0 → 1 / 2 < strongP 0 j) ∧ s 0 < s 1 ∧ s 0 < s 2 := by
  have h := common_opponent_fits hσ (w := !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 0])
    (P := strongP) 3
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (by intro i j hi hj hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i hi; fin_cases i <;> simp_all)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [strongP])
    (by intro i hi; fin_cases i <;> first | exact absurd rfl hi | norm_num [strongP])
  refine ⟨fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | norm_num [strongP], ?_, ?_⟩
  · exact (h.2.2 s hs 0 1 (by decide) (by decide)).2 (by norm_num [strongP])
  · exact (h.2.2 s hs 0 2 (by decide) (by decide)).2 (by norm_num [strongP])

-- `0` beats `1` (51/100) and `2` (6/10), `1` beats `2` (99/100); without games between `0` and
-- `1`, every fit rates `1` above `0`.
example (σ : ℝ) (hσ : 0 < σ) (s : EuclideanSpace ℝ (Fin 3))
    (hs : IsFit σ !![0, 0, 1; 0, 0, 1; 1, 1, 0]
      !![1 / 2, 51 / 100, 6 / 10; 49 / 100, 1 / 2, 99 / 100; 4 / 10, 1 / 100, 1 / 2] s) :
    s 0 < s 1 := by
  have h := common_opponent_fits hσ (w := !![0, 0, 1; 0, 0, 1; 1, 1, 0])
    (P := !![1 / 2, 51 / 100, 6 / 10; 49 / 100, 1 / 2, 99 / 100; 4 / 10, 1 / 100, 1 / 2]) 2
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (by intro i j hi hj hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i hi; fin_cases i <;> simp_all)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i hi; fin_cases i <;> first | exact absurd rfl hi | norm_num)
  exact (h.2.2 s hs 0 1 (by decide) (by decide)).2 (by norm_num)

end CSLibExtTest.RatingsAndSchedule
