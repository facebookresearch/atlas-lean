/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeTExistsCliqueFreeThreeIndepNumLe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A consequence of Kim's independence bound

At every sufficiently large order there is a triangle-free graph in which every independent
set has strictly fewer than half the vertices.
-/

namespace MathlibExtTest.Combinatorics.SimpleGraph.RamseyThreeTExistsCliqueFreeThreeIndepNumLe

open Filter
open MathlibExt.Combinatorics.RamseyThreeTWanted

example : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ 2 * G.indepNum < n := by
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1 / 400)
  filter_upwards [exists_cliqueFree_three_indepNum_le, eventually_gt_atTop 1, hlog]
    with n ⟨G, hG, hα⟩ hn hlogn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'.le
  have hlogn' : Real.log (n : ℝ) ≤ (1 / 400) * n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      using hlogn
  have hsqrt : Real.sqrt ((n : ℝ) * Real.log n) ≤ n / 20 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hlogn' (Nat.cast_nonneg n)]
  refine ⟨G, hG, ?_⟩
  have h : 2 * (G.indepNum : ℝ) < n := by linarith
  exact_mod_cast h

end MathlibExtTest.Combinatorics.SimpleGraph.RamseyThreeTExistsCliqueFreeThreeIndepNumLe
