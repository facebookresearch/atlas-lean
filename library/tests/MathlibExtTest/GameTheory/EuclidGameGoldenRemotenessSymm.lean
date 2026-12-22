/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EuclidGameGoldenRemotenessSymm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open SpragueGrundy
open scoped goldenRatio

local instance : DecidableEq euclidGame.Pos := euclidGame.eqDec

private theorem remoteness_of_single_move {p q : euclidGame.Pos} (hm : euclidGame.moves p = {q})
    {r : ℕ} (hr : smithRemoteness euclidGame q = r) : smithRemoteness euclidGame p = 1 + r := by
  rw [smithRemoteness_eq, hm, Finset.image_singleton, hr]
  split_ifs with he hv
  · rw [Finset.mem_singleton.mp (Finset.mem_filter.mp (Finset.min'_mem _ he)).1]
  · rw [Finset.max'_singleton]
  · exact (hv (Finset.singleton_nonempty _)).elim

private theorem remoteness_root : smithRemoteness euclidGame (1, 1) = 0 :=
  smithRemoteness_of_moves_eq_empty _ _ (by decide)

private theorem remoteness_two_one : smithRemoteness euclidGame (2, 1) = 1 :=
  remoteness_of_single_move (by decide) remoteness_root

private theorem remoteness_one_two : smithRemoteness euclidGame (1, 2) = 1 :=
  remoteness_of_single_move (by decide) remoteness_root

private theorem remoteness_two_three : smithRemoteness euclidGame (2, 3) = 2 :=
  remoteness_of_single_move (by decide) remoteness_two_one

private theorem remoteness_three_five : smithRemoteness euclidGame (3, 5) = 3 :=
  remoteness_of_single_move (q := (3, 2)) (by decide) <|
    remoteness_of_single_move (q := (1, 2)) (by decide) remoteness_one_two

private theorem remoteness_two_five : smithRemoteness euclidGame (2, 5) = 3 := by
  let q : euclidGame.Pos := (2, 3)
  let r : euclidGame.Pos := (2, 1)
  have hm : euclidGame.moves (2, 5) = {q, r} := by decide +revert
  have hq : smithRemoteness euclidGame q = 2 := remoteness_two_three
  have hr : smithRemoteness euclidGame r = 1 := remoteness_two_one
  refine (smithRemoteness_eq euclidGame (2, 5)).trans ?_
  rw [hm, Finset.image_insert, Finset.image_singleton, hq, hr]
  decide

-- Near the lower endpoint: the move skipping a row leaves an N-position, so the
-- winning move to (2,3) determines the remoteness.
example : 1 / (φ + 1) < (2 : ℝ) / 5 ∧ (2 : ℝ) / 5 < 1 / φ :=
  golden_bounds_of_max_remoteness_N_symm 3 2 5 (by decide) (by decide) (by decide)
    remoteness_two_five

-- Near the upper endpoint: all three moves from (3,5) to the root are forced.
example : 1 / (φ + 1) < (3 : ℝ) / 5 ∧ (3 : ℝ) / 5 < 1 / φ :=
  golden_bounds_of_max_remoteness_N_symm 3 3 5 (by decide) (by decide) (by decide)
    remoteness_three_five

-- Above the upper endpoint, (2,3) is still maximal in row two, but is a P-position.
example : (2, 3) ∈ calkinWilfRow 2 ∧ smithRemoteness euclidGame (2, 3) = 2 ∧
    euclidPPosition 2 3 = true ∧ 1 / φ < (2 : ℝ) / 3 := by
  refine ⟨by decide, remoteness_two_three, by decide, (div_lt_div_iff₀ Real.goldenRatio_pos
    (by norm_num)).2 ?_⟩
  have h : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [Real.goldenRatio]
  linarith

-- Below the lower endpoint, (1,3) is an N-position, but a move directly to the
-- root makes its remoteness one rather than its row index two.
example : (1, 3) ∈ calkinWilfRow 2 ∧ euclidPPosition 1 3 = false ∧
    smithRemoteness euclidGame (1, 3) = 1 ∧ (1 : ℝ) / 3 < 1 / (φ + 1) := by
  refine ⟨by decide, by decide, ?_, (div_lt_div_iff₀ (by norm_num)
    (add_pos Real.goldenRatio_pos (by norm_num))).2 ?_⟩
  · let q : euclidGame.Pos := (1, 1)
    let r : euclidGame.Pos := (1, 2)
    have hm : euclidGame.moves (1, 3) = {q, r} := by decide +revert
    have hq : smithRemoteness euclidGame q = 0 := remoteness_root
    have hr : smithRemoteness euclidGame r = 1 := remoteness_one_two
    refine (smithRemoteness_eq euclidGame (1, 3)).trans ?_
    rw [hm, Finset.image_insert, Finset.image_singleton, hq, hr]
    decide
  · linarith [Real.goldenRatio_lt_two]

end MetaMathlibExt
