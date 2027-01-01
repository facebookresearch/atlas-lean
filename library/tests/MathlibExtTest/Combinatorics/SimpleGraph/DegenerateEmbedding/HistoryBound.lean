/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.HistoryBound
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset
open scoped BigOperators

/- Two marked parents may be assigned in either order, according to a previous draw. -/
private def parents (v : Fin 4) : Finset (Fin 4) :=
  if v = 3 then {1, 2} else ∅

private def pools (_ : Fin 4) : Finset Bool := univ

private lemma both_orders :
    Blocked pools parents (fun _ => 1) (fun _ _ => 1) univ (fun _ => false) := by
  apply Blocked.step (j := 0) (C := univ) (by decide) (by decide) (by decide)
    univ_nonempty (by simp [pools])
  intro x _
  cases x
  · apply Blocked.step (j := 1) (C := univ) (by decide) (by decide) (by decide)
      univ_nonempty (by simp [pools])
    intro y _
    apply Blocked.step (j := 2) (C := univ) (by decide) (by decide) (by decide)
      univ_nonempty (by simp [pools])
    intro z _
    exact Blocked.stop (S := {3}) (by decide) (by decide) (by simp)
  · apply Blocked.step (j := 2) (C := univ) (by decide) (by decide) (by decide)
      univ_nonempty (by simp [pools])
    intro y _
    apply Blocked.step (j := 1) (C := univ) (by decide) (by decide) (by decide)
      univ_nonempty (by simp [pools])
    intro z _
    exact Blocked.stop (S := {3}) (by decide) (by decide) (by simp)

example : 1 ≤ ∑ v, weights parents (fun _ => 1) 4 (Fintype.card (Fin 4)) v *
    (𝔼 _u ∈ Fintype.piFinset pools, (4 : ℝ) ^ (2 ^ (parents v).card - 1) *
      (1 : ℝ) ^ (2 ^ (parents v).card)) :=
  both_orders.one_le (fun _ => univ_nonempty) (fun _ => zero_le_one) (by norm_num)
    (fun _ _ => zero_le_one) (fun _ _ _ _ => rfl)
