/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DynamicOptimality

/-! # Regression checks for dynamic optimality -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private def singleton : Tree 1 where
  tree := fromList [0]
  positive := by decide
  ordered := ordered_fromList
  full key := mem_fromList.mpr (by simp [Fin.eq_zero key])

private theorem one_key_root (start : Tree 1) :
    ∃ left right, start.tree = .node 0 left right := by
  cases hroot : start.tree with
  | nil => exact (mem_nil.mp (hroot ▸ start.full 0)).elim
  | node key left right =>
    exact ⟨left, right, congrArg (fun k => BinaryTree.node k left right) (Fin.eq_zero key)⟩

-- The requests hit the root for free, then each pays the one-unit access charge.
example : Serves singleton [0, 0] [[], []] singleton 2 := by
  obtain ⟨_, _, hroot⟩ := one_key_root singleton
  exact serves_replicate_nil_of_root (m := 2) hroot

private theorem one_key_offline_minimum_iff (start : Tree 1) (m cost : ℕ) :
    IsOfflineMinimum start (List.replicate m 0) cost ↔ cost = m := by
  obtain ⟨_, _, hroot⟩ := one_key_root start
  exact isOfflineMinimum_replicate_iff_cost_eq hroot

-- The sole key is always at the root. No moves are needed; each request pays one unit.
private theorem one_key_best_start_cost (m : ℕ) :
    IsLeast {cost | ∃ start : Tree 1, IsOfflineMinimum start (List.replicate m 0) cost} m :=
  ⟨⟨singleton, (one_key_offline_minimum_iff singleton m m).2 rfl⟩,
    fun c ⟨other, hother⟩ => ((one_key_offline_minimum_iff other m c).1 hother).ge⟩

-- Empty, exactly at the cutoff, and longer than the cutoff, respectively.
example : IsLeast {cost | ∃ start : Tree 1, IsOfflineMinimum start [] cost} 0 :=
  one_key_best_start_cost 0

example : IsLeast {cost | ∃ start : Tree 1, IsOfflineMinimum start [0] cost} 1 :=
  one_key_best_start_cost 1

example : IsLeast {cost | ∃ start : Tree 1, IsOfflineMinimum start [0, 0] cost} 2 :=
  one_key_best_start_cost 2

-- The same factor works at both sizes and, at size two, the comparator can start elsewhere.
example {A : ∀ n, (start : Tree n) → Strategy start} (hA : IsDynamicallyOptimal A) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {start finish : Tree 1} {cost}, Serves start [0] ((A 1 start).plan [0]) finish cost →
        (cost : ℝ) ≤ c * 1) ∧
      (∀ {start other finish : Tree 2} {left right : BinaryTree (Fin 2)} {cost},
        other.tree = .node 1 left right →
        Serves start [1, 1] ((A 2 start).plan [1, 1]) finish cost → (cost : ℝ) ≤ c * 2) := by
  obtain ⟨c, hc, hbound⟩ := isDynamicallyOptimal_iff_forall_offlineMinimum.mp hA
  refine ⟨c, hc, ?_, ?_⟩
  · intro start finish cost hrun
    have hopt : IsOfflineMinimum singleton [0] 1 :=
      (one_key_offline_minimum_iff singleton 1 1).2 rfl
    simpa only [Nat.cast_one] using hbound start [0] (by decide) hrun hopt
  · intro start other finish left right cost hroot hrun
    have hopt : IsOfflineMinimum other [1, 1] 2 :=
      (isOfflineMinimum_replicate_iff_cost_eq (m := 2) hroot).2 rfl
    exact hbound start [1, 1] (by decide) hrun hopt

-- No comparison is required for inputs below the cutoff, including the empty list.
example {A : ∀ n, (start : Tree n) → Strategy start}
    (h : ∀ {n} (start other : Tree n) (requests : List (Fin n)) {finish cost opt},
      Serves start requests ((A n start).plan requests) finish cost →
      IsOfflineMinimum other requests opt → requests.length < n ∨ (cost : ℝ) ≤ (opt : ℝ)) :
    IsDynamicallyOptimal A := by
  refine isDynamicallyOptimal_iff_forall_offlineMinimum.mpr ⟨1, zero_lt_one, ?_⟩
  intro n start requests hlen finish cost hrun other opt hopt
  rcases h start other requests hrun hopt with hshort | hle
  · exact (not_lt_of_ge hlen hshort).elim
  · simpa only [one_mul] using hle

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
