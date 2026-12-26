/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.HigmanClosure

open Language

-- For a source consisting of one word, the theorem gives precisely the language of its sublists.
-- In particular an arbitrarily long internal gap can be skipped, unlike substring closure.
example {α : Type*} [Finite α] (a b : α) (gap : List α) :
    IsRegular {w | List.Sublist w (a :: (gap ++ [b]))} ∧
      List.Sublist [a, b] (a :: (gap ++ [b])) := by
  refine ⟨?_, (List.sublist_append_right gap [b]).cons_cons a⟩
  have h : ({u | ∃ v ∈ ({a :: (gap ++ [b])} : Language α), u.Sublist v} : Language α) =
      {u | u.Sublist (a :: (gap ++ [b]))} := by
    ext u
    change (∃ v, v ∈ ({a :: (gap ++ [b])} : Set (List α)) ∧ u.Sublist v) ↔ _
    simp
  rw [← h]
  exact isRegular_subsequences _

-- Empty language on an empty alphabet: forbidding the empty word is necessary.
example (B : Finset (List Empty)) (h : ∀ u, (∃ v ∈ (0 : Language Empty), List.Sublist u v) ↔
    ∀ b ∈ B, ¬ List.Sublist b u) : [] ∈ B := by
  by_contra hn
  have := (h []).2 fun b hb hsub ↦ hn ((List.sublist_nil.mp hsub) ▸ hb)
  simp at this

-- A length language chosen by an arbitrary set of naturals needs no membership decision.
-- If the lengths are unbounded its deletion closure contains every binary word.
example (S : Set ℕ) (hS : ∀ n, ∃ k ∈ S, n ≤ k) (u : List Bool) :
    ∃ v : List Bool, v.length ∈ S ∧ List.Sublist u v := by
  obtain ⟨k, hk, hu⟩ := hS u.length
  refine ⟨u ++ List.replicate (k - u.length) false, ?_, List.sublist_append_left _ _⟩
  simpa only [List.length_append, List.length_replicate, Nat.add_sub_of_le hu] using hk
