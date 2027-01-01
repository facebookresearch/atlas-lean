/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Subdivided

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- Two active paths may share an endpoint. If neither contributes an interior
-- vertex, deleting that shared endpoint repairs both conflicts.
example : ∃ s ⊆ ({0, 1, 2} : Finset ℕ),
    Avoids {1, 2} (fun _ => True) (fun _ => 0) id s ∧
    ({0, 1, 2} : Finset ℕ).card + 0 + 0 ≤ s.card + ({1, 2} : Finset ℕ).card := by
  have h : AlongPaths {1, 2} (fun _ => True) (fun _ => 0) id ({0, 1, 2} : Finset ℕ) ∅ ∅ :=
    by simp [AlongPaths]
  exact h.prune

-- Inactive conflicts leave all original choices intact.
example : ∃ l r, AlongPaths ({3} : Finset ℕ) (fun _ => False) (fun _ => 0) (fun _ => 1)
    ({0, 1} : Finset ℕ) l r ∧ l.card + r.card = 1 := by
  have h : Avoids ({3} : Finset ℕ) (fun _ => False) (fun _ => 0) (fun _ => 1)
      ({0, 1} : Finset ℕ) := by simp [Avoids]
  simpa using h.extend

-- A single port in the original book extends in either order.
example (odd : Bool) : ∃ t, Book.Expanded odd (fun _ => True) t ∧
    t.card = 80 ∧ ∀ x < 311, x ∈ t ↔ x ∈ ({18} : Finset ℕ) := by
  have h : Book.Original (fun _ => True) {18} := by
    refine ⟨by simp, fun e he _ hx hy => ?_⟩
    have hlt := (Book.bounds he).1
    simp only [Finset.mem_singleton] at hx hy
    omega
  simpa using h.extend odd
