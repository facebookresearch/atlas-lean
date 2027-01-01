/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph

/-!
# Counting cables by cell
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (m k : ℕ) (b : List Bool) :
    Fintype.card (Line m k b) =
      ∑ u, Fintype.card (Token (flags (m := m) (k := k) b u)) := by
  simpa using sum_lines (fun _ : Line m k b => (1 : ℕ))

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

example (b : List Bool) (u : Positions.Box 2 2) (p : Positions.Place) :
    (mark (u, p)).pose.addr.2 ≥ 0 := by
  have h : mark (u, p) ∈ city 2 2 b := by
    rw [city_count, Multiset.mem_add, Multiset.mem_sum]
    exact Or.inl ⟨(u, p), Finset.mem_univ _, Multiset.mem_singleton.mpr rfl⟩
  exact (city_district h).2.2.1
