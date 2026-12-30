/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.PendantUnfolding

open DAGUnfolding

-- Swapping siblings preserves the unordered rooted labelled tree, but deleting one of two
-- identical branches does not. These are raw input trees, not canonical constructor calls.
example (l : ℕ) (s t : Shape ℕ) : (Shape.node l [s, t]).Isomorphic (.node l [t, s]) := by
  apply (Shape.isomorphic_iff_normalize_eq ..).2
  apply ((Shape.rawTrees ℕ).unfold_eq_iff ..).2
  refine ⟨rfl, congrArg (Multiset.map _) ?_⟩
  exact Quotient.sound (List.Perm.swap ..)

example (l : ℕ) (s : Shape ℕ) : ¬(Shape.node l [s, s]).Isomorphic (.node l [s]) := by
  intro h
  have he := ((Shape.rawTrees ℕ).unfold_eq_iff ..).1 ((Shape.isomorphic_iff_normalize_eq ..).1 h)
  have hc := congrArg Multiset.card he.2
  simp only [Multiset.card_map] at hc
  exact (by decide : (2 : ℕ) ≠ 1) hc
