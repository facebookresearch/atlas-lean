/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.TreewidthWellQuasiOrder

namespace MathlibExtTest.Combinatorics.Graph.TreewidthWellQuasiOrder

open MetaMathlibExt SimpleGraph

-- Every infinite sequence of finite trees has a tree that is a minor of a later one.
example (T : ℕ → FinGraph.{0}) (hT : ∀ n, (T n).G.IsTree) : ∃ i j, i < j ∧ IsMinor (T i) (T j) :=
  exists_isMinor_of_hasTreewidthAtMost 1 T fun n ↦
    have := (T n).fin
    (hT n).hasTreewidthAtMost_one

-- Finite graphs of tree-width at most `k` of which none is a minor of another are finite in number.
example {k : ℕ} {S : Set FinGraph.{0}} (hS : ∀ G ∈ S, G.G.HasTreewidthAtMost k)
    (h : IsAntichain IsMinor S) : S.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding S hinf
  obtain ⟨i, j, hij, hm⟩ :=
    exists_isMinor_of_hasTreewidthAtMost k (fun n ↦ (f n).1) fun n ↦ hS _ (f n).2
  exact h (f i).2 (f j).2 (fun e ↦ hij.ne (f.injective (Subtype.ext e))) hm

end MathlibExtTest.Combinatorics.Graph.TreewidthWellQuasiOrder
