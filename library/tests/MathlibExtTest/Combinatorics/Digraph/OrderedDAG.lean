/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.OrderedDAG
import Mathlib.Data.Fintype.Fin

/-! # Tests for separators and greedy deletion in ordered DAGs -/

namespace MathlibExtTest.Combinatorics.Digraph.OrderedDAG

open Finset

/-- The vertex `0` is the only child of both `1` and `2`. -/
def vee : _root_.OrderedDAG 3 where
  children t := if t = 0 then ∅ else {0}
  children_lt := by decide

-- In the vee, `0` has two parents, so the excess of parents over one is one.
example : vee.parentCount univ 0 = 2 ∧ vee.parentExcess univ = 1 ∧ vee.shared univ = {0} := by
  decide

-- The vee is closed under children.
example : vee.DownClosed univ := by
  unfold _root_.OrderedDAG.DownClosed
  decide

-- The excess plus the one non-root counts the two parent–child pairs of the vee.
example : vee.parentExcess univ + (vee.nonRoots univ).card = 2 := by
  decide

-- Any deletion set allowed by the bound of `exists_deletion` in the vee is empty.
example (H : Finset (Fin 3))
    (h : 2 * H.card + (vee.shared (univ \ H)).card ≤ vee.parentExcess univ) : H = ∅ := by
  have : vee.parentExcess univ = 1 := by decide
  rw [← card_eq_zero]
  omega

-- The digraph of the vee has no loop.
example : ¬ vee.toDigraph.Adj 0 0 :=
  vee.isAcyclic_toDigraph.irrefl 0

-- With `B = 2`, no vertex left by the separator keeps a child among the vertices left.
example {q : ℕ} (F : _root_.OrderedDAG q) {X : Finset (Fin q)}
    (hX : ∀ s ∈ X, F.parentCount X s ≤ 1) :
    ∃ J ⊆ X, 2 * J.card ≤ X.card ∧ ∀ t ∈ X \ J, ∀ c ∈ F.children t, c ∉ X \ J := by
  obtain ⟨J, hJX, hcard, hJ⟩ := F.exists_separator hX 2
  refine ⟨J, hJX, hcard, fun t ht c hc hcX => ?_⟩
  have hsub : ({t, c} : Finset (Fin q)) ⊆ F.descIn (X \ J) t := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact F.self_mem_descIn ht
    · rw [mem_singleton.mp hx]
      exact F.mem_descIn.mpr ⟨ht, Or.inr ⟨c, hc, F.self_mem_descIn hcX⟩⟩
  have hne : t ≠ c := (ne_of_lt (F.children_lt t c hc)).symm
  have h1 := card_le_card hsub
  rw [card_pair hne] at h1
  have h2 := hJ t ht
  omega

-- With `B = 1`, a set `J` with the separator's property is all of `X`.
example {q : ℕ} (F : _root_.OrderedDAG q) {X J : Finset (Fin q)} (hJX : J ⊆ X)
    (hJ : ∀ t ∈ X \ J, (F.descIn (X \ J) t).card < 1) : J = X := by
  refine Subset.antisymm hJX fun t ht => ?_
  by_contra htJ
  have h1 := hJ t (mem_sdiff.mpr ⟨ht, htJ⟩)
  have h2 := card_pos.mpr ⟨t, F.self_mem_descIn (mem_sdiff.mpr ⟨ht, htJ⟩)⟩
  omega

end MathlibExtTest.Combinatorics.Digraph.OrderedDAG
