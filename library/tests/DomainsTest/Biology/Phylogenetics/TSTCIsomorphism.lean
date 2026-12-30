/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TSTCIsomorphism

namespace Phylogenetics.TSTC

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation (arcDigraph)

private def leaf (k : ℕ) : Code := ([k], [])

-- A single labelled vertex is allowed even when not all labels occur.
private theorem valid_leaf {k : ℕ} (hk : k ≠ 0) (h : k ≤ 3) : Valid 3 (leaf k) := by
  simp only [Valid, leaf, List.length_singleton]
  refine ⟨?_, ?_, ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ⟨fun _ => 0, ?_⟩⟩
  · exact ⟨by simp, by simp⟩
  · intro v hv
    cases hv <;> simp_all [arcDigraph]
  · intro v
    rw [show v = 0 by omega]
  · intro v
    have hv : v = 0 := by omega
    subst v
    refine ⟨h, iff_of_true hk ?_⟩
    let : DecidableRel (arcDigraph 1 []).Adj := fun _ _ => isFalse (by simp [arcDigraph])
    exact Digraph.mem_leaves.mpr (by simp [arcDigraph])
  · intro u _ v _ _
    omega
  · simp [arcDigraph, ExistsUnique]
  · simp [arcDigraph, Digraph.parentsOf, Finset.card_empty]
  · simp [arcDigraph]

example : isomorphismDec 3 (bitEncode (leaf 1, leaf 1)) = true := by
  have hiso : Isomorphic (leaf 1) (leaf 1) := ⟨RelIso.refl _, fun _ => rfl⟩
  simp [isomorphismDec, valid_leaf (k := 1) (by decide) (by decide), hiso]

-- The underlying DAGs are identical but their labels differ.
example : isomorphismDec 3 (bitEncode (leaf 1, leaf 2)) = false := by
  have h : ¬ Isomorphic (leaf 1) (leaf 2) := by
    simp only [Isomorphic, leaf, List.length_singleton]
    rintro ⟨e, he⟩
    have h₂ : ∀ v : Fin 1, [2].get v = (2 : ℕ) := by decide
    have : (1 : ℕ) = 2 := (he 0).trans (h₂ (e 0))
    contradiction
  simp [isomorphismDec, h]

-- A fork cannot carry the same label at both leaves.
example : ¬ Valid 3 ([0, 1, 1], [(0, 1), (0, 2)]) := by
  rintro ⟨_, _, _, _, hinj, _⟩
  have h : (1 : Fin 3) = 2 := hinj (x₁ := 1) (x₂ := 2) (by decide) (by decide) rfl
  exact absurd h (by decide)

-- Vertex 2 is hybrid with parents 0 and 1, but the arc 0 → 1 forces their times apart.
example : ¬ Valid 3 ([0, 0, 0, 1, 2], [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]) := by
  rintro ⟨_, _, _, _, _, _, _, τ, hτ⟩
  have h01 : τ 0 < τ 1 := hτ 0 1 (by simp [arcDigraph])
  have h02 : τ 0 = τ 2 := hτ 0 2 (by simp [arcDigraph])
  have h12 : τ 1 = τ 2 := hτ 1 2 (by simp [arcDigraph])
  exact h01.ne (h02.trans h12.symm)

example : isomorphismDec 3 [true] = false := by rfl

end Phylogenetics.TSTC
