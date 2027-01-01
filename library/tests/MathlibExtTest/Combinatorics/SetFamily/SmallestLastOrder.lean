/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SmallestLastOrder
import Mathlib.Data.Fin.VecNotation

/-! # Tests for smallest-last orders of set systems -/

namespace MathlibExtTest.Combinatorics.SetFamily.SmallestLastOrder

open DegeneracyOrder

/-- Two edges `{0, 1}` and `{1, 2}` on the vertices `Fin 3`. -/
def twoEdges : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]

-- Ranked by their values, the edge `{0, 1}` has its top at rank `1` and `{1, 2}` at rank `2`.
example : topCount twoEdges (fun y => (y : ℕ)) 0 = 0 := by decide +kernel

example : topCount twoEdges (fun y => (y : ℕ)) 1 = 1 := by decide +kernel

example : topCount twoEdges (fun y => (y : ℕ)) 2 = 1 := by decide +kernel

-- Ranking vertex `1` highest, both edges have their top at rank `2`.
example : topCount twoEdges ![0, 2, 1] 2 = 2 := by decide +kernel

-- A ranking need not be injective: with every vertex at rank `0`, both edges top at `0`.
example : topCount twoEdges (fun _ => 0) 0 = 2 := by decide +kernel

-- An empty edge has no top.
example (r : Fin 3 → ℕ) (v : ℕ) : topCount (fun _ : Fin 1 => (∅ : Finset (Fin 3))) r v = 0 := by
  simp [topCount]

-- The top counts add up to at most the number of edges.
example (r : Fin 3 → ℕ) : ∑ v ∈ Finset.range 3, topCount twoEdges r v ≤ 2 :=
  sum_topCount_le_card twoEdges r _

-- The two edges have total size `4`, so some ranking has at most one edge topped at each rank
-- `v ≥ 2`, since `3 * 2 > 4`.
example : ∃ e : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
    ∀ v : ℕ, 2 ≤ v → topCount twoEdges (fun y => (e y : ℕ)) v ≤ 1 := by
  obtain ⟨e, he⟩ := exists_equiv_mul_topCount_le twoEdges
  have h4 : ∑ i, (twoEdges i).card = 4 := by decide +kernel
  refine ⟨e, fun v hv => ?_⟩
  by_contra h
  have h2 : 2 ≤ topCount twoEdges (fun y => (e y : ℕ)) v := by omega
  have := (Nat.mul_le_mul_left (v + 1) h2).trans ((he v).trans h4.le)
  omega

end MathlibExtTest.Combinatorics.SetFamily.SmallestLastOrder
