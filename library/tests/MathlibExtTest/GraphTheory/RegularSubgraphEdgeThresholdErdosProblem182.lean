/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182

/-! # Tests for regular subgraphs of graphs with `n^{1 + ε}` edges -/

namespace MathlibExtTest.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182

open MathlibExt.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182Wanted

-- For every fixed `k ≥ 3`, all large graphs with at least `n² / 100` edges have a `k`-regular
-- subgraph.
example (k : ℕ) (hk : 3 ≤ k) : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ 2 / 100 ≤ G.edgeSet.ncard → HasRegularSubgraph G k := by
  filter_upwards [regularSubgraphThresholdAlmostLinear_holds k hk (1 / 2) one_half_pos,
    Filter.eventually_ge_atTop (100 ^ 2)] with n hn h100 G hG
  refine hn G (le_trans ?_ hG)
  have hsqrt : (100 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast h100)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by norm_num : 0 < 100 ^ 2).trans_le h100
  rw [Real.rpow_add hn0, Real.rpow_one, ← Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num)]
  nlinarith [Real.mul_self_sqrt hn0.le]

-- The complete graph on four vertices is `3`-regular.
example : HasRegularSubgraph (⊤ : SimpleGraph (Fin 4)) 3 := by
  refine ⟨⊤, ⟨0, trivial⟩, fun v _ => ?_⟩
  have : (⊤ : (⊤ : SimpleGraph (Fin 4)).Subgraph).neighborSet v = {v}ᶜ := by
    ext w
    simp [eq_comm]
  rw [this, Set.ncard_compl]
  simp

-- A vertex of a triangle has only two neighbours.
example : ¬ HasRegularSubgraph (⊤ : SimpleGraph (Fin 3)) 3 := by
  rintro ⟨H, ⟨v, hv⟩, h⟩
  have : H.neighborSet v ⊆ {v}ᶜ := fun w hw => (H.adj_sub hw).ne'
  have := Set.ncard_le_ncard this
  rw [h v hv, Set.ncard_compl] at this
  simp at this

-- A subgraph without vertices does not count, one with a single vertex does.
example : ¬ HasRegularSubgraph (⊥ : SimpleGraph (Fin 0)) 0 := fun ⟨_, ⟨v, _⟩, _⟩ => v.elim0

example : HasRegularSubgraph (⊥ : SimpleGraph (Fin 1)) 0 :=
  ⟨⊤, ⟨0, trivial⟩, fun v _ => by simp⟩

end MathlibExtTest.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182
