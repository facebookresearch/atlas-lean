/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79

/-! # Tests for minimal non-Ramsey-size-linear graphs -/

namespace MathlibExtTest.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79

open SimpleGraph MathlibExt.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79Wanted

open Classical in
-- The minimal graphs have infinitely many orders.
example : {n : ℕ | ∃ G : SimpleGraph (Fin n), ¬ G.IsRamseySizeLinear ∧
    ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.IsRamseySizeLinear}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N =>
    let ⟨n, hn, h⟩ := infinitelyManyMinimalNonRamseySizeLinear_holds (N + 1)
    ⟨n, h, hn⟩

open Classical in
-- A proper subgraph may keep every vertex: deleting an edge of a minimal graph makes it linear.
example : ∃ n ≥ 100, ∃ G : SimpleGraph (Fin n), ¬ G.IsRamseySizeLinear ∧
    ∀ e ∈ G.edgeSet, ((⊤ : G.Subgraph).deleteEdges {e}).coe.IsRamseySizeLinear := by
  obtain ⟨n, hn, G, hG, h⟩ := infinitelyManyMinimalNonRamseySizeLinear_holds 100
  refine ⟨n, hn, G, hG, fun e he => h _ fun htop => ?_⟩
  induction e with | h v w
  have hvw : ((⊤ : G.Subgraph).deleteEdges {s(v, w)}).Adj v w := by rwa [htop]
  exact hvw.2 rfl

-- The graph with no vertices is Ramsey size linear, so it is never a witness.
example (G : SimpleGraph (Fin 0)) : G.IsRamseySizeLinear :=
  ⟨1, one_pos, fun _ H _ _ => by
    have h : graphPairRamsey G H = 0 := Nat.sInf_eq_zero.2 (.inl fun _ => .inl .of_isEmpty)
    simp [h]⟩

end MathlibExtTest.GraphTheory.MinimalNonRamseySizeLinearErdosProblem79
