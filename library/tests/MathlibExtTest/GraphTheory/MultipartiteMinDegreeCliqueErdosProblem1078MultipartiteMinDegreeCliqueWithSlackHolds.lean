/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078MultipartiteMinDegreeCliqueWithSlackHolds
import Mathlib.Basic.Real.Basic
import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078

/-!
# Tests for multipartite clique bounds with positive slack

The theorem yields cliques in graphs on two and three parts, each of size four, where edges
join vertices with different first and second coordinates. These graphs have missing
cross-part edges and minimum degrees three and six, respectively.

Sources:
- T. F. Bloom, Erdős Problems, Problem #1078, https://www.erdosproblems.com/1078.
- P. E. Haxell and T. Szabó, Odd independent transversals are odd,
  Combin. Probab. Comput. 15 (2006).
-/

namespace MathlibExtTest.GraphTheory
namespace MultipartiteMinDegreeCliqueErdosProblem1078MultipartiteMinDegreeCliqueWithSlackHolds

open Finset SimpleGraph
open MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted

private def grid (r n : ℕ) : SimpleGraph (Fin r × Fin n) :=
  (⊤ : SimpleGraph (Fin r)).comap Prod.fst ⊓ (⊤ : SimpleGraph (Fin n)).comap Prod.snd

private theorem grid_degree (r n : ℕ) (v : Fin r × Fin n) :
    ((grid r n).neighborSet v).ncard = (r - 1) * (n - 1) := by
  classical
  rw [← (grid r n).coe_neighborFinset, Set.ncard_coe_finset]
  have he : (grid r n).neighborFinset v =
      (univ.erase v.1) ×ˢ (univ.erase v.2) := by
    ext w
    rw [(grid r n).mem_neighborFinset]
    simp only [grid, inf_adj, comap_adj, top_adj,
      mem_product, mem_erase, mem_univ, and_true]
    exact and_congr ne_comm ne_comm
  rw [he, card_product, card_erase_of_mem (mem_univ v.1),
    card_erase_of_mem (mem_univ v.2)]
  simp

example : ¬ (grid 2 4).CliqueFree 2 := by
  obtain ⟨ε, hε, _, hclique⟩ := multipartiteMinDegreeCliqueWithSlack_holds
  apply hclique 2 4 (by decide) (by decide) (grid 2 4)
  · intro x y h
    exact h.1
  · intro v
    rw [grid_degree]
    have he := hε 2
    norm_num
    linarith

example : ¬ (grid 3 4).CliqueFree 3 := by
  obtain ⟨ε, hε, _, hclique⟩ := multipartiteMinDegreeCliqueWithSlack_holds
  apply hclique 3 4 (by decide) (by decide) (grid 3 4)
  · intro x y h
    exact h.1
  · intro v
    rw [grid_degree]
    have he := hε 3
    norm_num
    linarith

end MultipartiteMinDegreeCliqueErdosProblem1078MultipartiteMinDegreeCliqueWithSlackHolds
end MathlibExtTest.GraphTheory
