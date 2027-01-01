/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

-- Without the disjointness clause, three five-sets on six points could already qualify.
example (G : Finset (Finset (Fin 6))) (hu : SetFamily.IsUniform G 5) :
    ¬ ContainsGeneralizedTriangle 5 G := by
  rintro ⟨A, _, B, _, C, hc, ht, _, hd⟩
  have h := Finset.card_le_univ (C ∪ (A ∩ B))
  rw [Finset.card_union_of_disjoint hd, hu _ hc, Fintype.card_fin] at h
  omega

-- The identity coloring recovers the design, including all 66 blocks.
example {D : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D) :
    (blowUp D 5 id).card = 66 := by
  rw [FiveTriangle.blow_id hd.1, FiveTriangle.card_design hd]

example : ∃ D, IsSteinerSystem 4 5 11 D ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, generalizedTriangleTuranNumber 5 n = maxBlowUpSize D 5 n :=
  generalizedTriangleFiveTuranNumber_holds

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
