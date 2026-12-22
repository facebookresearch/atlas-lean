/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ErdosProblem1036

open Filter MathlibExt.GraphTheory.ErdosProblem1036Wanted

-- Unfold both statements, in particular the quantifier order and the real exponent.
example (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) ≤ c * Real.log n → (G.indepNum : ℝ) ≤ c * Real.log n →
      ∃ S : Set (Set (Fin n)), (S.Pairwise fun s t => IsEmpty (G.induce s ≃g G.induce t)) ∧
        Real.exp (n * Real.log n ^ (-(C * Real.log (Real.log n)))) ≤ (S.ncard : ℝ) :=
  alonHajnal_holds c hc

-- The empty vertex set counts as one induced subgraph even when the ambient graph is empty.
example (G : SimpleGraph (Fin 0)) : HasManyNonIsomorphicInducedSubgraphs G 1 := by
  exact ⟨{∅}, by simp, by simp⟩

example (G : SimpleGraph (Fin 0)) : ¬ HasManyNonIsomorphicInducedSubgraphs G 2 := by
  rintro ⟨S, -, h⟩
  have hle : S.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun _ _ _ _ => Subsingleton.elim _ _)
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (h.trans (by exact_mod_cast hle))
