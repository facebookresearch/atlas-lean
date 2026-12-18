/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EntireDerivativesVanishingOnSets

/-!
# Derivatives vanishing on the natural-number singletons

The theorem gives one non-polynomial entire function for the whole sequence of singletons.
-/

open MathlibExt.Analysis.EntireDerivativesVanishingOnSetsErdosProblem229Wanted

example : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) ∧
    ∀ n : ℕ, ∃ k : ℕ, iteratedDeriv k f (n : ℂ) = 0 := by
  have isolated (a : ℂ) : derivedSet ({a} : Set ℂ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxa : x = a := (isClosed_iff_derivedSet_subset _).mp isClosed_singleton hx
    subst x
    rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hx
    simp at hx
  obtain ⟨f, hf, hnp, h⟩ := entireDerivativesVanishOnDiscreteSets_holds
    (fun n => {(n : ℂ)}) (fun n => isolated (n : ℂ))
  refine ⟨f, hf, hnp, fun n => ?_⟩
  obtain ⟨k, hk⟩ := h n
  exact ⟨k, hk _ (Set.mem_singleton _)⟩
