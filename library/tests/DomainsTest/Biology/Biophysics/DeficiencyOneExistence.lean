/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.DeficiencyOneExistence

/-!
# The deficiency-one theorem with no reactions

The family of linkage classes may be empty. The existence proof needs a complex only
within a given class, never a global choice of one complex.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

example {S : Type*} [Fintype S] (N : ReactionNetwork S Empty) (k : Empty → ℝ)
    {x₀ : S → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    ∃! x : S → ℝ, (∀ i, 0 < x i) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  have : IsEmpty N.linkageGraph.ConnectedComponent := by
    constructor
    intro θ
    obtain ⟨c, -⟩ := θ.nonempty_supp
    exact (show c.1 ∈ (∅ : Set (S → ℕ)) by rw [← complexes_eq_empty (N := N)]; exact c.2).elim
  let : Fintype N.linkageGraph.ConnectedComponent := Fintype.ofFinite _
  exact existsUnique_pos_steadyState_of_isWeaklyReversible N (fun θ => isEmptyElim θ)
    (fun θ => isEmptyElim θ) (by simp [deficiency_of_isEmpty]) isWeaklyReversible_of_isEmpty
    (fun r => isEmptyElim r) hx₀

#print axioms existsUnique_pos_steadyState_of_isWeaklyReversible
