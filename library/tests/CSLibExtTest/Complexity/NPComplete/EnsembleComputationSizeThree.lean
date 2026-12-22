/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationSizeThree

/-! # ENSEMBLE COMPUTATION with sets of size at most 3 belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.EnsembleComputationSizeThree

-- The theorem, in the form stated for the problem.
example : ensembleComputationSizeThreeDec ∈ Cslib.Complexity.NP :=
  ensembleComputationSizeThree_mem_NP

-- Unfolded: a polynomial bound on certificates and a polynomial-time verifier.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ x, ensembleComputationSizeThreeDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  ensembleComputationSizeThree_mem_NP

#print axioms ensembleComputationSizeThree_mem_NP

end
