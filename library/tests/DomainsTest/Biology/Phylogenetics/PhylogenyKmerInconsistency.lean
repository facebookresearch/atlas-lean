/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PhylogenyKmerInconsistency

/-!
# Tests for whole-sequence word counts
-/

namespace DomainsTest.Biology.Phylogenetics.PhylogenyKmerInconsistency

open WantedExt.Biology.PhylogenyKmerInconsistencyWanted
open Cslib.Bioinformatics.Phylogenetics MeasureTheory

-- The same three-leaf pair has different site likelihoods and a strict bound on both
-- limiting distances. Empty words also give a strict error bound on an empty alignment.
example : ∃ T U : BranchLengthTree (Fin 3),
    (∃ c, T.columnLik cfnRate (fun _ => 1 / 2) c ≠ U.columnLik cfnRate (fun _ => 1 / 2) c) ∧
    max (Filter.limsup (fun m => tvDist (countLaw T 0 m) (countLaw U 0 m) / 2) Filter.atTop)
      (Filter.limsup (fun m => tvDist (countLaw T 3 m) (countLaw U 3 m) / 2) Filter.atTop) < 1 ∧
    ∀ e : (Fin 3 → (Fin 0 → Fin 2) → ℕ) → PMF (Finset (Finset (Fin 3))),
      successProbability T 0 0 e < 1 ∨ successProbability U 0 0 e < 1 := by
  obtain ⟨T, U, _, _, _, _, _, h, laws⟩ := statisticalInconsistency 3 (by decide)
  refine ⟨T, U, h, max_lt (laws 0).2.1 (laws 3).2.1, fun e => ?_⟩
  obtain ⟨ε, hε, bound⟩ := (laws 0).2.2
  exact min_lt_iff.mp ((bound 0 le_rfl e).trans_lt (sub_lt_self 1 hε))

-- Test normalization below the word length and estimation with overlapping pairs.
example : ∃ T U : BranchLengthTree (Fin 4), rootedClades T ≠ rootedClades U ∧
    IsProbabilityMeasure (countLaw T 0 5) ∧ IsProbabilityMeasure (countLaw U 2 1) ∧
    ∀ e : (Fin 4 → (Fin 2 → Fin 2) → ℕ) → PMF (Finset (Finset (Fin 4))),
      successProbability T 2 5 e < 1 ∨ successProbability U 2 5 e < 1 := by
  obtain ⟨T, U, _, _, _, _, h, _, laws⟩ := statisticalInconsistency 4 (by decide)
  refine ⟨T, U, h, ((laws 0).1 5).1, ((laws 2).1 1).2, fun e => ?_⟩
  obtain ⟨ε, hε, bound⟩ := (laws 2).2.2
  exact min_lt_iff.mp ((bound 5 (by decide) e).trans_lt (sub_lt_self 1 hε))

end DomainsTest.Biology.Phylogenetics.PhylogenyKmerInconsistency
