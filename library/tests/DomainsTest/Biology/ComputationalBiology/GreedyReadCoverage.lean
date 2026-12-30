/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.GreedyReadCoverage

/-! # Ties, conflicts and zero gains in greedy cluster selection -/

namespace DomainsTest.Biology.ComputationalBiology.GreedyReadCoverage

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation Finset

private def pair : Instance Bool Bool Bool where
  reads := univ
  clusters := univ
  alignments r := {r}
  members v := {v}

private theorem allCovered : ∀ r ∈ pair.reads, ∃ v ∈ pair.clusters, pair.Covers v r := by
  decide

private theorem pickOne : pair.GreedyRun (pair.extensions 1 ⊤) {true} := by
  refine ⟨.tail .refl ⟨true, by decide, rfl, ?_⟩, by decide⟩
  decide

/-- Two conflicting singletons tied on gain attain the bound with equality. -/
example : pair.reads.card = (pair.conflictDegree 1 ⊤ + 1) * (pair.coveredReads {true}).card := by
  exact le_antisymm ((pair.greedyReadCoverage 1 ⊤ (by decide) allCovered).2 _ pickOne).2.1
    (by decide)

/-- The second pass can keep the selected singleton and covers exactly its read. -/
example : ∃ B, pair.GreedyRun (pair.coverOptions {true}) B ∧ pair.coveredReads B = {true} := by
  have h := ((pair.greedyReadCoverage 1 ⊤ (by decide) allCovered).2 _ pickOne).2.2
  obtain ⟨B, hB⟩ := h.1
  exact ⟨B, hB, (h.2 B hB).2.2.1.trans (by decide)⟩

/-- With no reads, the first phase must still insert a candidate. The second takes none. -/
example :
    let I := { pair with reads := ∅ }
    I.extensions 1 ⊤ ∅ = univ ∧ I.coverOptions univ ∅ = ∅ := by
  decide

end DomainsTest.Biology.ComputationalBiology.GreedyReadCoverage
