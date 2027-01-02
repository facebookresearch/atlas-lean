/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.KingmanSiteFrequencyCount

/-!
# Tests for site-frequency counts from branch mutations
-/

open Finset MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped NNReal

/-- With three leaves, merge lineages `0` and `1` at both coalescence events. -/
private def history : RankedHistory 3 := fun j =>
  ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, Finset.card_pair (by simp [Fin.ext_iff])⟩

/-- Only the merged lineage in epoch `2` subtends two leaves. All four other segments are
singletons; the two class sums use the same vector of distinct within-epoch counts. -/
example :
    let M (b : KingmanBranch 3) := (b.1 : ℕ) + (b.2 : ℕ)
    (kingmanSiteFrequencyCount history (fun _ => 1) 1 ⟨1, by decide⟩).val M = 15 ∧
      (kingmanSiteFrequencyCount history (fun _ => 1) 1 ⟨2, by decide⟩).val M = 2 := by
  decide +kernel
