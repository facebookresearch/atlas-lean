/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import Mathlib.Order.Filter.Extr

/-! # Splits of a sample of phylogenetic trees -/

@[expose] public section

namespace WantedExt.Biology.SplitSumWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- Splits with positive length in at least one observation, using the stored side excluding
leaf `0`. Sample indices preserve repeated observations. -/
noncomputable def sampleSplits {n r : ℕ} (sample : Fin r → TreeSpace n) :
    Finset (Finset (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter (fun s => ∃ i, 0 < (sample i).1 s)

end WantedExt.Biology.SplitSumWanted
