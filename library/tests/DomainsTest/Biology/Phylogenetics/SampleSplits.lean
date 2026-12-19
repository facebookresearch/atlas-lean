/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SampleSplits

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.SplitSumWanted

-- An empty sample has no sample splits.
example (n : ℕ) (sample : Fin 0 → TreeSpace n) : sampleSplits sample = ∅ := by
  simp [sampleSplits]
