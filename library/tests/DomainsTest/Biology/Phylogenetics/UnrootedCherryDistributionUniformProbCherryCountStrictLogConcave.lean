/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedCherryDistributionUniformProbCherryCountStrictLogConcave

/-! # Tests for strict log-concavity of the PDA cherry law -/

namespace DomainsTest.Biology.Phylogenetics

open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

-- The lower endpoint, with the next count still in the support.
example : uniformProb 8 (· = 1) * uniformProb 8 (· = 3) < uniformProb 8 (· = 2) ^ 2 := by
  exact uniformProb_cherryCount_strictLogConcave 8 2 (by decide) (by decide) (by decide)

-- An interior count, with both adjacent counts in the support.
example : uniformProb 8 (· = 2) * uniformProb 8 (· = 4) < uniformProb 8 (· = 3) ^ 2 := by
  exact uniformProb_cherryCount_strictLogConcave 8 3 (by decide) (by decide) (by decide)

-- The upper endpoint, with the preceding count still in the support.
example : uniformProb 8 (· = 3) * uniformProb 8 (· = 5) < uniformProb 8 (· = 4) ^ 2 := by
  exact uniformProb_cherryCount_strictLogConcave 8 4 (by decide) (by decide) (by decide)

end DomainsTest.Biology.Phylogenetics
