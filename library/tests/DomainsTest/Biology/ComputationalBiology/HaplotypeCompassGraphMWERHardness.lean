/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWERHardness

/-! # Tests for the reduction to minimum weighted edge removal -/

namespace DomainsTest.HaplotypeCompassGraphMWERHardness

open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwerDec :=
  satDec_polyManyOneRed_mwer

-- Sparse labels and a repeated endpoint. The two rows share column one.
example : convertCut (1000000, [(7, 5), (7, 999999)], 1) =
    (5, [[1, 0, 2, 2, 2], [2, 0, 2, 1, 2]], 1) := by decide

-- A threshold larger than the edge count must not become a zero-budget yes-instance.
example : mwerDec (bitEncode (convertCut (2, [(0, 1)], 2))) = false := by
  rw [show convertCut (2, [(0, 1)], 2) = (1, [[]], 0) by decide]
  simp [mwerDec, MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed]

example : mwerDec (bitEncode (convertCut (targetInstance 1 []))) = true := by
  rw [← col_correct _ _ (by decide) (by simp), col3Dec_encodeE_eq_true]
  exact ⟨by simp, ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h =>
    absurd (Subsingleton.elim u v) h.ne⟩⟩

-- The four-clique is the output of the first reduction on malformed SAT inputs.
example : mwerDec (bitEncode (convertCut (targetInstance 4
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]))) = false := by
  rw [← col_correct _ _ (by decide) (by decide)]
  exact col3Dec_noCol

end DomainsTest.HaplotypeCompassGraphMWERHardness
