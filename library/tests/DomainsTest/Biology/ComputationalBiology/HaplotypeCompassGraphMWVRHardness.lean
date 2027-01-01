/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWVRHardness

/-! # Tests for the odd cycle transversal reduction -/

open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwvrDec :=
  satDec_polyManyOneRed_mwvr

-- The shared endpoint uses one column. Isolated labels need no columns.
example : convertGraph (1000000, [(7, 5), (7, 999999)], 1) =
    ((3, [[0, 1, 2], [0, 2, 1]], 1), [1, 1, 1]) := by decide

example : convertGraph (1000000, [], 0) = ((0, [], 0), []) := by decide

-- A reversed duplicate must not turn into a valid repeated row.
example : mwvrDec (bitEncode (convertGraph (2, [(0, 1), (1, 0)], 0))) = false := by
  rw [show convertGraph (2, [(0, 1), (1, 0)], 0) = bad by decide]
  exact bad_rejected
