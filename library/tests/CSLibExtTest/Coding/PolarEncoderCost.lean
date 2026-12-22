/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.PolarEncoderCost

/-! # Tests for the counted polar encoder -/

namespace Cslib.CodingTheory.PolarEncoderTests

open PolarEncoder

-- All sixteen inputs, checking both halves and the output order.
example : ∀ a b c d : Bool, butterfly 2 #v[a, b, c, d] =
    (#v[(a ^^ c) ^^ (b ^^ d), b ^^ d, c ^^ d, d], 4) := by
  simp [butterfly, xorLayer, countedMap_spec]
  decide +kernel

-- Read the retained indices in increasing order.
example : encode (t := 2) {2, 0} #v[true, false, true, true] = ([true, false], 6) := by
  have hs : ({2, 0} : Finset (Fin 4)).sort (· ≤ ·) = [0, 2] := by
    rw [Finset.pair_comm, Finset.sort_insert] <;> simp
  simp [encode, butterfly, xorLayer, countedMap_spec, hs]
  decide +kernel

-- Retaining no output does not prune the full butterfly in this algorithm.
example : encode (t := 2) ∅ #v[true, false, true, true] = ([], 4) := by
  simp [encode, butterfly, xorLayer, countedMap_spec]

-- At length one there are no gates, but the requested output is still read once.
example : encode (t := 0) {0} #v[true] = ([true], 1) := by
  simp [encode, butterfly, countedMap_spec]

end Cslib.CodingTheory.PolarEncoderTests
