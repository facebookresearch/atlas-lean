/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityMemNP

/-! # Tests for the triangle scan and membership in NP -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

example (k : ℕ) (hk : 3 ≤ k) : triangleFreeKColorabilityDec k ∈ Cslib.Complexity.NP :=
  triangleFreeKColorability_mem_NP k hk

-- The edges form a triangle even though the given orientations have no directed cycle.
-- The first edge writes 2 as `[false]`, the second as its canonical `[false, true]`.
example : hasTriangle (delimit (delimit [] ++ [false]) ++
    bitEncode ([(2, 1), (0, 1)] : List (ℕ × ℕ))) = true := by decide

-- Three incident edges do not suffice: the leaves of this star are pairwise nonadjacent.
example : hasTriangle (bitEncode ([(0, 1), (0, 2), (0, 3)] : List (ℕ × ℕ))) = false := by
  decide

#print axioms triangleFreeKColorability_mem_NP
