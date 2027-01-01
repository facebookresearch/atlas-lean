/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Ports

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch Zone

-- A horizontal input has no other possible source on the preceding right edge.
example {m n : Mode} {y : ℕ} {z : Zone} (hm : ¬m.last)
    (hz : (25, y) ∈ piece m z) (ht : (0, y) ∈ piece n prev) : z = east := by
  have := across hm hz ht
  grind

-- The bottom row closes the two sides of the vertical output.
example (m : Mode) (h : m.bottom) : Touch m sw south ∧ Touch m south se :=
  (ports m).2.2.2.2.2.2.2 h
