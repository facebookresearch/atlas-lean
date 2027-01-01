/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14FreeMemNP

/-! # Tests of the independent domination certificate on raw bit strings -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free

open BitstringEncoding (bitDecode_bitEncode bitEncode)
open IndependentDominatingSet (IndependentDominatingSetInstance)

example : independentDominatingSetGirthNineHX85K14FreeDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetGirthNineHX85K14Free_mem_NP

private def path (k : ℕ) := bitEncode ((3, [(0, 1), (1, 2)], k) : IndependentDominatingSetInstance)

-- Keeping only the centre dominates both ends, with opposite orientations in the edge list.
example : check (path 1) (bitEncode 2) (bitEncode [0, 2]) = true := by decide

-- Keeping the two ends works at budget two, but not at budget one.
example : check (path 2) (bitEncode 1) (bitEncode [1]) = true := by decide
example : check (path 1) (bitEncode 1) (bitEncode [1]) = false := by decide

-- Keeping vertices 0 and 1 dominates the path but is not independent.
example : check (path 2) (bitEncode 1) (bitEncode [2]) = false := by decide

-- Keeping just vertex 0 is independent but fails to dominate vertex 2.
example : check (path 1) (bitEncode 2) (bitEncode [1, 2]) = false := by decide

-- Duplicate omissions, a false count and a truncated frame are all rejected.
example : check (path 1) (bitEncode 2) (bitEncode [1, 1]) = false := by decide
example : check (path 1) (bitEncode 2) (bitEncode [1]) = false := by decide
example : check (path 1) (bitEncode 2) [true] = false := by decide

-- Even a correct list cannot rescue an instance whose budget exceeds the vertex count.
example : independentDominatingSetGirthNineHX85K14FreeDec (path 4) = false := by
  have h : ¬ WellFormed (3, [(0, 1), (1, 2)], 4) := fun hw => absurd hw.2.2.1 (by decide)
  simp [independentDominatingSetGirthNineHX85K14FreeDec, path, bitDecode_bitEncode, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free
