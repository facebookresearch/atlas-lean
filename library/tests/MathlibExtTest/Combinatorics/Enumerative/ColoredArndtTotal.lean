/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredArndtTotal

/-! # Regression tests for total colored Arndt compositions -/

namespace MetaMathlibExt

-- The empty composition contributes one, with no choices of colors.
example : (∑ k ∈ Finset.range 1, coloredArndtCount 0 k) = 1 := by decide

-- One-part, two-part, and three-part compositions all contribute at weight four.
example : (∑ k ∈ Finset.range 5, coloredArndtCount 4 k) = 9 := by decide

example : (∑ k ∈ Finset.range 6, coloredArndtCount 5 k) = 22 := by decide

end MetaMathlibExt
