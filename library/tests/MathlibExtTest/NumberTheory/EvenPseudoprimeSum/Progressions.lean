/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Progressions

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : (∑ v ∈ ({34, 46} : Finset ℕ), 1 / (v : ℝ)) ≤ (4 / 3) / 3 := by
  simpa using short_sum (l := 3) (by decide) {34, 46} (by decide)

example : (∑ v ∈ ({82, 94} : Finset ℕ), 1 / (v : ℝ)) ≤ (1 + log 2) / (8 * 3) := by
  simpa using long_sum (l := 3) (p := 2) (a := 1) (by decide) (by decide) {82, 94} (by decide)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
