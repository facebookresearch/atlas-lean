/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Spacing

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : 2 + 16 * 3 ≤ (50 : ℕ) :=
  separated (a := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

example : (2 : ℝ) * (∑ x ∈ ({2, 4} : Finset ℕ), 1 / (x : ℝ)) ≤ 1 + log 4 - log 2 := by
  simpa using spaced {2, 4} 2 (by decide) (by decide) (by decide) 4 (by decide) (by decide)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
