/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Smooth

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example (s : Finset ℕ)
    (hs : ∀ a ∈ s, 0 < a ∧ ∀ q ∈ a.primeFactors, Allowed q ∧ q ≤ 1024) :
    (∑ a ∈ s, 1 / (a : ℝ)) ≤ 2 :=
  smooth_bound (p := 1024) le_rfl s hs

example : smoothCap 262144 = (log 262144 + 5) / 4 := by norm_num [smoothCap]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
