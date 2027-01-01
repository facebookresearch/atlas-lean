/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.OddOrders

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

example : (∑ l ∈ ({767, 769} : Finset ℕ), (l : ℝ) * errorTerm l) ≤ 384 + 550 :=
  odd_bound _ (by decide)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
