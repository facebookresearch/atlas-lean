/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TruthTableParityDegree

open BinaryPolynomial Finset
open scoped BigOperators

-- The one-variable identity has an odd truth table and a nonzero full monomial.
example (a : Finset (Fin 1) → ZMod 2)
    (rep : ∀ T : Finset (Fin 1), (if 0 ∈ T then (1 : ZMod 2) else 0) = ∑ S ∈ T.powerset, a S) :
    a univ = 1 := by
  apply (top_monomial_iff_odd a (fun T => decide (0 ∈ T)) (by simpa using rep)).2
  decide
