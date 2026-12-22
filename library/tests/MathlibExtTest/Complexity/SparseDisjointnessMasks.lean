/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseDisjointnessMasks

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (d : ℕ) (U V : Finset (Fin 4)) (h : Disjoint U V) :
    charge d U V ≤ 6 * (U.card + V.card : ℝ) + 2 := (public_mask_cost U V h).2.2.2 d

example (U V : Finset Bool) : charge 0 U V = 2 := rfl
