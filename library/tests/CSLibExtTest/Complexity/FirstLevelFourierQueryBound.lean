/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.FirstLevelFourierQueryBound

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open BooleanCube StatMech StatMech.OSSS

example {n : ℕ} (T : DecisionTree (Fin n)) (v : Bool → ℝ)
    (hs : ∀ x : BoolCube n, (v (T.eval x))^2 = 1) :
    (∑ i, boolFourierCoeff n (fun x => v (T.eval x)) {i})^2 ≤
      𝔼 x : BoolCube n, ((T.queried x).card:ℝ) := by
  simpa only [hs,Fintype.expect_const,one_mul] using first_level_fourier_query_bound T v
