/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DecisionTreeSpectralGranularity

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open BooleanCube StatMech.OSSS

-- At depth zero, no denominator is needed.
example {n : ℕ} (b : Bool → ℤ) (v : Bool) (S : Finset (Fin n)) :
    ∃ z : ℤ, boolFourierCoeff n (fun _ => (b v : ℝ)) S = z := by
  simpa only [DecisionTree.depth,DecisionTree.eval,pow_zero,one_mul] using
    (decision_tree_spectral_granularity (DecisionTree.leaf v) b).2 S
