/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ApproximateQueryAdvantage
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open BooleanCube StatMech.OSSS
example (f : BoolCube 3 → Bool) :=
  approximate_query_advantage (DecisionTree.node 0 (.leaf true) (.leaf false)) f (by simp [queried])
