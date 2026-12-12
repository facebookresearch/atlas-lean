/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DecisionTreeNormalForms

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

-- A single query has two leaves and gives one-literal bounds without a read-once condition.
open StatMech.OSSS in
example {E : Type*} (e : E) : (DecisionTree.node e (.leaf true) (.leaf false)).leafCount = 2 := rfl
