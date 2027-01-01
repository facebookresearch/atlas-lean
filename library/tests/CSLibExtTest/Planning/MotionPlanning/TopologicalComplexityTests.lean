/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.TopologicalComplexity

/-!
# Tests for topological complexity

A one-point space is contractible, so its topological complexity is $1$ and its reduced
topological complexity is $0$. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Planning.MotionPlanning

namespace CSLibExtTest.Planning.MotionPlanning.TopologicalComplexity

/-- A point has topological complexity $1$. -/
theorem topologicalComplexity_unit : topologicalComplexity Unit = 1 :=
  (topologicalComplexity_eq_one_iff_contractible Unit).2 inferInstance

/-- A point has reduced topological complexity $0$. -/
example : reducedTopologicalComplexity Unit = 0 :=
  (reducedTopologicalComplexity_eq_zero_iff Unit).2 topologicalComplexity_unit

end CSLibExtTest.Planning.MotionPlanning.TopologicalComplexity
