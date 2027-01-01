/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-- The vertices with precisely one neighbour. Isolated vertices are not leaves. -/
@[expose] public def SimpleGraph.degreeOneVertices {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | (G.neighborSet v).ncard = 1}
