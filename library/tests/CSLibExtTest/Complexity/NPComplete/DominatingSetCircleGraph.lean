/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraph

/-! Check that the reduction handles every bit string and uses the shared decision problem. -/

open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
open Cslib.CookLevin MetaMathlibExt.ComplexityTheory

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, satDec x = dominatingSetCircleGraphDec (f x) :=
  satDec_polyManyOneRed_dominatingSetCircleGraph
