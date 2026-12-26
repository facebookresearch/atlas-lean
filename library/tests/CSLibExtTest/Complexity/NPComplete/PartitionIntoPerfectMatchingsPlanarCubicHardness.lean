/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness

/-! # The reduction gives a polynomial-time map on arbitrary bit strings -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ w, Cslib.CookLevin.satDec w = partitionIntoPerfectMatchingsPlanarCubicDec (f w) :=
  satDec_polyManyOneRed_partitionIntoPerfectMatchingsPlanarCubic
