/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Emit

/-! # Emitting the entire instance from a padded dense input -/

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

example : IsPolyTime fun w => bitEncode (parse (padDense w)).layout.instanceOf :=
  emitTime isPolyTime_padDense
