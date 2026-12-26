/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Drawing

/-! # Planarity of a layout with an unsatisfiable clause -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings (Graph)

example : (Graph (Triples.mk 1 (fun _ => (0, false))).layout.instanceOf).IsPlanar :=
  Drawing.planar (t := Triples.mk 1 (fun _ => (0, false))) (by decide)
