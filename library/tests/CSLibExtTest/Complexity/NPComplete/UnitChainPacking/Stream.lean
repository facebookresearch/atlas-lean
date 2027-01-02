/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Stream

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open MetaMathlibExt.BitstringEncoding

example : IsPolyTime (fun s =>
    (colorItems (vertices s) (edges s)).flatMap (fun i => bitEncode i)) :=
  poly_colorItems (f := fun _ i => bitEncode i) fun _ hi => hi.binary
