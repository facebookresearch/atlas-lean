/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Unary

/-! # Recovering coordinates from a polynomial-time linear index -/

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

example : PolyCount (fun w => (firstFrame w).length / (afterFrame w).length +
    (firstFrame w).length % (afterFrame w).length) := by
  have hi := PolyCount.length polyFirstFrame
  have hw := PolyCount.length polyAfterFrame
  exact (quotient hi hw).add (remainder hi hw)
