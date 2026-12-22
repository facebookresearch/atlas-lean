/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LatticeSegmentVisibility

open MathlibExt.NumberTheory

example : (latticeSegment (1, 7) (7, 3)).ncard = 3 := by
  rw [ncard_latticeSegment (by decide)]; decide +kernel

#print axioms ncard_latticeSegment
#print axioms latticeSegment_visible_iff
