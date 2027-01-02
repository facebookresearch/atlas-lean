/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Rectangles

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

-- Four incident axial segments pass the pairwise test but cannot be placed
-- in one of the templates with at most three arms.
example :
    let rs := [Run.mk (1, 1) (0, 1), ⟨(1, 1), (2, 1)⟩, ⟨(1, 1), (1, 0)⟩, ⟨(1, 1), (1, 2)⟩]
    Run.simple rs ∧ ¬ Run.gaps rs := by decide +kernel
