/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Separation

/-!
# Cuts for parallel segments and strict comparisons within a site
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

open Tiles

example : Disjoint (trace ((0, 0), (2, 0))) (trace ((0, 1), (2, 1))) :=
  Cut.disjoint (v := (1, 0)) (by unfold Cut; decide)

example : Disjoint (trace ((1, 0), (1, 0))) (trace ((2, 0), (2, 0))) :=
  Cut.disjoint (v := (0, -1)) (by unfold Cut; decide)

example (m : ℕ) : Before m (1, 0) ⟨(3, 2), ⟨0, (1, 1), (0, 0), -1⟩⟩
    ⟨(3, 2), ⟨1, (1, 2), (0, 1), 1⟩⟩ :=
  Or.inr ⟨rfl, by decide⟩
