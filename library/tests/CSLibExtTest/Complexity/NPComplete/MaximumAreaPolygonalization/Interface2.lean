/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface2

/-!
# Parity of a framed board and the sign at a port
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example [Fintype ι] (h : Board d s adj r) :
    ordinary d ≠ [] ∧ (ordinary d).length % 2 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsize⟩ := h.framed (gaps _ h.large)
  exact hsize

example (h : Board d s adj r) (i : ι) (p : Port) (hp : p ∈ ports d.bound (s i)) :
    |p.sign| = 1 :=
  (h.small (gaps _ h.large) i p hp).2.2.2.2.2
