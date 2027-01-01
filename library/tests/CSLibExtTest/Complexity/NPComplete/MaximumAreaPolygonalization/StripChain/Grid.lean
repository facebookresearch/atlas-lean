/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Grid

/-!
# A site and a nonincident edge
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

open Tiles

example {d : Drawing} {s : Fin 3 → Site} {adj : Fin 3 → Fin 3 → Prop}
    (h : Board d s adj 0) (he : Estimates d.bound (scale d.bound))
    (hclear : ∀ i j k l, adj i j → adj k l →
      Separate ((s i).pos, (s j).pos) ((s k).pos, (s l).pos) →
      Disjoint (trace ((s i).pos, (s j).pos)) (trace ((s k).pos, (s l).pos)))
    (h₀₁ : adj 0 1) {a b c : Port}
    (ha : Small d.bound ⟨(s 0).pos, a⟩) (hb : Small d.bound ⟨(s 1).pos, b⟩)
    (hc : Small d.bound ⟨(s 2).pos, c⟩) :
    ClearOf d.bound ⟨(s 0).pos, a⟩ ⟨(s 1).pos, b⟩ ⟨(s 2).pos, c⟩ ⟨(s 2).pos, c⟩ :=
  distant (i := 0) (j := 1) (k := 2) (l := 2) h he hclear ha hb hc hc rfl rfl rfl rfl
    (.inr h₀₁) (.inl rfl) (by decide) (by decide) (by decide) (by decide)
