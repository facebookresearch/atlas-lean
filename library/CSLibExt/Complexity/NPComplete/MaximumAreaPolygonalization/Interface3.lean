/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Assembly

/-!
# Expanding a spanning path into a chain of strips
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open Boundary Tiles

/-- Suppose a finite board satisfies the scale and port bounds. Assume
its segments without common endpoints are disjoint, its two optional
rays at each corner form a positive turn, and the wire lies strictly
outside that angle. Assume also that there is a second terminal and
the wire neighbor of each corner is a bend or a terminal. Then a
spanning path from the root gives a strip chain from the vertical
base, enumerating the ordinary points on its rails within budget. -/
theorem Board.strips {ι : Type} [Finite ι] {d : Drawing} {s : ι → Site}
    {adj : ι → ι → Prop} {r : ι} (h : Board d s adj r)
    (he : Estimates d.bound (scale d.bound))
    (hs : ∀ i, ∀ p ∈ ports d.bound (s i), Small d.bound ⟨(s i).pos, p⟩)
    (hclear : ∀ i j k l, adj i j → adj k l →
      Separate ((s i).pos, (s j).pos) ((s k).pos, (s l).pos) →
      Disjoint (trace ((s i).pos, (s j).pos)) (trace ((s k).pos, (s l).pos)))
    (hout : ∀ i a c, (s i).other = .corner a c →
      0 < tri (s i).pos a c ∧
        (tri (s i).pos a (s i).wire < 0 ∨ tri (s i).pos (s i).wire c < 0))
    (hterm : ∃ t, t ≠ r ∧ (s t).other = .terminal)
    (hwire : ∀ i a c, (s i).other = .corner a c → ∀ j, (s i).wire = (s j).pos →
      (s j).other = .terminal ∨ ∃ z, (s j).other = .bend z)
    (hp : Spans adj r) :
    let base := (((0 : ℝ), (rise d : ℝ)), Anchors.B)
    ∃ ps, (rails ps).Perm (ordinary d) ∧ Strips base ps ∧ cost base ps ≤ (budget d : ℝ) := by
  obtain ⟨j, l, hn, hc, hperm, ht, hw⟩ := StripChain.order h hterm hwire hp
  exact StripChain.assemble h he hs hclear hout hn hc hperm ht hw

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
