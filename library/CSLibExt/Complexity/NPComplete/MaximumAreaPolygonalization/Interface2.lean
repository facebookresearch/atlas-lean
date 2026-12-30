/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Bounds
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Frame

/-!
# Charging the encoded drawing
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open Boundary

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

/-- On a board satisfying the scale estimates, each port obeys the
bounds on position, ray, offset, slot, and sign. -/
theorem Board.small (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (i : ι) (p : Port) (hp : p ∈ ports d.bound (s i)) :
    Small d.bound ⟨(s i).pos, p⟩ := by
  exact Framing.Pin.small ⟨i, p, hp⟩ h he.coarseBound

/-- Given a finite board and the scale estimates, the encoded instance
has an anchor frame of the specified rise and budget. Its small points
are in general position and admit charges for the board adjacency, with
the base paired and its upper endpoint labeled by the root. There is
a positive even number of ordinary points. -/
theorem Board.framed [Fintype ι] (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    ∃ (g : Anchors) (lab : ℝ × ℝ → ι) (mate : ℝ × ℝ → ℝ × ℝ) (δ : ℝ),
      g.e = (rise d : ℝ) ∧ lab g.A = r ∧
      Frame (instanceOf d) g (ordinary d) (budget d : ℝ) ∧
      Charges adj lab mate (Anchors.B :: g.A :: ordinary d) δ (budget d : ℝ) ∧
      General (Anchors.B :: g.A :: ordinary d) ∧ Mates mate g.A Anchors.B ∧
      ordinary d ≠ [] ∧ (ordinary d).length % 2 = 0 := by
  obtain ⟨lab, mate, hl, hc, hg, hm⟩ := Framing.labelled h he
  exact ⟨Framing.anchors h he, lab, mate, _, rfl, hl, Framing.encoded_frame h he,
    hc, hg, hm, Framing.ordinary_size h⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
