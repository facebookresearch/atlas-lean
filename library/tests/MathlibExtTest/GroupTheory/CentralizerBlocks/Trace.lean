/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Trace

/-!
# Tests for periodic recognition

An unmarked piece may occur between two equal markers. It may also occur
at the start of a cyclic spelling with just one marker.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Trace

variable {H V : Type} [Group H] [MulAction H V] {M : Geometry H V}
  {J : Subgroup H} {x y : H}

-- Adjacent inverse codes would be invalid, but zero separates them in an open path.
example (a : Segment M J x 1 1) (b : Segment M J y 0 0)
    (c : Segment M J x⁻¹ (-1) (-1)) (hx : x ∈ J) (hy : y ∈ J) :
    (x * y * x⁻¹) • M.root ≠ M.root := by
  obtain ⟨d, _⟩ := a.append b hx (by decide)
  obtain ⟨e, _⟩ := d.append c (J.mul_mem hx hy) (by decide)
  exact e.moves

example (a : Segment M J x 0 0) (b : Segment M J y 2 2)
    (hb : b.Active) (hx : x ∈ J) (hy : y ∈ J) :
    Marked M J (x * y) := by
  obtain ⟨c, hc⟩ := a.append b hx (by decide)
  exact c.marked (J.mul_mem hx hy) (hc (Or.inr hb)) (by decide)

-- Conjugation by x⁻¹ takes x(xy) to (xy)x. Every such conjugator belongs to J.
example (a : Segment M J x 1 1) (ha : a.Active) (hx : x ∈ J)
    (b : Segment M J y 0 0) (hy : y ∈ J) {z : H}
    (h : z * (x * (x * y)) * z⁻¹ = x * y * x) : z ∈ J := by
  obtain ⟨c, _⟩ := a.append b hx (by decide)
  have hxy := J.mul_mem hx hy
  obtain ⟨u, hu⟩ := a.append c hx (by decide)
  obtain ⟨v, hv⟩ := c.append a hxy (by decide)
  have hl := u.marked (J.mul_mem hx hxy) (hu (Or.inl ha)) (by decide)
  have hr := v.marked (J.mul_mem hxy hx) (hv (Or.inr ha)) (by decide)
  exact hl.conjugator hr h

end MathlibExt.GroupTheory.CentralizerBlocks.Trace
