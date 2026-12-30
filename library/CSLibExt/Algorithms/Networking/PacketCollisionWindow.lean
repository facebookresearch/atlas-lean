/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Collision window for unit-length packets

On a shared channel, packets of unit length that start at the times `t` and `s` occupy `[t, t + 1)`
and `[s, s + 1)`, and they collide when these intervals intersect.

## Main results

* `unitPackets_collide_iff`: the packets collide if and only if `s` lies in the window
  `(t - 1, t + 1)`.

## References

* D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992, Section 4.2.4,
  pp. 287–288, Fig. 4.7 and the preceding discussion.
-/

public section

namespace Cslib.Algorithms.Networking

/-- **Collision window for unit-length packets.** Let two distinct unit-length packets start at
real times $t$ and $s$, which may be equal. A packet starting at $u$ occupies $[u, u + 1)$, and
the packets collide exactly when their occupied intervals intersect. They collide if and only if
$s \in (t - 1, t + 1)$.

This is a corollary of Mathlib's `Set.Ico_inter_Ico`, the intersection of two half-open intervals.

Source: D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992,
Section 4.2.4, pp. 287–288, Fig. 4.7 and the preceding discussion. -/
theorem unitPackets_collide_iff (t s : ℝ) :
    (Set.Ico t (t + 1) ∩ Set.Ico s (s + 1)).Nonempty ↔ s ∈ Set.Ioo (t - 1) (t + 1) := by
  rw [Set.Ico_inter_Ico, Set.nonempty_Ico, sup_lt_iff, lt_inf_iff, lt_inf_iff, Set.mem_Ioo,
    sub_lt_iff_lt_add]
  simp

end Cslib.Algorithms.Networking
