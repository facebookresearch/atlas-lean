/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Switch

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {i : OrientalHouseInstance} {u : Frame} (H : Switch.Hub i u 2)
    (r : Trace i) (hr : Switch.Spokes H r)
    (h : r.time (H.recv 0) + 1 = r.time (H.send 1)) :
    r.time (H.recv 3) + 1 = r.time (H.send 0) := by
  obtain ⟨on, hm⟩ := Switch.forced H r hr
  cases on
  · have e : H.send 0 = H.send 1 := r.inj ((hm 0).symm.trans h)
    exact absurd (H.send_inj e) (by decide)
  · exact hm 3

example (u : Frame) :
    Switch.near (Switch.sink (w := 2) 0) (Switch.source (w := 2) 3) ∧
    ¬ Covered (Switch.sinkClue u (w := 2) 0) u.s u.s := by
  constructor
  · unfold Switch.near
    exact Or.inr ⟨by decide, by decide⟩
  · change ¬ Covered u.n u.s u.s
    have := u.rotation
    unfold Covered
    omega
