/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Seed

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {i : OrientalHouseInstance} {u : Frame} (s : Seed i u) (r : Trace i) :
    r.time s.f + 1 = r.time s.a := by
  have hf := s.down.1.rev
  rw [show back u.s = u.n by have := u.rotation; unfold back; grind] at hf
  exact (r.follow hf s.marks.2.2.2.2.1.2.1).mp (s.forced r).2.1
