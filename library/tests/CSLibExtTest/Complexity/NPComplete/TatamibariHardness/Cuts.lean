/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Cuts

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

-- With just one column, even the two outside boundaries are too close.
example {i : TatamibariInstance} (height : 0 < i.1) (width : i.2.1 = 1) :
    ¬Nonempty (Cuts i) := by
  rintro ⟨s⟩
  obtain ⟨hl, hr⟩ := s.ends 0 height
  have := s.spacing 0 height 0 i.2.1 (by omega) le_rfl hl hr
  omega

-- A pair of clues in the end cells of a four-cell row forces the middle cut.
example {i : TatamibariInstance} (s : Cuts i) (height : 0 < i.1) (width : i.2.1 = 4)
    (hl : Marked i 0 0) (hr : Marked i 0 3) : s.edge 0 2 := by
  obtain ⟨b, hb, bl, br⟩ := s.separate 0 height 0 3 (by decide) hl hr
  have := s.spacing 0 height 0 b bl (by omega) (s.ends 0 height).1 hb
  have := s.spacing 0 height b i.2.1 (by omega) le_rfl hb (s.ends 0 height).2
  rwa [show 2 = b by omega]

-- A singleton gap has no choice of slot.
example {i : TatamibariInstance} (s : Cuts i) {r x : ℕ} (hr : r < i.1)
    (hx : x + 1 < i.2.1) (hl : Marked i r x) (hu : Marked i r (x + 1)) :
    s.edge r (x + 1) := by
  obtain ⟨b, ⟨hb, bl, br⟩, _⟩ := s.gap hr (by omega) hx hl hu (by intros; omega)
  rwa [show x + 1 = b by omega]
