/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Force

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {i : OrientalHouseInstance} (w : WellFormed i) (r : Trace i) (s t : Cell i)
    (hs : coords s = i.1) (hd : MovesInDirection s t (entry i s).2) :
    r.time t = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hne, hw⟩ := w
  have step := r.cut (a := (s, t)) hs (hs ▸ hne) hd
    (fun y hy h => hy ((hw s y h).1 hs)) .refl
  change r.time s + 1 = r.time t at step
  rw [(r.start hs).1] at step
  exact step.symm
