/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.FifoTapeLaneWidth
public meta import CSLibExt.Computability.Machines.FifoTapeLaneWidth

import Mathlib.Data.Fintype.Pi

open LaneWidth
private def rev (i : Fin 3) := 2-i.val
example : Desc rev Finset.univ := by
  intro i _ j _ h; have : i.val < j.val := h; dsimp only [rev]; omega
example : Dispatch rev 3 := ⟨id,by intro i j h eq; exact (h.ne eq).elim⟩
example : Dispatch (fun i : Fin 0 => i.val) 0 := ⟨id,by intro i; exact i.elim0⟩
example : ¬Dispatch rev 2 := by
  rintro ⟨lane,h⟩
  have closed : ∀ lane : Fin 3 → Fin 2,¬∀ i j,i<j → lane i=lane j → rev i<rev j := by
    decide
  exact closed lane h
