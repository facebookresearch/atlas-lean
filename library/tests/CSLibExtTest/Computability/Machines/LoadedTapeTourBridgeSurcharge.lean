/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.LoadedTapeTourBridgeSurcharge
public meta import CSLibExt.Computability.Machines.LoadedTapeTourBridgeSurcharge

import Mathlib.Tactic
open LoadTour

example : deficit (n:=2) [(0,2),(0,1)] 0 = -2 := by decide
example : deficit (n:=3) [(0,2),(2,0),(1,3),(3,1)] 1 = 0 := by decide

example : ∃ j : Bool → List (Fin 3 × Fin 3), ∀ i k, deficit (j i) k = 0 := by
  let C := fun i : Bool => if i then ({0} : Finset (Fin 2)) else {1}
  obtain ⟨j,zero,_⟩ := schedules C (fun i => by cases i <;> simp [C]) (0 : Fin 3)
  exact ⟨j,zero⟩
