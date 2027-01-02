/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Times
meta import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Times

/-! In the computed schedule on this center-rooted star the center makes one call in every round, in
label order. -/

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast.TimesTests

open Finset

private def star : Rooting 5 where
  root := 0
  parent := fun _ => 0
  level := fun x => if x = 0 then 0 else 1
  lower := by decide

-- Independent pigeonhole obstruction: four siblings must be heard in four distinct positive rounds.
example (t : Fin 5 → ℕ) (ok : star.ValidTimes t) {k : ℕ} (bound : ∀ x, t x ≤ k) : 4 ≤ k := by
  have size : (star.children 0).card = 4 := by decide
  have room : (star.children 0).card ≤ (Ioc 0 k).card := by
    apply card_le_card_of_injOn t
    · intro y hy; have ne : y ≠ star.root := (mem_filter.mp hy).2.1
      have lt := ok.2.1 y ne
      change t 0 < t y at lt; have root : t 0 = 0 := ok.1
      exact mem_Ioc.mpr ⟨by omega,bound y⟩
    · exact ok.2.2 0
  simpa [size] using room

private def check : IO Unit := do
  unless star.durations.toList == [4,0,0,0,0] && star.receptions.toList == [0,1,2,3,4] do
    throw (IO.userError "star: leaf times, center time, and tie order")

#eval check

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast.TimesTests
