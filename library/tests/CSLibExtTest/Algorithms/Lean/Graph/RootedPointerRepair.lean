/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.RootedPointerRepair
meta import CSLibExt.Algorithms.Lean.Graph.RootedPointerRepair
import Mathlib.Data.Fin.VecNotation

/-! A transient root, a root on a two-cycle, a fixed root, a price tie, and sign boundaries. -/

namespace Cslib.Algorithms.Lean.PointerRepair.Tests

open Finset Function

-- The cycles are 1 ↔ 2, 3 ↔ 4, and the self-loop at 5. Vertex 0 feeds into the first
-- cycle; 7 → 6 → 5 is an incoming chain in the last component.
private def f : Fin 8 → Fin 8 := ![1,2,1,4,3,5,5,6]
private def price : Fin 8 → ℕ := ![4,2,2,9,1,3,0,7]
private def direct : Fin 8 → Fin 8 := ![0,0,1,4,0,0,5,6]

-- Certify the concrete witness independently of the solver's choice of enumeration.
private theorem direct_rooted : Rooted 0 direct := by
  refine ⟨rfl,fun x => ⟨4,?_⟩⟩
  exact (by decide : ∀ i : Fin 8, direct^[4] i = 0) x

-- Every rooted repair pays at least 10; in particular the cost of fixing a transient
-- root is additional to the charge for the original cycle in the same component.
example : IsLeast {z : ℕ | ∃ h, Rooted 0 h ∧ repairCost price f h = z} 10 := by
  have h := isLeast_repairCost price (fun _ => Nat.zero_le _) f 0
  have val : repairValue price f 0 = 10 := by decide
  exact val ▸ h

-- Zero-price changes are not necessary in every optimum, but are allowed. Here vertex
-- 6 also points directly to the root, without changing the optimal cost.
private def extra : Fin 8 → Fin 8 := Function.update direct 6 0
example : Rooted 0 extra ∧ repairCost price f extra = repairCost price f direct ∧
    6 ∈ edits f extra ∧ 6 ∉ edits f direct := by
  refine ⟨⟨by decide,fun x => ⟨4, (by decide : ∀ i : Fin 8, extra^[4] i = 0) x⟩⟩,?_⟩
  decide

-- Hitting all three cycles alone is insufficient when the prescribed root is transient:
-- the allowed sources must include vertex 0 as well, since its pointer is not fixed.
example : ¬ ∃ h, Rooted (0 : Fin 8) h ∧ ∀ x ∉ ({1,4,5} : Finset (Fin 8)), h x = f x := by
  intro ex
  have root := ((exists_repair_iff (f := f) (r := 0) {1,4,5}).mp ex).1
  exact (by decide : (0 : Fin 8) ∉ ({1,4,5} : Finset (Fin 8))) (root (by decide))

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  require (cycles f == {{1,2},{3,4},{5}}) "cycles counted once, tails excluded"
  require (awayCycles f 0 == cycles f) "transient root does not excuse its future cycle"
  let g := optimalRepair price f 0
  require ((List.finRange 8).map g == (List.finRange 8).map direct) "actual output pointers"
  require (edits f g == {0,1,4,5} && repairCost price f g == 10) "one tied cheapest choice"
  let alternate := redirect f (0 : Fin 8) {2,4,5}
  require (edits f alternate == {0,2,4,5} && repairCost price f alternate == 10 &&
    (List.finRange 8).all (fun x => 0 ∈ orbit alternate x)) "other tied cycle vertex also works"
  require (repairValue price f 1 == 6) "root on the two-cycle charged just once"
  require (repairValue price f 5 == 3) "fixed root already correct"
  require (repairValue (fun _ : Fin 1 => 11) id 0 == 0) "singleton"

#eval check

-- With negative source prices the stated bound can fail: the original map is already
-- rooted, yet an unnecessary change at 2, through vertex 1, earns a negative cost.
private def already : Fin 3 → Fin 3 := fun _ => 0
private def detour : Fin 3 → Fin 3 := ![0,0,1]
private def signed : Fin 3 → ℤ := ![0,0,-1]
example : Rooted 0 detour ∧ repairValue signed already 0 = 0 ∧
    repairCost signed already (optimalRepair signed already 0) = 0 ∧
    repairCost signed already detour = -1 := by
  refine ⟨⟨rfl,fun x => ⟨2, (by decide : ∀ i : Fin 3, detour^[2] i = 0) x⟩⟩,?_⟩
  decide

end Cslib.Algorithms.Lean.PointerRepair.Tests
