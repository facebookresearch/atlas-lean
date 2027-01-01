/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.DreyfusWagner.Table
meta import CSLibExt.Algorithms.Lean.Graph.DreyfusWagner.Table

/-! Terminal-subset columns, junction relaxation, and duplicate zero distances. -/

namespace Cslib.Algorithms.Lean.DreyfusWagner.TableTests

-- A metric star with hub 3. Terminals cannot realize a length-three tree without it.
private def d (x y : Fin 4) : ℕ := if x = y then 0 else if x = 3 ∨ y = 3 then 1 else 2
private def sites : List (Fin 4) := [0,1,2,3]
private def ts : List (Fin 4) := [1,2]

private theorem tri : ∀ a b c, d a c ≤ d a b + d b c := by decide
example (p : Plan (Fin 4)) (cover : ts.toFinset ⊆ p.leaves) :
    (solve d sites ts 0).1 ≤ p.cost d 0 :=
  (solve_plan d (fun _ _ => Nat.zero_le _) tri sites ts (by decide) 0).2.2 p cover

private def check : IO Unit := do
  let t := table d sites ts 2
  unless t.length == 4 && t.all (fun entry => entry.2.length == 4) do
    throw (IO.userError "four subsets, each with all four root vertices")
  let h := readState t ts.toFinset 3
  let r := readState t ts.toFinset 0
  unless h.1 == 2 && r.1 == 3 && r.2.cost d 0 == 3 && r.2.leaves == ts.toFinset do
    throw (IO.userError "root shift to a shared nonterminal junction")
  unless (solve d sites [1,2,2] 0).1 == 3 && (solve d sites [] 2).1 == 0 do
    throw (IO.userError "deduplicate requested terminals and handle empty demand")

#eval check

end Cslib.Algorithms.Lean.DreyfusWagner.TableTests
