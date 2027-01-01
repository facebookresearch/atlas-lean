/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast
meta import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast

/-! To finish in the optimal five rounds, a shallow but busy branch must be called before the
child on a long path; calling the long path first still finishes in six rounds. -/

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast.Tests

open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

private def edges : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(0,5),(5,6),(5,7),(5,8),(5,9),(0,10)]
private abbrev net (k : ℕ) : MinimumBroadcastTimeInstance := (11,edges,[0],k)

private def expected : List (Finset (Sym2 (Fin 11))) := [
  {s(0, 5)}, {s(0, 1),s(5, 6)}, {s(0, 10),s(1, 2),s(5, 7)}, {s(2, 3),s(5, 8)}, {s(3, 4),s(5, 9)}]

example (k : ℕ) (z : ℕ × List (Finset (Sym2 (Fin 11))))
    (h : solveInstance (net k) 0 = some z) :
    MinimumBroadcastTimeFeasible (net k) ↔ z.1 ≤ k := by
  have base : baseSet (net k) = {(0 : Fin 11)} := by
    ext x; change (x : ℕ) ∈ [0] ↔ x = (0 : Fin 11)
    simp only [List.mem_singleton]
    exact ⟨fun h => Fin.ext (b := (0 : Fin 11)) h,fun e => congrArg Fin.val e⟩
  have spec := solveInstance_spec (net k) 0 base
  obtain ⟨d,R⟩ := z; rw [h] at spec; exact spec.2.2.2

-- Besides executing the solver, certify the threshold directly for this fixture.
private def fixed : Rooting 11 where
  root := 0
  parent x := ([0,0,1,2,3,0,5,5,5,5,0] : List (Fin 11)).getD x.val 0
  level := Fin.val
  lower := by decide

private def first (x : Fin 11) := [0,2,3,4,5,1,2,3,4,5,3].getD x.val 0

private theorem valid : fixed.ValidTimes first := by
  refine ⟨rfl,by decide,?_⟩
  have h : ∀ v x y, x ∈ fixed.children v → y ∈ fixed.children v → first x = first y → x = y := by
    decide
  exact fun v x hx y hy => h v x y hx hy

example : fixed.durations[fixed.root] = 5 := by
  have upper := fixed.validTimes_lower valid (K := 5) (by decide) fixed.root
  have t := fixed.receptions_valid
  have space : (fixed.children 5).card ≤
      (Finset.Ioc fixed.receptions[5] fixed.durations[fixed.root]).card := by
    apply Finset.card_le_card_of_injOn (fun (x : Fin 11) => fixed.receptions[x])
    · intro x hx; obtain ⟨ne,px⟩ := (Finset.mem_filter.mp hx).2
      have lower : fixed.receptions[fixed.parent x] < fixed.receptions[x] := t.2.1 x ne
      simp only [px] at lower
      have h := fixed.receptions_add_le x; exact Finset.mem_Ioc.mpr
        ⟨lower,show fixed.receptions[x] ≤ fixed.durations[fixed.root] by omega⟩
    · exact t.2.2 5
  have size : (fixed.children 5).card = 4 := by decide
  have start : fixed.receptions[fixed.parent 5] < fixed.receptions[5] := t.2.1 5 (by decide)
  rw [size,Nat.card_Ioc] at space; omega

private def check : IO Unit := do
  unless solveInstance (net 0) 0 == some (5,expected) do
    throw (IO.userError "a height-first order takes six rounds; longest-first takes five")
  unless (solveInstance (net 0) 4).map Prod.fst == some 9 do
    throw (IO.userError "rerooting at the far end of the path takes nine rounds")
  let singleton : MinimumBroadcastTimeInstance := (1,[],[0],0)
  unless solveInstance singleton 0 == some (0,[]) do
    throw (IO.userError "the source alone needs no call")
  let cyclic : MinimumBroadcastTimeInstance := (3,[(0,1),(1,2),(0,2)],[0],4)
  let disconnected : MinimumBroadcastTimeInstance := (3,[(0,1)],[0],4)
  unless (solveInstance cyclic 0).isNone && (solveInstance disconnected 0).isNone do
    throw (IO.userError "reject a cycle and a disconnected graph, not just a missing predecessor")

#eval check

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast.Tests
