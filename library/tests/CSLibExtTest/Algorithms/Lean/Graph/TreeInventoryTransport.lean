/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeInventoryTransport
meta import CSLibExt.Algorithms.Lean.Graph.TreeInventoryTransport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A five-vertex tree with initially empty internal vertices, two scan orders,
zero and negative tolls, a singleton, mismatched totals and rejected illegal steps. -/

namespace SimpleGraph.TreeTransport.Tests

open Finset

-- 2 -- 0 -- 1 -- 3, with a fourth edge 1 -- 4. The tolls are 5, 2, 7, 3.
private def parent : Fin 5 → Fin 5 := ![0,0,0,1,1]
private def T : SimpleGraph (Fin 5) := fromRel (fun i j => parent i = j)
private instance : DecidableRel T.Adj := fun _ _ => inferInstanceAs
  (Decidable (_ ≠ _ ∧ (parent _ = _ ∨ parent _ = _)))
private def a : Fin 5 → ℕ := ![0,0,4,1,0]
private def b : Fin 5 → ℕ := ![1,1,0,0,3]
private def order : List (Fin 5) := [0,1,2,3,4]
private def toll (e : Sym2 (Fin 5)) : ℕ :=
  if e = s(0, 1) then 2 else if e = s(0, 2) then 5 else if e = s(1, 3) then 7 else 3

set_option maxRecDepth 10000 in
private theorem tree : T.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · have h01 : T.Adj 0 1 := by decide
    have h02 : T.Adj 0 2 := by decide
    have h13 : T.Adj 1 3 := by decide
    have h14 : T.Adj 1 4 := by decide
    have h (x : Fin 5) : T.Reachable 0 x := by
      fin_cases x
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h01.reachable.trans h14.reachable
    exact ⟨fun u v => (h u).symm.trans (h v)⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card]; decide

-- Independent lower bound from the four separate deficits: 3, 4, 1, 3 units.
-- Comparison is against all legally replayable scripts, not only solver outputs.
private theorem total : ∑ i, a i = ∑ i, b i := by decide
example : IsLeast {c : ℕ | ∃ t, replay T a t = some b ∧ scriptCost toll t = c}
    (∑ e ∈ T.edgeFinset, load T 0 a b e * toll e) :=
  isLeast_scriptCost T tree 0 toll (fun _ _ => Nat.zero_le _) a b total

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  let moves := plan T 0 order a b
  require (moves.length == 11 && scriptCost toll moves == 42) "large integral imbalance"
  require (order.all (fun i => ((replay T a moves).map (· i)) == some (b i))) "legal final stocks"
  let edges : List (Sym2 (Fin 5)) := [s(0, 1),s(0, 2),s(1, 3),s(1, 4)]
  require (edges.map (crossings moves) == [3,4,1,3]) "no unnecessary edge crossings"
  require (edges.map (load T 0 a b) == [3,4,1,3]) "root at internal vertex"
  require (edges.map (load T 4 a b) == [3,4,1,3]) "same cut loads with a different root"
  let other := plan T 4 order.reverse a b
  require (scriptCost toll other == 42 && order.all (fun i =>
    ((replay T a other).map (· i)) == some (b i))) "root and order may vary"
  require ((replay T a [(0,1)]).isNone) "cannot borrow at initially empty center"
  require ((replay T a [(2,3)]).isNone) "nonadjacent move"
  require ((plan T 0 order a a).isEmpty) "no changes needed"
  let free := fun e => if e = s(0, 2) then 0 else toll e
  let detour := [(2,0),(0,2)] ++ moves
  require (scriptCost free moves == 22 && scriptCost free detour == 22 && order.all (fun i =>
    ((replay T a detour).map (· i)) == some (b i))) "another optimum with zero-toll detour"
  let signed := fun e => if e = s(0, 2) then (-1 : ℤ) else (toll e : ℤ)
  require (scriptCost signed detour < scriptCost signed moves) "sign assumption matters"

  let missed := plan T 0 [0,1,3,4,0] a b
  require (((replay T a missed).map (· 2)) == some 4 && b 2 == 0)
    "without vertex 2 the planner cannot empty its stock"
  require (move a (0 : Fin 5) 1 1 == 1 && (replay T a [(0,1)]).isNone)
    "raw truncated subtraction is not a legal move from an empty vertex"

#eval check

example : ¬ ∃ t, replay T a t = some (fun _ => 0) := by
  rw [exists_replay_iff T tree]; decide

example : plan (⊥ : SimpleGraph (Fin 1)) 0 [0] (fun _ => 3) (fun _ => 3) = [] := by decide


-- With toll −1 on a single edge, swapping equal masses has negative cost although
-- the marginals coincide. The real cut lower bound also needs nonnegative tolls.
open MathlibExt.Probability.FiniteTransport in
example (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (tree : G.IsTree)
    (adj : G.Adj 0 1) : let d := cutDistance G 0 (fun _ => (-1 : ℝ))
    let uniform : Fin 2 → ℝ := fun _ => 1 / 2
    let swap : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1 / 2
    IsCoupling uniform uniform swap ∧ transportCost d swap = -1 := by
  dsimp only
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x y; dsimp only; split <;> norm_num
    · intro x; fin_cases x <;> norm_num [Fin.sum_univ_two]
    · intro y; fin_cases y <;> norm_num [Fin.sum_univ_two]
  · have a := cutDistance_adj G tree 0 (fun _ => (-1 : ℝ)) adj
    have b := cutDistance_adj G tree 0 (fun _ => (-1 : ℝ)) adj.symm
    norm_num [transportCost, Fin.sum_univ_two, a, b]

end SimpleGraph.TreeTransport.Tests
