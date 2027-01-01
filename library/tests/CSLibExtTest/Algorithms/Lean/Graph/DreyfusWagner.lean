/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.DreyfusWagner
meta import CSLibExt.Algorithms.Lean.Graph.DreyfusWagner
import Mathlib.Tactic.FinCases

/-! Two indispensable nonterminal junctions, shortest-path expansion, and infeasible terminals. -/

namespace Cslib.Algorithms.Lean.DreyfusWagner.Tests

open Finset SimpleGraph

-- Terminals 0,1 meet at 4. Terminals 2,3 meet at 5; 4--5 joins the two branches.
-- Vertex 6 is isolated. Every chosen metric-closure link must be paid on original edges.
private def links : Finset (Sym2 (Fin 7)) := {s(0, 4),s(1, 4),s(4, 5),s(2, 5),s(3, 5)}
private def G : SimpleGraph (Fin 7) := fromEdgeSet (links : Set (Sym2 (Fin 7)))
private instance : DecidableRel G.Adj := fun _ _ => decidable_of_iff' _ (fromEdgeSet_adj _)
private def unit (_ : Sym2 (Fin 7)) : ℕ := 1
private def requests : List (Fin 7) := [0,1,2,3]

private theorem feasible : Spans G requests.toFinset links := by
  have reach (t : Fin 7) (ht : t ∈ requests) : G.Reachable 0 t := by
    have a : G.Adj 0 4 := by decide
    have b : G.Adj 4 1 := by decide
    have c : G.Adj 4 5 := by decide
    have d : G.Adj 5 2 := by decide
    have e : G.Adj 5 3 := by decide
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Reachable.rfl
    · exact a.reachable.trans b.reachable
    · exact a.reachable.trans (c.reachable.trans d.reachable)
    · exact a.reachable.trans (c.reachable.trans e.reachable)
  have original : ∀ e ∈ links, e ∈ G.edgeFinset := by decide
  refine ⟨fun e he => mem_edgeFinset.mp (original e he),fun a ha b hb => ?_⟩
  exact (reach a (List.mem_toFinset.mp ha)).symm.trans (reach b (List.mem_toFinset.mp hb))

-- Explicit separating cuts certify the lower bound without executing the DP in the proof.
private def side (e : Sym2 (Fin 7)) (v : Fin 7) : Bool :=
  if e = s(0, 4) then v == 0 else if e = s(1, 4) then v == 1 else if e = s(4, 5) then
    decide (v ∈ ([2,3,5] : List (Fin 7))) else if e = s(2, 5) then v == 2 else v == 3

private theorem required {F : Finset (Sym2 (Fin 7))} (ok : Spans G requests.toFinset F) :
    links ⊆ F := by
  have cross : ∀ e ∈ links, ∀ u v : Fin 7, G.Adj u v → s(u, v) ≠ e → side e u = side e v := by
    decide
  have separated : ∀ e ∈ links, ∃ a ∈ requests, ∃ b ∈ requests, side e a ≠ side e b := by decide
  intro e he; by_contra out
  obtain ⟨a,ha,b,hb,ne⟩ := separated e he
  obtain ⟨p⟩ := ok.2 a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb)
  apply ne
  have constant {x y} (q : (fromEdgeSet (F : Set (Sym2 (Fin 7)))).Walk x y) :
      side e x = side e y := by
    induction q with
    | nil => rfl
    | cons h _ ih =>
      have mem := ((fromEdgeSet_adj _).mp h).1
      exact (cross e he _ _ (ok.1 mem) (fun eq => out (eq ▸ mem))).trans ih
  exact constant p

example : IsLeast {v : ℕ | ∃ F : Finset (Sym2 (Fin 7)), Spans G requests.toFinset F ∧
    ∑ e ∈ F, unit e = v} 5 := by
  have card : links.card = 5 := by decide
  refine ⟨⟨links,feasible,by simp [unit,card]⟩,?_⟩
  rintro _ ⟨F,h,rfl⟩; simpa [unit,card] using card_le_card (required h)

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  require (steiner G unit requests == some (5,links)) "two nonterminal Steiner junctions"
  require (graphSolve G unit [1,2,3,2,0] 0 == some (5,links)) "duplicate and root demands"
  let cache := paths G unit
  require (linkLength cache 0 1 == 2 && linkLength cache 0 2 == 3 && linkLength cache 2 3 == 2)
    "terminal metric MST costs 2+3+2, not 5"
  require (steiner G unit ([1,6] : List (Fin 7)) == none) "unreachable terminal"
  require (steiner G unit [] == some (0,∅) && steiner G unit [6] == some (0,∅))
    "empty and singleton"
  let free := fun e => if e = s(4, 5) then 0 else unit e
  require (steiner G free requests == some (4,links)) "zero-price internal edge is still needed"
  let redundant : Finset (Sym2 (Fin 4)) := {s(0, 1),s(1, 2),s(2, 0),s(2, 3)}
  let scan : List (Sym2 (Fin 4)) := [s(0, 1),s(1, 2),s(2, 0),s(2, 3)]
  let clean := trim 0 ({1} : Finset (Fin 4)) redundant scan
  require (clean.card < redundant.card && s(2, 3) ∉ clean) "prune a cycle and dangling edge"

#eval check

end Cslib.Algorithms.Lean.DreyfusWagner.Tests
