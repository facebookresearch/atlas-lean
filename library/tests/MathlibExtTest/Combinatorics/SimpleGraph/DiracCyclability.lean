/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DiracCyclability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace DiracCyclabilityTest
open SimpleGraph SimpleGraph.DiracCyclability Finset

-- K₂,₃: a cycle through two vertices on the larger shore must use both smaller
-- vertices as well. There are eight rooted directed listings of that four-cycle.
private abbrev Small := Fin 2
private abbrev Big := Fin 3
private abbrev V := Small ⊕ Big
private abbrev kb := completeBipartiteGraph Small Big
private instance : DecidableRel kb.Adj := fun x y => inferInstanceAs
  (Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)))
private abbrev orderV : List V := [.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]
private abbrev pair : Finset V := {.inr 0, .inr 2}
private abbrev triple : Finset V := {.inr 0, .inr 1, .inr 2}
example : kb.IsVertexConnected 2 := (sharp 2 (by decide)).1
example : Cyclable kb pair := dirac (by decide : 2 ≤ 2) (sharp 2 (by decide)).1 _ (by decide)
example : (listings kb orderV pair).length = 8 ∧ listings kb orderV triple = [] := by decide +kernel
example : ¬Cyclable kb triple := by
  apply mt ((listings_iff kb orderV (by decide +kernel) triple).mpr)
  decide +kernel
example : Cyclable kb ∅ := dirac (by decide : 2 ≤ 2) (sharp 2 (by decide)).1 _ (by simp)
example : (completeBipartiteGraph (Fin 3) (Fin 4)).IsVertexConnected 3 := (sharp 3 (by decide)).1

-- The seed triangle is shorter than k=4, and every old vertex is protected.
-- A fan of size four to these three vertices is impossible; the short-cycle
-- branch must take all three contacts and replace a single edge instead.
private abbrev five := (⊤ : SimpleGraph (Fin 5))
private theorem connFive : five.IsVertexConnected 4 := by
  classical
  refine ⟨by decide, ?_⟩; intro T small
  obtain ⟨v, _, vo⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin 5)).card by simp; omega)
  let W := (T : Set (Fin 5))ᶜ; let a : W := ⟨v, vo⟩
  apply (five.induce W).connected_iff_exists_forall_reachable.mpr ⟨a, ?_⟩
  intro b; by_cases eq : a = b
  · subst b; exact .refl _
  · exact (show (five.induce W).Adj a b from fun h => eq (Subtype.ext h)).reachable
example : ∃ l, CycleList five 0 l ∧ ∀ z ∈ ({3, 0, 1, 2} : Finset (Fin 5)), z ∈ l := by
  apply insert_mark (S := {0, 1, 2}) (l := [0, 1, 2]) connFive
  · unfold CycleList; decide +kernel
  all_goals decide +kernel

-- Replace 1--2--3--4 of the original six-cycle by 1--7--6--4. The fan leg
-- through 7 is not a single edge. Labels 2 and 3 may disappear, but 0 and 5
-- remain and 6 is inserted. The graph need not be highly connected for splicing.
private def edges : Finset (Fin 8 × Fin 8) :=
  {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 7), (7, 1), (6, 4)}
private def detourGraph := SimpleGraph.fromRel (fun x y => (x, y) ∈ edges)
private instance : DecidableRel detourGraph.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ edges ∨ (y, x) ∈ edges)))
private abbrev old : List (Fin 8) := [0, 1, 2, 3, 4, 5]
private def legs : Contacts detourGraph 6 old.toFinset 2 where
  hit := ![1, 4]
  inside := ![[7], []]
  mem := by decide +kernel
  inj := by intro i j; revert j i; decide +kernel
  chain := by decide +kernel
  simple := by decide +kernel
  avoids := by decide +kernel
  disjoint := by intro i j ne; fin_cases i <;> fin_cases j <;> simp_all [Fin.isValue]
example : interior legs 0 1 = [7, 6] := by decide +kernel
example : let l : List (Fin 8) := [0, 1, 7, 6, 4, 5]
          CycleList detourGraph 0 l ∧ ∀ z ∈ ({6, 0, 5} : Finset (Fin 8)), z ∈ l := by
  apply splice (p := [0]) (u := 1) (mid := [2, 3]) (v := 4) (q := [5])
    (S := {0, 5}) (i := 0) (j := 1) (F := legs)
  · unfold CycleList; decide +kernel
  all_goals decide +kernel
example : check detourGraph {0, 5, 6} [0, 1, 7, 6, 4, 5] = true ∧
    check detourGraph {0, 5, 6} old = false ∧
    check detourGraph {0} [0, 1, 0, 5] = false := by decide +kernel

end DiracCyclabilityTest
