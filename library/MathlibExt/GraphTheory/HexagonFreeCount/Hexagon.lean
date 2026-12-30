/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Six distinct vertices in cyclic order

The explicit six-vertex embedding also diagnoses when large common neighborhoods cannot overlap.
-/

public section

namespace MathlibExt.GraphTheory.HexagonFreeCount

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Six consecutive adjacencies.** Six distinct vertices joined by edges in cyclic order
exhibit a copy of the six-cycle. -/
theorem hexagon {a b c d e f : V} (hd : [a, b, c, d, e, f].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfa : G.Adj f a) : cycleGraph 6 ⊑ G := by
  let images := [a, b, c, d, e, f]
  refine ⟨⟨⟨images.get, ?_⟩, hd.injective_get⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | assumption | exact hab.symm | exact hbc.symm | exact hcd.symm | exact hde.symm |
      exact hef.symm | exact hfa.symm | exact False.elim (of_decide_eq_false rfl h)

/-- **Disjoint large common neighborhoods at nonneighbors.** Let $w,u,v$ be distinct vertices of
a finite hexagon-free graph, with $u$ and $v$ nonadjacent to $w$. If $u$ and $v$ each have at
least three common neighbors with $w$, the two sets of common neighbors are disjoint. -/
theorem disjoint_noncentral [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : (cycleGraph 6).Free G) {w u v : V}
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) (hnu : ¬ G.Adj w u) (hnv : ¬ G.Adj w v)
    (hu : 3 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card)
    (hv : 3 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card) :
    Disjoint (G.neighborFinset w ∩ G.neighborFinset u)
      (G.neighborFinset w ∩ G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨y, hy, hyx'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := G.neighborFinset w ∩ G.neighborFinset u)
    (by simp only [Finset.card_singleton]; omega)
  have hyx : y ≠ x := by simpa only [Finset.mem_singleton] using hyx'
  obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x, y}) (t := G.neighborFinset w ∩ G.neighborFinset v) (by simp [Ne.symm hyx]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzs
  simp only [Finset.mem_inter, mem_neighborFinset] at hxu hxv hy hz
  have sep {t : V} (ht : G.Adj w t) : t ≠ w ∧ t ≠ u ∧ t ≠ v :=
    ⟨ht.ne.symm, fun h => hnu (h ▸ ht), fun h => hnv (h ▸ ht)⟩
  have sx := sep hxu.1
  have sy := sep hy.1
  have sz := sep hz.1
  apply hG (hexagon (a := w) (b := y) (c := u) (d := x) (e := v) (f := z) ?_
    hy.1 hy.2.symm hxu.2 hxv.2.symm hz.2 hz.1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

end MathlibExt.GraphTheory.HexagonFreeCount
