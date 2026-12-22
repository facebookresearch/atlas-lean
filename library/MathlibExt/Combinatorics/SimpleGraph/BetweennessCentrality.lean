/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Finset.Sym

/-! # Betweenness centrality of a finite simple graph -/

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Betweenness centrality.** Sum over unordered pairs of distinct vertices other than `v`.
Each pair contributes the fraction of its shortest paths that pass through `v`, or `0` if its
endpoints are in different components. There is no normalization by the number of pairs.

Source: David Easley and Jon Kleinberg, *Networks, Crowds, and Markets*, Cambridge University
Press, 2010, Section 3.6, pp. 74–75. -/
@[expose] public def betweennessCentrality (v : V) : ℚ :=
  let contribution (s t : V) : ℚ :=
    -- A shortest walk is a path, so its length is strictly less than the number of vertices.
    match (List.range (Fintype.card V)).find? (fun n ↦ (G.finsetWalkLength n s t).Nonempty) with
    | none => 0
    | some n =>
      let walks := G.finsetWalkLength n s t
      ((walks.filter fun p ↦ v ∈ p.support).card : ℚ) / walks.card
  have hsymm (s t : V) : contribution s t = contribution t s := by
    let e : G.Walk s t ≃ G.Walk t s :=
      ⟨Walk.reverse, Walk.reverse, Walk.reverse_reverse, Walk.reverse_reverse⟩
    have hcard (n : ℕ) : (G.finsetWalkLength n s t).card = (G.finsetWalkLength n t s).card :=
      Finset.card_equiv e (by simp [e, mem_finsetWalkLength_iff, Walk.length_reverse])
    have hfind : (fun n ↦ decide (G.finsetWalkLength n s t).Nonempty) =
        (fun n ↦ decide (G.finsetWalkLength n t s).Nonempty) := by
      funext n
      simp only [← Finset.card_pos, hcard n]
    dsimp [contribution]
    rw [hfind]
    split
    · rfl
    · rename_i n _
      have hfilter : ((G.finsetWalkLength n s t).filter fun p ↦ v ∈ p.support).card =
          ((G.finsetWalkLength n t s).filter fun p ↦ v ∈ p.support).card :=
        Finset.card_equiv e (by
          simp [e, mem_finsetWalkLength_iff, Walk.length_reverse, Walk.support_reverse])
      rw [hfilter, hcard n]
  ∑ p ∈ ((Finset.univ.erase v).sym2.filter fun p ↦ ¬ p.IsDiag), Sym2.lift ⟨contribution, hsymm⟩ p

end SimpleGraph
