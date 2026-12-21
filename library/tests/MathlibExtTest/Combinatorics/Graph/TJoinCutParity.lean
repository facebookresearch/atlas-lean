/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.TJoinCutParity

open SimpleGraph MathlibExt.Combinatorics.Optimization.TJoin
open Finset

private def isolated : EdgeIndexedMultigraph Bool Empty where
  ends := Empty.elim
  loopless := fun e ↦ Empty.elim e

-- Two terminals in different singleton components do not give a join, despite even total size.
example : ¬∃ J, IsTJoin isolated univ J := by
  classical
  intro hJ
  let C := isolated.underlying.connectedComponentMk false
  have hc := (tJoin_cut_parity_and_existence isolated univ).2.mp hJ C
  have hg : isolated.underlying = ⊥ := by ext x y; simp
  have hs : C.supp = {false} := by
    ext x
    rw [ConnectedComponent.mem_supp_iff]
    exact ⟨fun h ↦ reachable_bot.mp (hg ▸ ConnectedComponent.exact h),
      fun h ↦ congrArg isolated.underlying.connectedComponentMk h⟩
  simp [hs] at hc

-- On a connected graph the single component condition reduces to total parity.
example {V E : Type*} [Fintype V] [DecidableEq V] [Finite E] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (h : M.underlying.Connected) (T : Finset V)
    (hT : Even T.card) : ∃ J, IsTJoin M T J := by
  classical
  apply (tJoin_cut_parity_and_existence M T).2.mpr
  intro C
  have hs : C.supp = Set.univ := Set.eq_univ_of_forall fun v ↦
    (C.mem_supp_iff v).mpr ((ConnectedComponent.sound (h v C.out)).trans C.out_eq)
  simpa [hs] using hT

private def pairGraph : EdgeIndexedMultigraph Bool Unit where
  ends _ := s(false, true)
  loopless := by intro _ v; cases v <;> decide

private abbrev triple : Multiset Unit := {(), (), ()}

-- Using the same edge three times gives a join of both endpoints. Its cut counts occurrences.
example : let S : Finset Bool := {false}
    let n := (triple.filter fun e ↦ pairGraph.ends e ∈
      MathlibExt.Combinatorics.Optimization.ConstrainedForest.cutEdges pairGraph.underlying S).card
    Odd n ∧ 1 ≤ n := by
  classical
  have hJ : IsTJoin pairGraph univ triple := by
    change oddDegreeVertices _ = _
    ext v
    simp only [oddDegreeVertices, mem_filter, mem_univ, true_and, iff_true]
    have hall (i : ↥triple) : (multisetGraph pairGraph triple).Inc v i := by
      change v ∈ s(false, true)
      cases v <;> decide
    rw [← (multisetGraph pairGraph triple).filter_inc_card v, filter_true_of_mem (fun i _ ↦ hall i)]
    simpa using (show Odd 3 from ⟨1, rfl⟩)
  apply (tJoin_cut_parity_and_existence pairGraph univ).1 triple hJ {false}
  simp [IsTOdd]
