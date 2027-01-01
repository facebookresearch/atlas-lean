/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Optimization.TJoinDominantIntegrality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `edmonds_johnson_tJoin_dominant`

In a connected graph every even terminal set has a join. Two isolated terminals form an even set,
but the dominant is empty and the packings are unbounded. For two parallel edges of costs 2 and 5
between the terminals, the common value is 2.
-/

namespace MathlibExtTest.Combinatorics.Optimization.TJoinDominantIntegrality

open Finset SimpleGraph
open MathlibExt.Combinatorics.Optimization.TJoin

-- In a connected graph, the cost of every point of the dominant is at least that of some join.
example {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (h : M.underlying.Connected) (T : Finset V)
    (hT : Even T.card) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Finset E, IsTJoin M T J.val ∧ ∀ y ∈ dominant M T, ∑ e ∈ J, c e ≤ ∑ e, c e * y e := by
  classical
  obtain ⟨-, -, -, H⟩ := edmonds_johnson_tJoin_dominant M T hT
  obtain ⟨J, hJ, -, hmin, -⟩ := (H c hc).1 fun C ↦ by
    have hs : C.supp = Set.univ := Set.eq_univ_of_forall fun v ↦
      (C.mem_supp_iff v).mpr ((ConnectedComponent.sound (h v C.out)).trans C.out_eq)
    simpa [hs] using hT
  exact ⟨J, hJ, fun y hy ↦ hmin.2 ⟨y, hy, rfl⟩⟩

private def isolated : EdgeIndexedMultigraph Bool Empty where
  ends := Empty.elim
  loopless := fun e ↦ Empty.elim e

private theorem isolated_supp (C : isolated.underlying.ConnectedComponent) :
    ∃ v, C.supp = {v} := by
  have hg : isolated.underlying = ⊥ := by ext x y; simp
  refine ⟨C.out, ?_⟩
  ext x
  rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact reachable_bot.mp (hg ▸ ConnectedComponent.exact (h.trans C.out_eq.symm))
  · rintro rfl
    exact C.out_eq

-- Two isolated terminals: the terminal set is even, but there is no join, the dominant is empty and
-- the packings are unbounded.
open Classical in
example : dominant isolated univ = ∅ ∧ (¬∃ J, IsTJoin isolated univ J) ∧
    ∀ c : Empty → ℝ, ¬BddAbove ((fun z ↦ ∑ S, z S) '' tCutPackings isolated univ c) := by
  obtain ⟨-, hjoin, hdom, H⟩ := edmonds_johnson_tJoin_dominant isolated univ (by decide)
  have hodd : ∃ C : isolated.underlying.ConnectedComponent, Odd (univ ∩ C.supp.toFinset).card := by
    let C := isolated.underlying.connectedComponentMk false
    obtain ⟨v, hv⟩ := isolated_supp C
    exact ⟨C, by simp [hv]⟩
  exact ⟨hdom.mpr hodd, hjoin.mpr hodd, fun c ↦ (H c fun e ↦ e.elim).2 hodd⟩

private def parallel : EdgeIndexedMultigraph Bool Bool where
  ends _ := s(false, true)
  loopless := by intro _ v; cases v <;> decide

private theorem mem_oddDegreeVertices_parallel (J : Multiset Bool) (v : Bool) :
    v ∈ oddDegreeVertices (multisetGraph parallel J) ↔ Odd J.card := by
  classical
  have h (i : ↥J) : (multisetGraph parallel J).Inc v i := by
    change v ∈ s(false, true)
    cases v <;> decide
  simp only [oddDegreeVertices, mem_filter, mem_univ, true_and]
  rw [← (multisetGraph parallel J).filter_inc_card v, filter_true_of_mem fun i _ ↦ h i]
  simp

private theorem parallel_supp (C : parallel.underlying.ConnectedComponent) : C.supp = Set.univ := by
  have h (v : Bool) : parallel.underlying.Reachable v C.out := by
    have h' : parallel.underlying.Adj false true := parallel.underlying_adj.mpr ⟨false, rfl⟩
    cases v <;> cases C.out
    exacts [.rfl, h'.reachable, h'.symm.reachable, .rfl]
  exact Set.eq_univ_of_forall fun v ↦
    (C.mem_supp_iff v).mpr ((ConnectedComponent.sound (h v)).trans C.out_eq)

-- Two terminals joined by parallel edges of costs 2 and 5: the cheapest join is the cheaper edge.
-- So the minimum over the dominant and the maximum weight of a packing are both 2.
open Classical in
example : let c : Bool → ℝ := fun e ↦ if e then 5 else 2
    IsLeast ((fun y ↦ ∑ e, c e * y e) '' dominant parallel univ) 2 ∧
      IsGreatest ((fun z ↦ ∑ S, z S) '' tCutPackings parallel univ c) 2 := by
  intro c
  obtain ⟨-, -, -, H⟩ := edmonds_johnson_tJoin_dominant parallel univ (by decide)
  obtain ⟨J, hJ, hmin, hdom, hpack⟩ := (H c (fun e ↦ by cases e <;> norm_num [c])).1
    fun C ↦ by simp [parallel_supp C]
  have hodd : Odd J.card := (mem_oddDegreeVertices_parallel J.val false).mp (by
    rw [show oddDegreeVertices _ = univ from hJ]; simp)
  have hsingle : IsTJoin parallel univ {false} := by
    change oddDegreeVertices _ = univ
    ext v
    rw [mem_oddDegreeVertices_parallel]
    simp
  have hle : ∑ e ∈ J, c e ≤ 2 := by simpa [c] using hmin.2 ⟨_, hsingle, rfl⟩
  have hcost : ∑ e ∈ J, c e = 2 := by
    refine hle.antisymm ?_
    obtain ⟨e, he⟩ := card_pos.mp hodd.pos
    have hc (e : Bool) : 2 ≤ c e := by cases e <;> norm_num [c]
    exact (hc e).trans (single_le_sum (fun e _ ↦ by linarith [hc e]) he)
  exact ⟨hcost ▸ hdom, hcost ▸ hpack⟩

end MathlibExtTest.Combinatorics.Optimization.TJoinDominantIntegrality
