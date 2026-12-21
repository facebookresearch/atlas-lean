/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CactusMinimumCuts
import MathlibExtTest.Combinatorics.Graph.WeightedCactus
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Loopless cactus minimum cuts and the loop counterexample

For the two parallel edges of a length-two cycle, the cut crosses both edges but is counted
only once. In contrast, adding a loop to a single bridge leaves the only bipartition and its
unit weight unchanged. Counting all edges on no cycle of length at least two would count two.
-/

open WeightedCactus MathlibExtTest.Combinatorics.GraphWeightedCactus Finset

private instance : twoParallel.Loopless := ⟨fun e v h ↦ by
  have hh : (0, 1) = (v, v) ∨ ((0, 1) : Fin 2 × Fin 2) = (v, v) := h
  fin_cases v <;> simp at hh⟩

-- With λ = 2, each of the two parallel edges has weight 1.
open Classical in
example : {S : Set (Fin 2) | S ⊂ twoParallel.vertexSet ∧ (0 : Fin 2) ∈ S ∧
    (∑ _e ∈ (twoParallel.edgeCut S).toFinite.toFinset, (1 : ℝ)) = 2}.ncard = 1 := by
  classical
  have cy (e : Fin 2) : IsCycleEdge twoParallel e :=
    ⟨mem_edgeSet_ofEnds _ e, Set.univ, twoParallel_isCycle_univ, trivial⟩
  have nod : ∀ e, ¬IsTreeEdge twoParallel e := fun e h ↦ h.2 (cy e)
  have pair : (univ.filter fun C : Finset (Fin 2) ↦ IsCycle twoParallel (C : Set (Fin 2))) =
      {univ} := by
    ext C
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; exact coe_injective (by simpa using twoParallel_eq_univ_of_isCycle h)
    · rintro rfl; simpa using twoParallel_isCycle_univ
  have h := minimum_cuts_of_loopless_cactus twoParallel.edgeSet.toFinite
    twoParallel.vertexSet.toFinite
    twoParallel_isCactus
    (show twoParallel.vertexSet.Nontrivial from ⟨0, trivial, 1, trivial, by decide⟩)
    0 (by trivial) (fun _ ↦ 1) (lam := 2) (by norm_num) (fun e he ↦ (nod e he).elim)
    (fun _ _ ↦ by norm_num)
  have hu : twoParallel.edgeSet.toFinite.toFinset = (univ : Finset (Fin 2)) := by
    ext e; simp [mem_edgeSet_ofEnds, twoParallel]
  have hpow : twoParallel.edgeSet.toFinite.toFinset.powerset =
      (univ : Finset (Finset (Fin 2))) := by
    rw [hu]; ext C; simp
  have count := h.2.2
  rw [hpow, pair] at count
  simpa only [filter_false_of_mem (fun e _ ↦ nod e), card_empty, sum_singleton,
    card_univ, Fintype.card_fin, Nat.choose_self, Nat.zero_add] using count

namespace CactusLoopCheck

-- Edge 0 joins the two vertices; edge 1 is a loop at vertex 0.
private def ends (e : Fin 2) : Fin 2 × Fin 2 := if e = 0 then (0, 1) else (0, 0)
private abbrev H := ofEnds ends

private theorem noCycle (C : Set (Fin 2)) : ¬ IsCycle H C := by
  rintro ⟨n, v, e, hv, he, hl, -⟩
  have hn := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at hn
  obtain rfl : n = 0 := by omega
  have impossible : ¬ ∃ v e : Fin 2 → Fin 2, Function.Injective v ∧ Function.Injective e ∧
      ∀ i, ends (e i) = (v i, v (i + 1)) ∨ ends (e i) = (v (i + 1), v i) := by decide
  exact impossible ⟨v, e, hv, he, hl⟩

private theorem cactus : IsCactus H := by
  refine ⟨⟨0, trivial⟩, ?_, fun _ C _ hC _ _ _ ↦ (noCycle C hC).elim⟩
  intro u _ v _
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨0, Or.inl rfl⟩
  · exact .single ⟨0, Or.inr rfl⟩
  · exact .refl

private theorem tree (e : Fin 2) : IsTreeEdge H e :=
  ⟨mem_edgeSet_ofEnds ends e, fun ⟨_, C, hc, _⟩ ↦ noCycle C hc⟩

-- The constant unit weight satisfies the two defining clauses of the lambda-weighting for λ = 1.
example : IsCactus H ∧ (0 : ℝ) < 1 ∧ ∃ w : H.edgeSet → ℝ,
    (∀ e, IsTreeEdge H e.val → w e = 1) ∧ (∀ e, IsCycleEdge H e.val → w e = 1 / 2) :=
  ⟨cactus, zero_lt_one, fun _ ↦ 1, fun _ _ ↦ rfl,
    fun _ h ↦ (h.2.elim fun C hC ↦ noCycle C hC.1).elim⟩

-- An unordered proper cut has a unique side containing vertex 0. Crossing edges are selected
-- from their endpoints, so a loop never crosses. Cardinality is weight for unit edge weights.
private def sides : Finset (Finset (Fin 2)) := univ.filter fun S ↦ 0 ∈ S ∧ S ≠ univ
private def boundary (S : Finset (Fin 2)) : Finset (Fin 2) :=
  univ.filter fun e ↦ ¬((ends e).1 ∈ S ↔ (ends e).2 ∈ S)
private def minima := sides.filter fun S ↦ ∀ T ∈ sides, (boundary S).card ≤ (boundary T).card

example (S : Finset (Fin 2)) : (boundary S : Set (Fin 2)) = H.edgeCut (S : Set (Fin 2)) := by
  ext e
  have link : H.IsLink e (ends e).1 (ends e).2 := Or.inl (Prod.eta _).symm
  rw [link.mem_edgeCut_iff]
  simp only [boundary, mem_coe, mem_filter, mem_univ, true_and]
  tauto

example : sides = {{0}} ∧ boundary {0} = {0} ∧ minima.card = 1 := by decide

open Classical in
example : minima.card ≠ ((univ : Finset (Fin 2)).filter (fun e ↦ IsTreeEdge H e)).card +
    ∑ C ∈ (univ.filter fun C : Finset (Fin 2) ↦ IsCycle H (C : Set (Fin 2))), C.card.choose 2 := by
  classical
  have ht : (univ.filter (fun e : Fin 2 ↦ IsTreeEdge H e)) = univ := by simp [tree]
  have hz : (univ.filter fun C : Finset (Fin 2) ↦ IsCycle H (C : Set (Fin 2))) = ∅ := by
    simp [noCycle]
  rw [ht, hz, sum_empty, Nat.add_zero]
  decide

end CactusLoopCheck

namespace CactusInfiniteLabels

open Graph

-- A finite loopless one-edge graph in which both ambient label types are infinite.
private abbrev B : Graph ℕ ℕ := Graph.banana 0 1 {17}
private instance : B.Loopless := ⟨by intro e v; simp [B]⟩
private lemma vfin : B.vertexSet.Finite := by simp [B]
private lemma efin : B.edgeSet.Finite := by simp [B]
private lemma noCycle (C : Set ℕ) : ¬ IsCycle B C := by
  rintro ⟨n, v, e, _, he, hl, -⟩
  have hx (i : Fin (n + 2)) : e i = 17 := by simpa [B] using (hl i).edge_mem
  have eq := he ((hx 0).trans (hx 1).symm)
  have hval := congrArg Fin.val eq
  simp at hval
private lemma bCactus : IsCactus B := by
  refine ⟨⟨0, by simp [B]⟩, ?_, fun _ C _ hC _ _ _ ↦ (noCycle C hC).elim⟩
  intro u hu v hv
  simp [B] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .refl
  · exact .single ⟨17, by simp [B]⟩
  · exact .single ⟨17, by simp [B]⟩
  · exact .refl
private lemma noCE (e : ℕ) : ¬ IsCycleEdge B e := fun ⟨_, C, hc, _⟩ ↦ noCycle C hc
open Classical in
example : IsLeast
    ((fun S : Set ℕ ↦ ∑ _e ∈ (efin.subset (B.edgeCut_subset_edgeSet (S := S))).toFinset,
      (1 : ℝ)) '' {S | S.Nonempty ∧ S ⊂ B.vertexSet}) 1 := by
  have nv : B.vertexSet.Nontrivial := ⟨0, by simp [B], 1, by simp [B], by decide⟩
  exact (minimum_cuts_of_loopless_cactus efin vfin bCactus nv 0 (by simp [B]) (fun _ ↦ 1)
    (lam := 1) (by norm_num) (fun _ _ ↦ rfl) (fun e h ↦ (noCE e h).elim)).1

end CactusInfiniteLabels
