/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to minimum weight and/or graph solution with unit weights

`satDec_polyManyOneRed_minimumWeightAndOrGraphSolutionUnitWeights` composes the reduction from
SAT to vertex cover with a graph that has one or-vertex for each input edge. Choosing an endpoint
at each or-vertex costs one arc per edge. A shared and-vertex charges one further arc for each
distinct chosen endpoint. A guard gives every original vertex an incoming arc. The arc from the
root to the guard and one outgoing arc from the guard add two to the budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights

open MinimumWeightAndOrGraphSolution
  (MinimumWeightAndOrGraphSolutionInstance MinimumWeightAndOrGraphSolutionFeasible)
open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private def vertex (v : ℕ) : ℕ := v + 3

private def gate (n j : ℕ) : ℕ := n + 3 + j

private def ends (es : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := es.getD j (0, 0)

private def rootArcs (n m : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (List.range m).map (fun j => (0, gate n j))

private def guardArcs (n : ℕ) : List (ℕ × ℕ) :=
  (1, 2) :: (List.range n).map (fun v => (1, vertex v))

private def vertexArcs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun v => (vertex v, 2))

private def gateArcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range es.length).flatMap fun j =>
    [(gate n j, vertex (ends es j).1), (gate n j, vertex (ends es j).2)]

private def arcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rootArcs n es.length ++ guardArcs n ++ vertexArcs n ++ gateArcs n es

private def labels (n m : ℕ) : List Bool :=
  true :: false :: false :: (List.replicate n true ++ List.replicate m false)

private def graph (k n : ℕ) (es : List (ℕ × ℕ)) : MinimumWeightAndOrGraphSolutionInstance :=
  (n + 3 + es.length, 0, (arcs n es).map (fun e => (e.1, e.2, 1)), labels n es.length,
    2 + 2 * es.length + k)

private theorem arc_cases {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} :
    (x, y) ∈ arcs n es ↔
      (x = 0 ∧ (y = 1 ∨ ∃ j < es.length, y = gate n j)) ∨
      (x = 1 ∧ (y = 2 ∨ ∃ v < n, y = vertex v)) ∨
      (∃ v < n, x = vertex v ∧ y = 2) ∨
      (∃ j < es.length, x = gate n j ∧
        (y = vertex (ends es j).1 ∨ y = vertex (ends es j).2)) := by
  simp only [arcs, rootArcs, guardArcs, vertexArcs, gateArcs, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Prod.mk.injEq]
  grind

private theorem end_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {j : ℕ} (hj : j < es.length) :
    (ends es j).1 < (ends es j).2 ∧ (ends es j).2 < n := by
  unfold ends
  rw [List.getD_eq_getElem _ _ hj]
  exact he _ (List.getElem_mem hj)

private theorem arc_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ} (h : (x, y) ∈ arcs n es) :
    x < n + 3 + es.length ∧ y < n + 3 + es.length ∧ y ≠ 0 := by
  rcases arc_cases.mp h with ⟨rfl, rfl | ⟨j, hj, rfl⟩⟩ |
    ⟨rfl, rfl | ⟨v, hv, rfl⟩⟩ | ⟨v, hv, rfl, rfl⟩ |
    ⟨j, hj, rfl, rfl | rfl⟩
  all_goals try have := end_bounds he hj
  all_goals
    try simp only [vertex, gate]
    omega

private theorem arcs_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (arcs n es).Nodup := by
  have hr : (rootArcs n es.length).Nodup := by
    simp only [rootArcs, List.nodup_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨by simp [gate]; omega,
      List.nodup_range.map (fun _ _ h => by
        have := congrArg Prod.snd h
        simp [gate] at this
        omega)⟩
  have hg : (guardArcs n).Nodup := by
    simp only [guardArcs, List.nodup_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨by simp [vertex],
      (List.nodup_range).map
        (fun _ _ h => by have := congrArg Prod.snd h; simp [vertex] at this; omega)⟩
  have hv : (vertexArcs n).Nodup := by
    exact (List.nodup_range).map
      (fun _ _ h => by have := congrArg Prod.fst h; simp [vertex] at this; omega)
  have hd : (gateArcs n es).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      have hb := end_bounds he (List.mem_range.mp hj)
      simp [vertex, ne_of_lt hb.1]
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i _ j _ hij
      apply List.disjoint_left.mpr
      intro e hi hj
      have tail (i : ℕ) (he : e ∈
          [(gate n i, vertex (ends es i).1), (gate n i, vertex (ends es i).2)]) :
          e.1 = gate n i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
      have eq := (tail i hi).symm.trans (tail j hj)
      exact hij (by simpa [gate] using eq)
  have r (e : ℕ × ℕ) (h : e ∈ rootArcs n es.length) : e.1 = 0 := by
    simp only [rootArcs, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ <;> rfl
  have g (e : ℕ × ℕ) (h : e ∈ guardArcs n) : e.1 = 1 := by
    simp only [guardArcs, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ <;> rfl
  have v (e : ℕ × ℕ) (h : e ∈ vertexArcs n) : 3 ≤ e.1 ∧ e.1 < n + 3 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨by simp [vertex], by simpa [vertex] using List.mem_range.mp hi⟩
  have d (e : ℕ × ℕ) (h : e ∈ gateArcs n es) : n + 3 ≤ e.1 := by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [gate]
  simp only [arcs, List.append_assoc]
  refine List.nodup_append.mpr ⟨hr, List.nodup_append.mpr
    ⟨hg, List.nodup_append.mpr ⟨hv, hd, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb h
    subst b
    have := (v a ha).2
    have := d a hb
    omega
  · intro a ha b hb h
    subst b
    have := g a ha
    rcases List.mem_append.mp hb with hb | hb
    · have := (v a hb).1; omega
    · have := d a hb; omega
  · intro a ha b hb h
    subst b
    have := r a ha
    rcases List.mem_append.mp hb with hb | hb
    · have := g a hb; omega
    · rcases List.mem_append.mp hb with hb | hb
      · have := (v a hb).1; omega
      · have := d a hb; omega

private theorem graph_wf {k n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (graph k n es) := by
  have bounds : ∀ e ∈ arcs n es,
      e.1 < n + 3 + es.length ∧ e.2 < n + 3 + es.length ∧ e.2 ≠ 0 :=
    fun ⟨_, _⟩ h => arc_bounds he h
  refine ⟨⟨by simp [graph], ?_, ?_, ?_, ?_, by simp [graph, labels]; omega,
    by simp [graph]⟩, ?_⟩
  · intro a ha
    obtain ⟨e, hh, rfl⟩ := List.mem_map.mp ha
    exact ⟨(bounds e hh).1, (bounds e hh).2.1, Nat.zero_lt_one⟩
  · simpa [graph, List.map_map, Function.comp_def] using arcs_nodup he
  · let rank (v : ℕ) :=
      if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 4 else if v < n + 3 then 3 else 2
    have r0 : rank 0 = 0 := rfl
    have r1 : rank 1 = 1 := rfl
    have r2 : rank 2 = 4 := rfl
    have rv (v : ℕ) (hv : v < n) : rank (vertex v) = 3 := by
      have h0 : vertex v ≠ 0 := by simp [vertex]
      have h1 : vertex v ≠ 1 := by unfold vertex; omega
      have h2 : vertex v ≠ 2 := by unfold vertex; omega
      have h3 : vertex v < n + 3 := by simpa [vertex] using hv
      simp [rank, h0, h1, h2, h3]
    have rg (j : ℕ) : rank (gate n j) = 2 := by
      have h0 : gate n j ≠ 0 := by unfold gate; omega
      have h1 : gate n j ≠ 1 := by unfold gate; omega
      have h2 : gate n j ≠ 2 := by unfold gate; omega
      have h3 : ¬gate n j < n + 3 := by unfold gate; omega
      simp [rank, h0, h1, h2, h3]
    refine ⟨rank, ?_⟩
    intro a ha
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp ha
    change rank x < rank y
    rcases arc_cases.mp hxy with ⟨rfl, rfl | ⟨j, _, rfl⟩⟩ |
      ⟨rfl, rfl | ⟨v, hv, rfl⟩⟩ | ⟨v, hv, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl | rfl⟩
    · simp [r0, r1]
    · simp [r0, rg]
    · simp [r1, r2]
    · simp [r1, rv v hv]
    · simp [rv v hv, r2]
    · have h := end_bounds he hj
      simp [rg, rv _ (h.1.trans h.2)]
    · simp [rg, rv _ (end_bounds he hj).2]
  · intro y hy
    change (∀ a ∈ (arcs n es).map (fun e => (e.1, e.2, 1)), a.2.1 ≠ y) ↔ y = 0
    simp only [List.forall_mem_map]
    constructor
    · intro h
      by_contra hn
      have hit : ∃ x, (x, y) ∈ arcs n es := by
        by_cases h1 : y = 1
        · exact ⟨0, arc_cases.mpr (.inl ⟨rfl, .inl h1⟩)⟩
        by_cases h2 : y = 2
        · exact ⟨1, arc_cases.mpr (.inr (.inl ⟨rfl, .inl h2⟩))⟩
        by_cases h3 : y < n + 3
        · exact ⟨1, arc_cases.mpr (.inr (.inl ⟨rfl, .inr ⟨y - 3, by omega,
            by simp [vertex]; omega⟩⟩))⟩
        · exact ⟨0, arc_cases.mpr (.inl ⟨rfl, .inr ⟨y - (n + 3), by simp [graph] at hy; omega,
            by simp [gate]; omega⟩⟩)⟩
      obtain ⟨x, hh⟩ := hit
      exact h (x, y) hh rfl
    · rintro rfl e hm
      exact (bounds e hm).2.2
  · intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl

private theorem label_or {n m x : ℕ} (h : x = 1 ∨ x = 2 ∨ n + 3 ≤ x) :
    (labels n m).getD x false = false := by
  rcases h with rfl | rfl | h
  · rfl
  · rfl
  have hx : x = (x - 3) + 3 := by omega
  rw [hx]
  change (List.replicate n true ++ List.replicate m false).getD (x - 3) false = false
  have hi : (List.replicate n true).length ≤ x - 3 := by simp; omega
  rw [List.getD_append_right _ _ _ _ hi]
  simp

private theorem label_vertex {n m v : ℕ} (hv : v < n) :
    (labels n m).getD (vertex v) false = true := by
  change (List.replicate n true ++ List.replicate m false).getD v false = true
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hv)]
  simp

private structure Solution (k n : ℕ) (es : List (ℕ × ℕ)) (V : Finset ℕ) (F : Finset (ℕ × ℕ)) :
    Prop where
  root : 0 ∈ V
  bound : ∀ v ∈ V, v < n + 3 + es.length
  incident : ∀ e ∈ F, e ∈ arcs n es ∧ e.1 ∈ V ∧ e.2 ∈ V
  all : ∀ v ∈ V, (labels n es.length).getD v false = true →
      ∀ y, (v, y) ∈ arcs n es → (v, y) ∈ F
  one : ∀ v ∈ V, (labels n es.length).getD v false = false →
      (∃ y, (v, y) ∈ arcs n es) → ∃ y, (v, y) ∈ F
  budget : F.card ≤ 2 + 2 * es.length + k

private theorem arc_weight (k n : ℕ) (es : List (ℕ × ℕ)) (A : Finset ℕ)
    (h : ∀ j ∈ A, j < (arcs n es).length) :
    ∑ j ∈ A, ((graph k n es).2.2.1.getD j (0, 0, 0)).2.2 = A.card := by
  calc
    _ = ∑ _j ∈ A, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < (graph k n es).2.2.1.length := by simpa [graph] using h j hj
      rw [List.getD_eq_getElem _ _ hj']
      simp [graph]
    _ = A.card := by simp

private theorem feasible_iff {k n : ℕ} {es : List (ℕ × ℕ)} (hd : (arcs n es).Nodup) :
    MinimumWeightAndOrGraphSolutionFeasible (graph k n es) ↔
      ∃ V F, Solution k n es V F := by
  let L := arcs n es
  constructor
  · rintro ⟨V, A, hr, hb, hi, ha, ho, hc⟩
    have valid (j : ℕ) (hj : j ∈ A) : j < L.length := by
      simpa [graph] using (hi j hj).1
    let F := A.image (fun j => L.getD j (0, 0))
    have endpoints (j : ℕ) (hj : j ∈ A) : (L.getD j (0, 0)).1 ∈ V ∧
        (L.getD j (0, 0)).2 ∈ V := by
      obtain ⟨hj', h⟩ := hi j hj
      rw [List.getD_eq_getElem L _ (valid j hj)]
      simpa only [graph, List.getElem_map] using h
    refine ⟨V, F, hr, hb, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      refine ⟨?_, endpoints j hj⟩
      rw [List.getD_eq_getElem _ _ (valid j hj)]
      exact List.getElem_mem _
    · intro v hv hl y hm
      obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.mp hm
      have hj' : j < (graph k n es).2.2.1.length := by simpa [graph] using hj
      refine Finset.mem_image.mpr ⟨j, ha v hv hl j hj' ?_, ?_⟩
      · simpa [graph] using congrArg Prod.fst h
      · rwa [List.getD_eq_getElem _ _ hj]
    · intro v hv hl ⟨y, hm⟩
      have hout : ∃ a ∈ (graph k n es).2.2.1, a.1 = v :=
        ⟨(v, y, 1), List.mem_map.mpr ⟨(v, y), hm, rfl⟩, rfl⟩
      obtain ⟨j, hj, hj', hs⟩ := ho v hv hl hout
      have hvj : (L.getD j (0, 0)).1 = v := by
        rw [List.getD_eq_getElem L _ (valid j hj)]
        simpa only [graph, List.getElem_map] using hs
      refine ⟨(L.getD j (0, 0)).2, Finset.mem_image.mpr ⟨j, hj, ?_⟩⟩
      exact Prod.ext hvj rfl
    · rw [arc_weight _ _ _ _ valid] at hc
      exact Finset.card_image_le.trans hc
  · rintro ⟨V, F, sol⟩
    let A := F.image L.idxOf
    have valid (j : ℕ) (hj : j ∈ A) : j < L.length := by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      exact List.idxOf_lt_length_of_mem (sol.incident e he).1
    refine ⟨V, A, sol.root, sol.bound, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      have hi := sol.incident e he
      refine ⟨by simpa [graph] using List.idxOf_lt_length_of_mem hi.1, ?_⟩
      have hl : L.idxOf e < L.length := List.idxOf_lt_length_of_mem hi.1
      have hget : L[L.idxOf e] = e := List.getElem_idxOf hl
      simp only [graph, List.getElem_map]
      change L[L.idxOf e].1 ∈ V ∧ L[L.idxOf e].2 ∈ V
      rw [hget]
      exact hi.2
    · intro v hv hl j hj hs
      have hj' : j < L.length := by simpa [graph] using hj
      have hvj : L[j].1 = v := by simpa [graph, L] using hs
      have hp : L[j] ∈ F := by
        have hm : L[j] ∈ L := List.getElem_mem hj'
        rw [← hvj] at hl
        exact sol.all L[j].1 (hvj.symm ▸ hv) hl L[j].2 hm
      exact Finset.mem_image.mpr ⟨L[j], hp, hd.idxOf_getElem j hj'⟩
    · intro v hv hl ⟨a, ha, h⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy⟩ := sol.one v hv hl ⟨e.2, by simpa [← h] using he⟩
      have hm := (sol.incident (v, y) hy).1
      refine ⟨L.idxOf (v, y), Finset.mem_image.mpr ⟨_, hy, rfl⟩,
        by simpa [graph] using List.idxOf_lt_length_of_mem hm, ?_⟩
      have hl' : L.idxOf (v, y) < L.length := List.idxOf_lt_length_of_mem hm
      have hget : L[L.idxOf (v, y)] = (v, y) := List.getElem_idxOf hl'
      simp only [graph, List.getElem_map]
      change (L[L.idxOf (v, y)]).1 = v
      rw [hget]
    · rw [arc_weight _ _ _ _ valid]
      exact Finset.card_image_le.trans sol.budget

private def Covers (n : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < n) ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S

private def rootSet (n m : ℕ) : Finset (ℕ × ℕ) := (rootArcs n m).toFinset

private def paymentArcs (S : Finset ℕ) : Finset (ℕ × ℕ) := S.image (fun v => (vertex v, 2))

private def gateChoices (n m : ℕ) (pick : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).image (fun j => (gate n j, pick j))

private theorem root_card (n m : ℕ) : (rootSet n m).card = m + 1 := by
  have he : rootSet n m = insert (0, 1) ((Finset.range m).image (fun j => (0, gate n j))) := by
    ext x
    simp [rootSet, rootArcs]
  rw [he, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_range]
  · intro i j h
    have := congrArg Prod.snd h
    simp [gate] at this
    omega
  · simp [gate]; omega

private theorem pays_card (S : Finset ℕ) : (paymentArcs S).card = S.card := by
  apply Finset.card_image_of_injective
  intro i j h
  have := congrArg Prod.fst h
  simp [vertex] at this
  omega

private theorem picks_card (n m : ℕ) (pick : ℕ → ℕ) : (gateChoices n m pick).card = m := by
  rw [gateChoices, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have := congrArg Prod.fst h
  simp [gate] at this
  omega

private theorem required_card {n m y : ℕ} {S : Finset ℕ} {pick : ℕ → ℕ}
    (hS : ∀ v ∈ S, v < n) :
    ((rootSet n m ∪ gateChoices n m pick) ∪ (insert (1, y) (paymentArcs S))).card =
      2 + 2 * m + S.card := by
  have hr : ∀ e ∈ rootSet n m, (e : ℕ × ℕ).1 = 0 := by
    intro e h
    simp [rootSet, rootArcs] at h
    grind
  have hg : ∀ e ∈ gateChoices n m pick, n + 3 ≤ (e : ℕ × ℕ).1 := by
    intro e h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    simp [gate]
  have hv : ∀ e ∈ paymentArcs S, 3 ≤ (e : ℕ × ℕ).1 ∧ e.1 < n + 3 := by
    intro e h
    obtain ⟨v, hm, rfl⟩ := Finset.mem_image.mp h
    exact ⟨by simp [vertex], by simpa [vertex] using hS v hm⟩
  have h1 : Disjoint (rootSet n m) (gateChoices n m pick) := by
    rw [Finset.disjoint_left]
    intro e h h'
    have := hr e h
    have := hg e h'
    omega
  have h2 : Disjoint (rootSet n m ∪ gateChoices n m pick) (insert (1, y) (paymentArcs S)) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · have := hr _ ha; simp at this
    · have := hr _ ha; have := (hv _ hb).1; omega
    · have := hg _ ha; simp at this
    · have := hg _ ha; have := (hv _ hb).2; omega
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_insert_of_notMem (fun h => by have := (hv _ h).1; simp at this),
    root_card, picks_card, pays_card]
  omega

private theorem cover_iff_feasible {k n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (∃ S, Covers n es S ∧ S.card ≤ k) ↔
      MinimumWeightAndOrGraphSolutionFeasible (graph k n es) := by
  rw [feasible_iff (arcs_nodup he)]
  classical
  constructor
  · rintro ⟨S, ⟨hS, hcover⟩, hk⟩
    let pick (j : ℕ) := vertex (if (ends es j).1 ∈ S then (ends es j).1 else (ends es j).2)
    have chosen (j : ℕ) (hj : j < es.length) :
        ∃ v ∈ S, pick j = vertex v ∧ (v = (ends es j).1 ∨ v = (ends es j).2) := by
      have hm : ends es j ∈ es := by
        rw [ends, List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      by_cases hc : (ends es j).1 ∈ S
      · exact ⟨_, hc, by simp [pick, hc], .inl rfl⟩
      · exact ⟨_, (hcover _ hm).resolve_left hc, by simp [pick, hc], .inr rfl⟩
    let F := (rootSet n es.length ∪ gateChoices n es.length pick) ∪ insert (1, 2) (paymentArcs S)
    let V := insert 0 (F.image Prod.snd ∪ F.image Prod.fst)
    have sub : ∀ e ∈ F, e ∈ arcs n es := by
      intro e hm
      rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · have hr := List.mem_toFinset.mp hm
          simp [arcs, hr]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          have hj' := Finset.mem_range.mp hj
          obtain ⟨v, _, hp, hv⟩ := chosen j hj'
          exact arc_cases.mpr (.inr (.inr (.inr ⟨j, hj', rfl,
            hv.imp (fun h => hp.trans (congrArg vertex h))
              (fun h => hp.trans (congrArg vertex h))⟩)))
      · rcases Finset.mem_insert.mp hm with rfl | hm
        · exact arc_cases.mpr (.inr (.inl ⟨rfl, .inl rfl⟩))
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          exact arc_cases.mpr (.inr (.inr (.inl ⟨v, hS v hv, rfl, rfl⟩)))
    have vertex_mem (v : ℕ) (hv : v < n) (hm : vertex v ∈ V) : v ∈ S := by
      simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hm
      rcases hm with hz | ⟨e, hF, h⟩ | ⟨e, hF, h⟩
      · simp [vertex] at hz
      all_goals
        rcases Finset.mem_union.mp hF with hF | hF
        · rcases Finset.mem_union.mp hF with hF | hF
          · simp only [rootSet, List.mem_toFinset, rootArcs, List.mem_cons, List.mem_map] at hF
            rcases hF with rfl | ⟨j, _, rfl⟩ <;> simp only [vertex, gate] at h <;> omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hF
            obtain ⟨w, hw, hp, _⟩ := chosen j (Finset.mem_range.mp hj)
            first
            | rw [hp] at h
              have : w = v := by simpa [vertex] using h
              rwa [← this]
            | simp [vertex, gate] at h
              omega
        · rcases Finset.mem_insert.mp hF with rfl | hF
          · simp [vertex] at h
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hF
            first
            | exact (Nat.add_right_cancel h : w = v) ▸ hw
            | simp [vertex] at h
    refine ⟨V, F, by simp [V], ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with rfl | ⟨⟨x, y⟩, hh, rfl⟩ | ⟨⟨x, y⟩, hh, rfl⟩
      · omega
      · exact (arc_bounds he (sub _ hh)).2.1
      · exact (arc_bounds he (sub _ hh)).1
    · intro e hm
      exact ⟨sub e hm, by simp [V, Finset.mem_image_of_mem Prod.fst hm],
        by simp [V, Finset.mem_image_of_mem Prod.snd hm]⟩
    · intro x hx hl y harc
      rcases arc_cases.mp harc with ⟨rfl, hy⟩ | ⟨rfl, _⟩ |
        ⟨v, hv, rfl, rfl⟩ | ⟨j, hj, rfl, _⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        simpa [rootSet, rootArcs, eq_comm (a := y)] using hy
      · contradiction
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (vertex_mem v hv hx)))
      · rw [label_or (.inr (.inr (by simp [gate])))] at hl
        contradiction
    · intro x _ hl ⟨y, harc⟩
      rcases arc_cases.mp harc with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨v, hv, rfl, _⟩ | ⟨j, hj, rfl, _⟩
      · contradiction
      · exact ⟨2, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
      · rw [label_vertex hv] at hl
        contradiction
      · exact ⟨pick j, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))⟩
    · exact (required_card hS).le.trans (by omega)
  · rintro ⟨V, F, sol⟩
    have root_in : rootSet n es.length ⊆ F := by
      intro e he'
      have hm := List.mem_toFinset.mp he'
      rcases e with ⟨x, y⟩
      have hx : x = 0 := by simp [rootArcs] at hm; grind
      subst x
      exact sol.all 0 sol.root rfl y (by simp [arcs, hm])
    have g0 : (0, 1) ∈ F := root_in (by simp [rootSet, rootArcs])
    have hgate (j : ℕ) (hj : j < es.length) : ∃ y, (gate n j, y) ∈ F := by
      have hroot : (0, gate n j) ∈ F := root_in (by
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
      exact sol.one _ (sol.incident _ hroot).2.2 (label_or (.inr (.inr (by simp [gate]))))
        ⟨vertex (ends es j).1, arc_cases.mpr (.inr (.inr (.inr ⟨j, hj, rfl, .inl rfl⟩)))⟩
    obtain ⟨y, hy⟩ := sol.one 1 (sol.incident _ g0).2.2 rfl
      ⟨2, arc_cases.mpr (.inr (.inl ⟨rfl, .inl rfl⟩))⟩
    let pick (j : ℕ) := if h : j < es.length then (hgate j h).choose else 0
    have hpick (j : ℕ) (hj : j < es.length) : (gate n j, pick j) ∈ F := by
      simpa only [pick, dite_eq_left hj] using (hgate j hj).choose_spec
    let S := (Finset.range n).filter fun v => (vertex v, 2) ∈ F
    have hS (v : ℕ) (hv : v ∈ S) : v < n :=
      Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have paid (j : ℕ) (hj : j < es.length) :
        (ends es j).1 ∈ S ∨ (ends es j).2 ∈ S := by
      have hh := sol.incident _ (hpick j hj)
      rcases arc_cases.mp hh.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨v, hv, h, _⟩ |
        ⟨i, hi, h, hy'⟩
      · change gate n j = 0 at h
        unfold gate at h
        omega
      · change gate n j = 1 at h
        unfold gate at h
        omega
      · change gate n j = vertex v at h
        unfold gate vertex at h
        omega
      have hij : i = j := by simp [gate] at h; omega
      subst i
      have hb := end_bounds he hj
      have hp (v : ℕ) (hv : v < n) (hyp : pick j = vertex v) : v ∈ S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr hv, sol.all _ (hyp ▸ hh.2.2) (label_vertex hv) _ ?_⟩
        exact arc_cases.mpr (.inr (.inr (.inl ⟨v, hv, rfl, rfl⟩)))
      exact hy'.imp (hp _ (hb.1.trans hb.2)) (hp _ hb.2)
    have sub : (rootSet n es.length ∪ gateChoices n es.length pick) ∪
        insert (1, y) (paymentArcs S) ⊆ F := by
      apply Finset.union_subset
      · apply Finset.union_subset root_in
        intro e hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact hpick j (Finset.mem_range.mp hj)
      · intro e hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hy
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
          exact (Finset.mem_filter.mp hv).2
    have hcard := Finset.card_le_card sub
    rw [required_card hS] at hcard
    refine ⟨S, ⟨hS, ?_⟩, by have := sol.budget; omega⟩
    intro e hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    simpa only [ends, List.getD_eq_getElem _ _ hj] using paid j hj

open Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat)

private def natLength (s : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG s.length 0 []))))

private theorem natLength_eq (s : List Bool) : natLength s = encodeNat s.length := by
  simp only [natLength, cliqueToDensest, decodeKG_encodeKG]
  change firstFrame (afterFrame (afterFrame (delimit (encodeNat 0) ++
    (delimit [] ++ (delimit (encodeNat s.length) ++ encodeNat (s.length.choose 2)))))) = _
  simp

private theorem polyNatLength : IsPolyTime (fun s : List Bool => encodeNat s.length) := by
  have scan_eq (s : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [false, false]) () s =
        encodeKG s.length 0 [] := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih, encodeKG, List.replicate_succ]
  have h := ((((polyScan (fun (_ : Unit) (_ : Bool) => ((), [true]))
    (fun _ => [false, false]) ()).comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp
      polyAfterFrame).comp polyFirstFrame
  convert h using 2 with s
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, scan_eq]
  exact (natLength_eq s).symm

/-! ### Polynomial-time arc emission -/

private noncomputable def reserve (p : Polynomial ℕ) (c u : List Bool) : List Bool :=
  List.replicate ((Polynomial.X * p).eval (delimit c ++ u).length) false

private noncomputable def tape (p : Polynomial ℕ) (c u out : List Bool) : List Bool :=
  delimit (reserve p c u) ++ (delimit u ++ (delimit c ++ out))

private def payloadAfter : ℕ → List Bool → List Bool
  | 0, s => firstFrame s
  | n + 1, s => payloadAfter n (afterFrame s)

private theorem polyPayloadAfter (n : ℕ) : IsPolyTime (payloadAfter n) := by
  induction n with
  | zero => exact polyFirstFrame
  | succ n ih => exact polyAfterFrame.comp ih

private noncomputable def emitStep (p : Polynomial ℕ) (emit : List Bool → ℕ → List Bool)
    (s : List Bool) : List Bool :=
  let u := (payloadAfter 1 s).tail
  let c := payloadAfter 2 s
  let t := tape p c u (emit c u.length ++ afterFrame (afterFrame (afterFrame s)))
  if (payloadAfter 1 s).isEmpty then s else if decide (t.length ≤ s.length) then t else s

private theorem polyTape (p : Polynomial ℕ) {c u out : List Bool → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u) (ho : IsPolyTime out) :
    IsPolyTime (fun s => tape p (c s) (u s) (out s)) :=
  polyPack ((polyPack hc hu).comp (polySize (Polynomial.X * p)))
    (polyPack hu (polyPack hc ho))

private theorem tape_step_le (p : Polynomial ℕ) (emit : List Bool → ℕ → List Bool)
    (bound : ∀ c u, (emit c u.length).length ≤ p.eval (delimit c ++ u).length)
    (b : Bool) (u c out : List Bool) :
    (tape p c u (emit c u.length ++ out)).length ≤ (tape p c (b :: u) out).length := by
  let z := (delimit c ++ u).length
  have hz : (delimit c ++ b :: u).length = z + 1 := by simp [z, Nat.add_assoc]
  have hp : (Polynomial.X * p).eval z + (emit c u.length).length ≤
      (Polynomial.X * p).eval (z + 1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Nat.add_mul, one_mul]
    have h := TM2Composition.eval_mono p (Nat.le_succ z)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) ((bound c u).trans h)
  have len (u out : List Bool) : (tape p c u out).length =
      2 * (Polynomial.X * p).eval (delimit c ++ u).length + 2 * u.length +
        2 * c.length + 3 + out.length := by
    simp only [tape, reserve, List.length_append, length_delimit, List.length_replicate]
    omega
  have ho : (emit c u.length ++ out).length = (emit c u.length).length + out.length :=
    List.length_append
  rw [len, len, hz, List.length_cons, ho]
  change 2 * (Polynomial.X * p).eval z + _ + _ + _ + _ ≤
    2 * (Polynomial.X * p).eval (z + 1) + _ + _ + _ + _
  omega

private theorem emit_run (p : Polynomial ℕ) (emit : List Bool → ℕ → List Bool)
    (bound : ∀ c u, (emit c u.length).length ≤ p.eval (delimit c ++ u).length)
    (c u out : List Bool) (t : ℕ) (ht : u.length ≤ t) :
    (afterFrame ∘ afterFrame ∘ afterFrame) ((emitStep p emit)^[t] (tape p c u out)) =
      (List.range u.length).flatMap (emit c) ++ out := by
  induction u generalizing t out with
  | nil =>
    have h : emitStep p emit (tape p c [] out) = tape p c [] out := by
      simp [emitStep, payloadAfter, tape]
    rw [Function.iterate_fixed h]
    simp [Function.comp_apply, tape]
  | cons b u ih =>
    have ht' : t ≠ 0 := by simp only [List.length_cons] at ht; omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht'
    have h := tape_step_le p emit bound b u c out
    have next : emitStep p emit (tape p c (b :: u) out) =
        tape p c u (emit c u.length ++ out) := by
      simp only [emitStep, payloadAfter, firstFrame_delimit, afterFrame_delimit,
        tape, List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      exact ite_eq_left (decide_eq_true h)
    rw [Function.iterate_succ_apply, next, ih _ _ (by simpa using ht)]
    simp [List.range_succ]

private theorem polyEmit {c u : List Bool → List Bool} {emit : List Bool → ℕ → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u)
    (he : IsPolyTime (fun w => emit (firstFrame w) (afterFrame w).length)) :
    IsPolyTime (fun x => (List.range (u x).length).flatMap (emit (c x))) := by
  obtain ⟨p, hp⟩ := he.length_bound
  have hout : IsPolyTime (afterFrame ∘ afterFrame ∘ afterFrame) :=
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ht := (polyPayloadAfter 1).comp polyTail
  have hrecord : IsPolyTime (fun s => emit (payloadAfter 2 s) (payloadAfter 1 s).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack (polyPayloadAfter 2) ht).comp he
  have hn := polyTape p (polyPayloadAfter 2) ht (polyAppend hrecord hout)
  have ident := Cslib.Complexity.isPolyTime_id (α := List Bool)
  have hs : IsPolyTime (emitStep p emit) :=
    polyIte ((polyPayloadAfter 1).comp polyIsEmpty) ident
      (polyIte ((polyPair ident hn).comp polyLengthLe) hn ident)
  have hi := hs.iterate 0 (by
    intro s
    simp only [emitStep, length_bitEncode_bits, decide_eq_true_eq]
    split_ifs <;> omega)
  convert (((polyTape p hc hu (polyConst [])).comp hi).comp hout) using 2 with x
  have hb (c u : List Bool) : (emit c u.length).length ≤ p.eval (delimit c ++ u).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit c ++ u)
  have hcap : (u x).length ≤ (bitEncode (tape p (c x) (u x) [])).length + 1 := by
    simp only [tape, List.length_append, length_bitEncode_bits, length_delimit]
    omega
  simpa only [Function.comp_apply, List.append_nil] using
    (emit_run p emit hb (c x) (u x) [] _ hcap).symm

private def vertexStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if b then (q, if q = 1 then [true] else []) else (if q = 0 then 1 else 2, [])

private def unaryVertices : List Bool → List Bool := scan vertexStep (fun _ => []) 0

private theorem unaryVertices_encodeKG (k n : ℕ) (bs : List Bool) :
    unaryVertices (encodeKG k n bs) = List.replicate n true := by
  have done (s : List Bool) : scan vertexStep (fun _ => []) 2 s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simpa [scan, vertexStep]
        using ih
  have second : ∀ n, scan vertexStep (fun _ => []) 1
      (List.replicate n true ++ false :: bs) = List.replicate n true := by
    intro n
    induction n with
    | zero => change scan vertexStep (fun _ => []) 2 bs = []; exact done _
    | succ n ih => simpa [List.replicate_succ, scan, vertexStep] using congrArg (true :: ·) ih
  unfold unaryVertices encodeKG
  induction k with
  | zero =>
    change scan vertexStep (fun _ => []) 1 (List.replicate n true ++ false :: bs) = _
    exact second _
  | succ k ih => simpa [List.replicate_succ, scan, vertexStep] using ih

private def arcCode (e : ℕ × ℕ) : List Bool :=
  delimit (bitEncode (e.1, e.2, (1 : ℕ)))

private theorem polyArcCode {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => arcCode (decodeNat (a x), decodeNat (b x))) := by
  have normal {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime (fun x => encodeNat (decodeNat (f x))) := by
    simpa using polyEncodeAdd hf (polyConst (encodeNat 0))
  have encodeArc (v w weight : ℕ) : bitEncode (v, w, weight) =
      delimit (encodeNat v) ++ (delimit (encodeNat w) ++ bitEncode weight) := rfl
  have h := (polyPack (normal ha) (polyPack (normal hb) (polyConst (bitEncode (1 : ℕ))))).comp
    polyDelimit
  simpa only [arcCode, encodeArc, Function.comp_def] using h

private def emitGate (c : List Bool) (j : ℕ) : List Bool :=
  let g := gate (decodeNat (firstFrame c)) j
  let e := frameAt (encodeNat j) (firstFrame (afterFrame c))
  arcCode (g, vertex (decodeNat (firstFrame e))) ++
    arcCode (g, vertex (decodeNat (afterFrame e)))

private theorem polyGate : IsPolyTime (fun s => emitGate (firstFrame s) (afterFrame s).length) := by
  have hj := polyAfterFrame.comp polyNatLength
  have hn := polyFirstFrame.comp polyFirstFrame
  have he := polyFrameAt hj ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hg := polyEncodeAdd (polyEncodeAdd hn (polyConst (encodeNat 3))) hj
  have hu := polyEncodeAdd (he.comp polyFirstFrame) (polyConst (encodeNat 3))
  have hv := polyEncodeAdd (he.comp polyAfterFrame) (polyConst (encodeNat 3))
  simpa only [Function.comp_apply, emitGate, decode_encodeNat, vertex, gate] using
    polyAppend (polyArcCode hg hu) (polyArcCode hg hv)

private def emitRoot (c : List Bool) (j : ℕ) : List Bool :=
  arcCode (0, gate (decodeNat (firstFrame c)) j)

private theorem polyRoot : IsPolyTime (fun s => emitRoot (firstFrame s) (afterFrame s).length) := by
  have h := polyEncodeAdd (polyEncodeAdd (polyFirstFrame.comp polyFirstFrame)
    (polyConst (encodeNat 3))) (polyAfterFrame.comp polyNatLength)
  simpa only [Function.comp_apply, emitRoot, decode_encodeNat, gate] using
    polyArcCode (polyConst (encodeNat 0)) h

private def emitGuard (_ : List Bool) (v : ℕ) : List Bool := arcCode (1, vertex v)

private def emitVertex (_ : List Bool) (v : ℕ) : List Bool := arcCode (vertex v, 2)

private theorem polyGuard :
    IsPolyTime (fun s => emitGuard (firstFrame s) (afterFrame s).length) := by
  have h := polyEncodeAdd (polyAfterFrame.comp polyNatLength) (polyConst (encodeNat 3))
  simpa only [Function.comp_apply, emitGuard, decode_encodeNat, vertex] using
    polyArcCode (polyConst (encodeNat 1)) h

private theorem polyVertex :
    IsPolyTime (fun s => emitVertex (firstFrame s) (afterFrame s).length) := by
  have h := polyEncodeAdd (polyAfterFrame.comp polyNatLength) (polyConst (encodeNat 3))
  simpa only [Function.comp_apply, emitVertex, decode_encodeNat, vertex] using
    polyArcCode h (polyConst (encodeNat 2))

private def edgeClock (c : List Bool) := frameMarks (firstFrame (afterFrame c))

private def arcOutput (c u : List Bool) : List Bool :=
  arcCode (0, 1) ++ ((List.range (edgeClock c).length).flatMap (emitRoot c) ++
  (arcCode (1, 2) ++ ((List.range u.length).flatMap (emitGuard c) ++
  ((List.range u.length).flatMap (emitVertex c) ++
    (List.range (edgeClock c).length).flatMap (emitGate c)))))

private theorem polyArcs {c u : List Bool → List Bool} (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime (fun x => arcOutput (c x) (u x)) := by
  have hm : IsPolyTime (fun x => edgeClock (c x)) :=
    ((hc.comp polyAfterFrame).comp polyFirstFrame).comp (polyScan marksStep (fun _ => []) false)
  exact polyAppend (polyConst _) (polyAppend (polyEmit hc hm polyRoot) (polyAppend (polyConst _)
    (polyAppend (polyEmit hc hu polyGuard) (polyAppend (polyEmit hc hu polyVertex)
      (polyEmit hc hm polyGate)))))

private theorem labels_encode (n m : ℕ) :
    bitEncode (labels n m) = bitEncode [true, false, false] ++
      (List.replicate n (delimit [true])).flatten ++
      (List.replicate m (delimit [false])).flatten := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, labels, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, List.append_nil, List.append_assoc]
  simp only [List.flatMap_def, List.map_replicate]
  rfl

private theorem polyLabelRun (b : Bool) :
    IsPolyTime (fun s : List Bool => (List.replicate s.length (delimit [b])).flatten) := by
  have h := polyScan (fun (_ : Unit) (_ : Bool) => ((), delimit [b])) (fun _ => []) ()
  convert h using 2 with s
  induction s with
  | nil => rfl
  | cons a s ih => simp [scan, List.replicate_succ, ih]

private def serialize (c u : List Bool) : List Bool :=
  let m := (edgeClock c).length
  let n := u.length
  let k := decodeNat (payloadAfter 2 c)
  delimit (encodeNat (n + 3 + m)) ++ (delimit (encodeNat 0) ++ (delimit (arcOutput c u) ++
    (delimit (bitEncode (labels n m)) ++ encodeNat (2 + 2 * m + k))))

private theorem polySerialize {c u : List Bool → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime (fun x => serialize (c x) (u x)) := by
  have hm : IsPolyTime (fun x => edgeClock (c x)) :=
    ((hc.comp polyAfterFrame).comp polyFirstFrame).comp (polyScan marksStep (fun _ => []) false)
  have hk := hc.comp (polyPayloadAfter 2)
  have hn := hu.comp polyNatLength
  have hm' := hm.comp polyNatLength
  have hcount := polyEncodeAdd (polyEncodeAdd hn (polyConst (encodeNat 3))) hm'
  have htwice := polyEncodeAdd hm' hm'
  have hbudget := polyEncodeAdd (polyEncodeAdd (polyConst (encodeNat 2)) htwice) hk
  have hlabel := polyAppend (polyAppend (polyConst (bitEncode [true, false, false]))
    (hu.comp (polyLabelRun true))) (hm.comp (polyLabelRun false))
  simpa only [Function.comp_apply, serialize, decode_encodeNat, ← Nat.two_mul, labels_encode] using
    polyPack hcount (polyPack (polyConst (encodeNat 0))
      (polyPack (polyArcs hc hu) (polyPack hlabel hbudget)))

private def convert (x : List Bool) : List Bool :=
  let c := cliqueToDensest x
  if c.isEmpty || decide (decodeNat (firstFrame c) < decodeNat (payloadAfter 2 c)) then []
  else serialize c (unaryVertices x)

private theorem polyConvert : IsPolyTime convert := by
  have sizeField := isPolyTime_cliqueToDensest.comp polyFirstFrame
  have budgetField := isPolyTime_cliqueToDensest.comp (polyPayloadAfter 2)
  apply polyIte (IsPolyTime.combine Bool.or (isPolyTime_cliqueToDensest.comp polyIsEmpty)
    (polyNatLt sizeField budgetField)) (polyConst [])
  exact polySerialize isPolyTime_cliqueToDensest (polyScan vertexStep (fun _ => []) 0)

private theorem arcOutput_encode (n k t : ℕ) (es : List (ℕ × ℕ))
    (u : List Bool) (hu : u.length = n) :
    arcOutput (bitEncode (n, es, k, t)) u =
      bitEncode ((arcs n es).map fun e => (e.1, e.2, (1 : ℕ))) := by
  let c := bitEncode (n, es, k, t)
  have hc : c = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat t)) := rfl
  have hm : (edgeClock c).length = es.length := by
    have h : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
    simp only [edgeClock, hc, afterFrame_delimit, firstFrame_delimit, h, frameMarks_frames,
      List.length_replicate, List.length_map]
  have hroot (j : ℕ) : emitRoot c j = arcCode (0, gate n j) := by
    simp [emitRoot, hc, decode_encodeNat]
  have hgate (j : ℕ) (hj : j ∈ List.range es.length) :
      emitGate c j = arcCode (gate n j, vertex (ends es j).1) ++
        arcCode (gate n j, vertex (ends es j).2) := by
    have hb := List.mem_range.mp hj
    have hf := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat j)
      (by simpa only [decode_encodeNat] using hb)
    have hp := decode_pair_fields hf
    simp only [decode_encodeNat] at hp
    change some (decodeNat _) = _ ∧ some (decodeNat _) = _ at hp
    simp only [Option.some.injEq] at hp
    simp only [emitGate, hc, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      ends, List.getD_eq_getElem _ _ hb, hp.1, hp.2]
    rfl
  change arcOutput c u = _
  simp only [arcOutput, hm, hu]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  change _ = (arcs n es).flatMap arcCode
  simp only [arcs, rootArcs, guardArcs, vertexArcs, gateArcs, List.flatMap_append,
    List.flatMap_cons, List.flatMap_map, List.flatMap_assoc, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  have hg : emitGuard c = (fun v => arcCode (1, vertex v)) := rfl
  have hv : emitVertex c = (fun v => arcCode (vertex v, 2)) := rfl
  rw [hg, hv, List.flatMap_congr (fun j _ => hroot j), List.flatMap_congr hgate]

private theorem serialize_encode (n k t : ℕ) (es : List (ℕ × ℕ))
    (u : List Bool) (hu : u.length = n) :
    serialize (bitEncode (n, es, k, t)) u = bitEncode (graph k n es) := by
  let c := bitEncode (n, es, k, t)
  have hc : c = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat t)) := rfl
  have hm : (edgeClock c).length = es.length := by
    have h : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
    simp only [edgeClock, hc, afterFrame_delimit, firstFrame_delimit, h, frameMarks_frames,
      List.length_replicate, List.length_map]
  change serialize c u = _
  have hk : decodeNat (payloadAfter 2 c) = k := by
    simp [payloadAfter, hc, decode_encodeNat]
  unfold serialize
  dsimp only
  rw [hm, hu, hk, arcOutput_encode n k t es u hu]
  rfl

private theorem marked_iff {n : ℕ} {bs : List Bool} (hl : bs.length = (pairs n).length)
    {e : ℕ × ℕ} :
    e ∈ edgesOfBits n bs ↔
      ∃ (j : ℕ) (hj : j < (pairs n).length), (pairs n)[j] = e ∧ bs.getD j false = true := by
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hm, hb⟩
    cases b
    · simp at hb
    · have hae : a = e := by simpa using hb
      obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp hm
      have hq : j < (pairs n).length := by simpa [hl] using hj
      rw [List.getElem_zip, Prod.mk.injEq] at hj'
      exact ⟨j, hq, hj'.1.trans hae, (List.getD_eq_getElem _ _ (by omega)).trans hj'.2⟩
  · rintro ⟨j, hj, rfl, hb⟩
    refine ⟨((pairs n)[j], true), List.mem_iff_getElem.mpr ⟨j, by simpa [hl] using hj, ?_⟩, rfl⟩
    rw [List.getElem_zip]
    rw [List.getD_eq_getElem _ _ (by omega)] at hb
    simp [hb]

private theorem cover_dec_iff {n k : ℕ} {bs : List Bool} (hl : bs.length = (pairs n).length)
    (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bs) = true ↔
      ∃ S, Covers n (edgesOfBits n bs) S ∧ S.card ≤ k := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
  constructor
  · rintro ⟨s, hcard, hc⟩
    let S := s.image Fin.val
    have hs : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S := by
      intro i
      simp [S, Fin.val_inj]
    refine ⟨S, ⟨?_, ?_⟩, Finset.card_image_le.trans hcard.le⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact i.isLt
    · intro e he
      obtain ⟨j, hj, rfl, hb⟩ := (marked_iff hl).mp he
      exact (isVertexCover_toGraph_iff hl hs).mp hc j hj hb
  · rintro ⟨S, ⟨hs, hc⟩, hcard⟩
    let f : {v // v ∈ S} ↪ Fin n :=
      ⟨fun v => ⟨v.1, hs v.1 v.2⟩, fun _ _ h => Subtype.ext (Fin.val_eq_of_eq h)⟩
    let s := S.attach.map f
    have hsize : s.card ≤ k := by simpa [s] using hcard
    have hmem (i : Fin n) : i ∈ s ↔ i.val ∈ S := by
      constructor
      · intro hi
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hi
        exact (Fin.val_eq_of_eq hv) ▸ v.2
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    have hcov : (toGraph n bs).IsVertexCover (s : Set (Fin n)) :=
      (isVertexCover_toGraph_iff hl hmem).mpr fun j hj hb =>
        hc _ ((marked_iff hl).mpr ⟨j, hj, rfl, hb⟩)
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hsize (by simpa using hk)
    exact ⟨t, ht, fun _ _ ha => (hcov ha).imp (@hst _) (@hst _)⟩

private theorem convert_encode {k n : ℕ} {bs : List Bool} (hl : bs.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bs) =
      minimumWeightAndOrGraphSolutionUnitWeightsDec (convert (encodeKG k n bs)) := by
  let es := edgesOfBits n bs
  have hc : cliqueToDensest (encodeKG k n bs) = bitEncode (n, es, k, k.choose 2) := by
    simp [cliqueToDensest, hl, es]
  have hfields : decodeNat (firstFrame (bitEncode (n, es, k, k.choose 2))) = n ∧
      decodeNat (payloadAfter 2 (bitEncode (n, es, k, k.choose 2))) = k := by
    change decodeNat (firstFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = n ∧
      decodeNat (payloadAfter 2 (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = k
    simp [payloadAfter, decode_encodeNat]
  have hne : (bitEncode (n, es, k, k.choose 2)).isEmpty = false := by
    change (delimit (encodeNat n) ++ _).isEmpty = false
    cases encodeNat n <;> rfl
  simp only [convert, hc, hne, Bool.false_or, hfields.1, hfields.2,
    decide_eq_true_eq]
  split
  · rename_i h
    have hfalse : minimumWeightAndOrGraphSolutionUnitWeightsDec [] = false := rfl
    rw [hfalse]
    apply Bool.eq_false_iff.mpr
    intro hyes
    obtain ⟨_, s, hs, _⟩ := kgDec_encodeKG_eq_true.mp hyes
    have hcard := Finset.card_le_univ s
    simp only [Fintype.card_fin] at hcard
    omega
  · rename_i h
    have he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := by
      intro e hm
      obtain ⟨j, hj, rfl, _⟩ := (marked_iff hl).mp hm
      exact mem_pairs.mp (List.getElem_mem hj)
    rw [serialize_encode n k _ es _ (by simp [unaryVertices_encodeKG]),
      Bool.eq_iff_iff, cover_dec_iff hl (Nat.le_of_not_gt h)]
    simp only [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode,
      decide_eq_true_eq, graph_wf he, true_and]
    exact cover_iff_feasible he

private theorem convert_correct (x : List Bool) :
    vertexCoverDec x = minimumWeightAndOrGraphSolutionUnitWeightsDec (convert x) := by
  by_cases hv : ∃ k n bs, decodeKG x = some (k, n, bs) ∧ bs.length = (pairs n).length
  · obtain ⟨k, n, bs, he, hl⟩ := hv
    rw [decodeKG_eq_some_iff.mp he]
    exact convert_encode hl
  have hc : cliqueToDensest x = [] := by
    unfold cliqueToDensest
    split
    · rename_i k n bs he
      exact ite_eq_right (fun hl => hv ⟨k, n, bs, he, hl⟩)
    · rfl
  have hno : minimumWeightAndOrGraphSolutionUnitWeightsDec [] = false := rfl
  have hout : convert x = [] := by simp [convert, hc]
  rw [hout, hno]
  apply Bool.eq_false_iff.mpr
  intro hyes
  classical
  obtain ⟨k, n, bs, rfl, hl, _⟩ := of_decide_eq_true hyes
  exact hv ⟨k, n, bs, decodeKG_encodeKG k n bs, hl⟩

/-- **SAT reduces to MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. Dantas da Silva, F. Protti and U. dos Santos Souza,
Revisiting the complexity of And/Or graph solution, J. Comput. System Sci. 79 (2013), 1156-1163,
doi:10.1016/j.jcss.2013.04.001, Section 2, Theorem 1 and its proof (pp. 6-7 of the author version,
arXiv:1203.3249): with every edge of weight one, a reduction from VERTEX COVER under which a graph
with $m$ edges has a vertex cover of size at most $k$ if and only if the constructed and/or graph
has a solution subgraph of weight at most $2m + k$. -/
public theorem satDec_polyManyOneRed_minimumWeightAndOrGraphSolutionUnitWeights :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumWeightAndOrGraphSolutionUnitWeightsDec
    := by
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convert, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights
