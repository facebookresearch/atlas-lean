/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Graph.FiveColorTheorem

namespace MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedSteinerTreePlanarAcyclicInstance) :
    directedSteinerTreePlanarAcyclicDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedSteinerTreePlanarAcyclicFeasible i := by
  simp [directedSteinerTreePlanarAcyclicDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- The edges of the complete graph on six vertices. -/
private abbrev k6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The edge list `k6` gives the complete graph on six vertices. -/
private theorem k6_graph : Cslib.Complexity.Karp.edgeGraph 6 k6 = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complete graph on six vertices is not planar: by the five color theorem a planar graph
is 5-colorable, but six pairwise adjacent vertices need six colors. -/
private theorem k6_not_isPlanar : ¬ (Cslib.Complexity.Karp.edgeGraph 6 k6).IsPlanar := by
  rw [k6_graph]
  intro h
  obtain ⟨c⟩ := MetaMathlibExt.five_color_theorem _ h
  exact c.colorable.cliqueFree (show 5 < 6 by decide) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
/-- A single edge `0 - 1` is planar on any number of vertices. -/
private theorem edge_isPlanar (n : ℕ) : (Cslib.Complexity.Karp.edgeGraph n [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) (by simp)

/-- The two edges `0 - 1` and `2 - 3`, drawn at heights `0` and `1`, are planar. -/
private theorem twoEdges_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => ((k : ℝ), ((k / 2 : ℕ) : ℝ)))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) ?_
  refine List.pairwise_pair.mpr ?_
  rintro p ⟨⟨t, -, -, -, hy⟩, ⟨s, -, -, -, hy'⟩⟩
  norm_num at hy hy'
  linarith

/-- The path `0 - 1 - 2`, drawn on a line, is planar: its two segments meet only in `1`. -/
private theorem path_isPlanar : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsPlanar := by
  refine edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) ?_
  refine List.pairwise_pair.mpr ?_
  rintro p ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
  norm_num at hx hy hx' hy'
  have e : p = (((1 : ℕ) : ℝ), 0) := Prod.ext (by push_cast; linarith) hy
  subst e
  simp

/-- Arcs that all go from a smaller to a larger vertex form no cycle. -/
private theorem acyclic_of_increasing (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2) (v : ℕ) :
    ¬ Relation.TransGen (ArcRel A) v v := by
  intro hc
  have key : ∀ a b, Relation.TransGen (ArcRel A) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- The arc `0 → 1` with source `0`, the sink `1` and the bound `B`. -/
private abbrev arc (B : ℕ) : DirectedSteinerTreePlanarAcyclicInstance := (2, [(0, 1)], 0, [1], B)

/-- The path `0 → 1 → 2` with source `0`, the sink `2` and the bound `B`. -/
private abbrev line (B : ℕ) : DirectedSteinerTreePlanarAcyclicInstance :=
  (3, [(0, 1), (1, 2)], 0, [2], B)

/-- `arc 1` is well formed. -/
private theorem arc_wellFormed : WellFormed (arc 1) :=
  ⟨by decide, by decide, acyclic_of_increasing _ (by decide), edge_isPlanar 2, by decide,
    by decide, by decide, by decide⟩

/-- `line 1` is well formed. -/
private theorem line_wellFormed : WellFormed (line 1) :=
  ⟨by decide, by decide, acyclic_of_increasing _ (by decide), path_isPlanar, by decide,
    by decide, by decide, by decide⟩

/-- The arc itself reaches the sink. -/
private theorem arc_feasible : DirectedSteinerTreePlanarAcyclicFeasible (arc 1) :=
  ⟨[(0, 1)], List.Sublist.refl _, le_rfl, fun t ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    exact .single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1)] by simp)⟩

/-- Both arcs reach the sink `2` within the bound `2`. -/
example : DirectedSteinerTreePlanarAcyclicFeasible (line 2) :=
  ⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_rfl, fun t ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    exact .tail (.single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1), (1, 2)] by simp))
      (show ((1 : ℕ), (2 : ℕ)) ∈ [(0, 1), (1, 2)] by simp)⟩

/-- Reaching `2` from `0` needs the arc out of `0` and the arc into `2`: two arcs, over the
bound `1`. -/
private theorem line_infeasible : ¬ DirectedSteinerTreePlanarAcyclicFeasible (line 1) := by
  rintro ⟨A', hsub, hlen, hT⟩
  have h := hT 2 (by simp)
  obtain ⟨c, hc, -⟩ : ∃ c, ArcRel A' 0 c ∧ Relation.ReflTransGen (ArcRel A') c 2 := by
    rcases Relation.ReflTransGen.cases_head h with h | h
    · simp at h
    · exact h
  obtain ⟨b, -, hb⟩ : ∃ b, Relation.ReflTransGen (ArcRel A') 0 b ∧ ArcRel A' b 2 := by
    rcases Relation.ReflTransGen.cases_tail h with h | h
    · simp at h
    · exact h
  have hc' := hsub.subset hc
  have hb' := hsub.subset hb
  simp at hc' hb'
  subst hc' hb'
  have hsub2 : ({(0, 1), (1, 2)} : Finset (ℕ × ℕ)) ⊆ A'.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr hc
    · exact List.mem_toFinset.mpr hb
  have := (Finset.card_le_card hsub2).trans (List.toFinset_card_le A')
  change _ ≤ 1 at hlen
  simp at this
  omega

/-- The decision problem accepts the encoding of `arc 1`. -/
example : directedSteinerTreePlanarAcyclicDec (bitEncode (arc 1)) = true := by
  simp [directedSteinerTreePlanarAcyclicDec, bitDecode_bitEncode, arc_wellFormed, arc_feasible]

/-- It rejects the encoding of the well-formed instance `line 1`. -/
example : WellFormed (line 1) ∧ directedSteinerTreePlanarAcyclicDec (bitEncode (line 1)) = false :=
  ⟨line_wellFormed, by
    simp [directedSteinerTreePlanarAcyclicDec, bitDecode_bitEncode, line_infeasible]⟩

/-- Malformed: the cycle `0 → 1 → 0`. The arc `0 → 1` reaches the sink, so the feasibility
predicate alone accepts the instance. -/
example : DirectedSteinerTreePlanarAcyclicFeasible (2, [(0, 1), (1, 0)], 0, [1], 1) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 0, [1], 1) : DirectedSteinerTreePlanarAcyclicInstance) := by
  refine ⟨⟨[(0, 1)], by decide, le_rfl, fun t ht => ?_⟩, fun h => h.2.2.1 0
    (.tail (.single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1), (1, 0)] by simp))
      (show ((1 : ℕ), (0 : ℕ)) ∈ [(0, 1), (1, 0)] by simp))⟩
  simp only [List.mem_singleton] at ht
  subst ht
  exact .single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1)] by simp)

/-- Malformed: the complete graph on six vertices, its arcs from smaller to larger vertices, is
acyclic but not planar. The arc `0 → 1` reaches the sink, so the feasibility predicate alone
accepts the instance. -/
example : DirectedSteinerTreePlanarAcyclicFeasible (6, k6, 0, [1], 1) ∧
    ¬ WellFormed ((6, k6, 0, [1], 1) : DirectedSteinerTreePlanarAcyclicInstance) := by
  refine ⟨⟨[(0, 1)], by decide, le_rfl, fun t ht => ?_⟩, fun h => k6_not_isPlanar h.2.2.2.1⟩
  simp only [List.mem_singleton] at ht
  subst ht
  exact .single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1)] by simp)

/-- Malformed: the bound `B = 0` with the source as its own sink. No arc is needed, so the
feasibility predicate alone accepts the instance. -/
example : DirectedSteinerTreePlanarAcyclicFeasible (1, [], 0, [0], 0) ∧
    ¬ WellFormed ((1, [], 0, [0], 0) : DirectedSteinerTreePlanarAcyclicInstance) :=
  ⟨⟨[], List.Sublist.refl _, le_rfl, fun t ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    exact .refl⟩, fun h => absurd h.2.2.2.2.2.2.2 (by decide)⟩

/-- Malformed: the sink `1` listed twice. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, [1, 1], 1) : DirectedSteinerTreePlanarAcyclicInstance) :=
  fun h => absurd h.2.2.2.2.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedSteinerTreePlanarAcyclicDec [true] = false := by
  have h : bitDecode (α := DirectedSteinerTreePlanarAcyclicInstance) [true] = none := rfl
  simp [directedSteinerTreePlanarAcyclicDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic
