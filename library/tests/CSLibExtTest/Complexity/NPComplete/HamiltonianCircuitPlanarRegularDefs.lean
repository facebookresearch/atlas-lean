/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (k : ℕ) (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode i) = true ↔
      WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Two disjoint triangles, on `0, 1, 2` and on `3, 4, 5`. -/
private abbrev twoTriangles : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])

/-- The straight-line drawing of `triangle` used below. -/
private def trianglePoint : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)

/-- In `trianglePoint`, edges at `0` meet other edges only at shared ends. -/
private theorem triangle_segments_0 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 0 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({0, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 0) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 0, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [trianglePoint] at hp1 hp2 hq1 hq2
       simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       refine ⟨?_, ?_⟩ <;>
         first
         | exact Or.inl (Prod.ext (by linarith) (by linarith))
         | exact Or.inr (Prod.ext (by linarith) (by linarith)))

/-- In `trianglePoint`, edges at `1` meet other edges only at shared ends. -/
private theorem triangle_segments_1 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 1 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({1, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 1) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 1, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [trianglePoint] at hp1 hp2 hq1 hq2
       simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       refine ⟨?_, ?_⟩ <;>
         first
         | exact Or.inl (Prod.ext (by linarith) (by linarith))
         | exact Or.inr (Prod.ext (by linarith) (by linarith)))

/-- In `trianglePoint`, edges at `2` meet other edges only at shared ends. -/
private theorem triangle_segments_2 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 2 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({2, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 2) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 2, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [trianglePoint] at hp1 hp2 hq1 hq2
       simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       refine ⟨?_, ?_⟩ <;>
         first
         | exact Or.inl (Prod.ext (by linarith) (by linarith))
         | exact Or.inr (Prod.ext (by linarith) (by linarith)))

/-- `triangle` is planar: in `trianglePoint`, different edges meet only at shared ends. -/
private theorem triangle_planar : (Graph triangle).IsPlanar := by
  have hinj : Function.Injective trianglePoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [trianglePoint, Prod.ext_iff]
  refine Or.inr ⟨trianglePoint, hinj, fun v w h => hinj.ne ((Graph triangle).ne_of_adj h),
    ?_⟩
  intro v w x y hvw hxy hne
  fin_cases v
  · exact triangle_segments_0 w x y hvw hxy hne
  · exact triangle_segments_1 w x y hvw hxy hne
  · exact triangle_segments_2 w x y hvw hxy hne

/-- The straight-line drawing of `twoTriangles` used below. -/
private def twoTrianglesPoint : Fin 6 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | 3 => (10, 0)
  | 4 => (14, 0)
  | 5 => (10, 4)

/-- In `twoTrianglesPoint`, edges at `0` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_0 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 0 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({0, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 0) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 0, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In `twoTrianglesPoint`, edges at `1` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_1 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 1 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({1, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 1) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 1, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In `twoTrianglesPoint`, edges at `2` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_2 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 2 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({2, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 2) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 2, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In `twoTrianglesPoint`, edges at `3` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_3 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 3 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({3, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 3) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 3, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In `twoTrianglesPoint`, edges at `4` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_4 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 4 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({4, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 4) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 4, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In `twoTrianglesPoint`, edges at `5` meet other edges only at shared ends. -/
private theorem twoTriangles_segments_5 (w x y : Fin 6)
    (hvw : (Graph twoTriangles).Adj 5 w) (hxy : (Graph twoTriangles).Adj x y)
    (hne : ({5, w} : Set (Fin 6)) ≠ {x, y}) :
    SimpleGraph.Segment (twoTrianglesPoint 5) (twoTrianglesPoint w) ∩
      SimpleGraph.Segment (twoTrianglesPoint x) (twoTrianglesPoint y) ⊆
      ({twoTrianglesPoint 5, twoTrianglesPoint w} : Set (ℝ × ℝ)) ∩
        {twoTrianglesPoint x, twoTrianglesPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (exfalso; revert hvw hxy; simp [Graph, Cslib.Complexity.Karp.edgeGraph]; done)
    | (simp only [twoTrianglesPoint] at hp1 hp2 hq1 hq2
       simp only [twoTrianglesPoint, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- `twoTriangles` is planar: in `twoTrianglesPoint`, different edges meet only at shared ends. -/
private theorem twoTriangles_planar : (Graph twoTriangles).IsPlanar := by
  have hinj : Function.Injective twoTrianglesPoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [twoTrianglesPoint, Prod.ext_iff]
  refine Or.inr ⟨twoTrianglesPoint, hinj, fun v w h => hinj.ne ((Graph twoTriangles).ne_of_adj h),
    ?_⟩
  intro v w x y hvw hxy hne
  fin_cases v
  · exact twoTriangles_segments_0 w x y hvw hxy hne
  · exact twoTriangles_segments_1 w x y hvw hxy hne
  · exact twoTriangles_segments_2 w x y hvw hxy hne
  · exact twoTriangles_segments_3 w x y hvw hxy hne
  · exact twoTriangles_segments_4 w x y hvw hxy hne
  · exact twoTriangles_segments_5 w x y hvw hxy hne

open Classical in
/-- Every vertex of the triangle has the other two as neighbours. -/
private theorem triangle_regular : (Graph triangle).IsRegularOfDegree 2 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph triangle).neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [mem_neighborFinset]
    fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this]
  simp

open Classical in
/-- Every vertex of two disjoint triangles has the other two vertices of its triangle as
neighbours. -/
private theorem twoTriangles_regular : (Graph twoTriangles).IsRegularOfDegree 2 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph twoTriangles).neighborFinset v =
      Finset.univ.filter (fun w => w ≠ v ∧ ((w : ℕ) < 3 ↔ (v : ℕ) < 3)) := by
    ext w
    rw [mem_neighborFinset]
    fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this]
  fin_cases v <;> decide

/-- The triangle is well formed for `k = 2`: planar and `2`-regular. -/
private theorem triangle_wellFormed : WellFormed 2 triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_planar, triangle_regular⟩

/-- Two disjoint triangles are well formed for `k = 2`: planar and `2`-regular. -/
private theorem twoTriangles_wellFormed : WellFormed 2 twoTriangles :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, twoTriangles_planar,
    twoTriangles_regular⟩

/-- `triangle` is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts in the first triangle stays in it. -/
private theorem twoTriangles_walk_stays {u v : Fin 6} (p : (Graph twoTriangles).Walk u v) :
    (u : ℕ) < 3 → (v : ℕ) < 3 := by
  induction p with
  | nil => exact id
  | @cons a b _ h _ ih =>
    intro ha
    apply ih
    revert h ha
    fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Two disjoint triangles are not Hamiltonian: the graph is not connected. -/
private theorem twoTriangles_not_feasible : ¬ HamiltonianCycleUndirectedFeasible twoTriangles := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 0 3
  exact absurd (twoTriangles_walk_stays p (by decide)) (by decide)

open Classical in
/-- Vertex `0` of the triangle has degree two, not three. -/
private theorem triangle_not_cubic : ¬ (Graph triangle).IsRegularOfDegree 3 := by
  intro h
  have := h 0
  rw [triangle_regular 0] at this
  exact absurd this (by decide)

/-- The decision problem with `k = 2` accepts the encoding of the triangle. -/
example : hamiltonianCircuitPlanarRegularDec 2 (bitEncode triangle) = true := by
  simp [hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the encoding of two disjoint triangles, a well-formed planar `2`-regular graph
with no Hamiltonian cycle. -/
example : WellFormed 2 twoTriangles ∧
    hamiltonianCircuitPlanarRegularDec 2 (bitEncode twoTriangles) = false :=
  ⟨twoTriangles_wellFormed, by
    simp [hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode, twoTriangles_not_feasible]⟩

/-- With `k = 3` it rejects the triangle, which is Hamiltonian and planar but `2`-regular: only
the degree condition rejects it. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitPlanarRegularDec 3 (bitEncode triangle) = false := by
  have hw : ¬ WellFormed 3 triangle := fun h => triangle_not_cubic h.2.2
  exact ⟨triangle_feasible, by simp [hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has no vertex. -/
example : ¬ WellFormed 2 (0, []) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : hamiltonianCircuitPlanarRegularDec k [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitPlanarRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular
