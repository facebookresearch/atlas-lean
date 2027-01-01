/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetK33FreeIndependentSetK33FreeMemNP

/-!
# Certificate tests for INDEPENDENT SET on K₃,₃-free graphs

The verifier that membership in NP provides accepts some bounded witness for two instances:

* the cycle on six vertices with bound three;
* the complete graph on five vertices with bound one, which has no subdivision of `K₃,₃`.

It rejects every bounded witness for five instances that each fail one condition:

* the cycle on six vertices has no independent set of four vertices;
* `K₃,₃` itself, which has an independent set of three vertices, contains a subdivision of `K₃,₃`;
* `K₃,₃` with a new vertex in the middle of one edge has the same independent set and contains a
  subdivision of `K₃,₃` in which one path has an inner vertex;
* the cycle on six vertices with bound zero has a bound that is not positive;
* the path on three vertices with one of its edges listed twice is not a simple edge list.

It also rejects every bounded witness for a bit string that is not the code of an instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetK33FreeIndependentSetK33FreeMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open IndependentSetK33Free
open TriangleFreeIndependentSet (Graph TriangleFreeIndependentSetInstance
  TriangleFreeIndependentSetFeasible)

/-- The cycle on six vertices with bound `K`. -/
private abbrev hexagon (K : ℕ) : TriangleFreeIndependentSetInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], K)

/-- The complete graph on five vertices with bound one. -/
private abbrev completeFive : TriangleFreeIndependentSetInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 3), (2, 4), (3, 0), (4, 1)], 1)

/-- The graph `K₃,₃` with bound three. -/
private abbrev utility : TriangleFreeIndependentSetInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 3)

/-- The graph `K₃,₃` with the edge from `0` to `3` replaced by a path through `6`. -/
private abbrev subdivided : TriangleFreeIndependentSetInstance :=
  (7, [(0, 6), (6, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 3)

/-- The path on three vertices with its first edge listed twice. -/
private abbrev repeatedEdge : TriangleFreeIndependentSetInstance := (3, [(0, 1), (1, 2), (0, 1)], 2)

private theorem graph_adj {i : TriangleFreeIndependentSetInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) := Iff.rfl

/-- Six different branch vertices do not fit into fewer than six vertices. -/
private theorem free_of_lt {i : TriangleFreeIndependentSetInstance} (hi : i.1 < 6) :
    ¬HasK33Subdivision (Graph i) := by
  rintro ⟨f, h, -⟩
  have := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- The second vertex of a walk between different vertices is its end or an inner vertex. -/
private theorem snd_mem {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hxy : x ≠ y) :
    p.snd = y ∨ p.snd ∈ p.support.tail.dropLast := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons h p =>
    cases p with
    | nil => exact .inl rfl
    | cons h' p =>
      refine .inr ?_
      simp [List.dropLast_cons_of_ne_nil p.support_ne_nil]

/-- The three paths at a branch vertex leave it along different edges, so a graph in which every
vertex has at most two neighbours contains no subdivision of `K₃,₃`. -/
private theorem hexagon_free (K : ℕ) : ¬HasK33Subdivision (Graph (hexagon K)) := by
  rintro ⟨f, hinj, P, -, hav, hd⟩
  have hab : ∀ j, f (.inl 0) ≠ f (.inr j) := fun j h => Sum.inl_ne_inr (hinj h)
  have adj : ∀ j, (Graph (hexagon K)).Adj (f (.inl 0)) (P 0 j).snd := fun j =>
    (P 0 j).adj_snd (SimpleGraph.Walk.not_nil_of_ne (hab j))
  have ne : ∀ j k, j ≠ k → (P 0 j).snd ≠ (P 0 k).snd := by
    intro j k hjk h
    rcases snd_mem (P 0 j) (hab j) with hj | hj <;> rcases snd_mem (P 0 k) (hab k) with hk | hk
    · exact hjk (Sum.inr_injective (hinj (hj.symm.trans (h.trans hk))))
    · exact hav 0 k _ hk (.inr j) (h.symm.trans hj)
    · exact hav 0 j _ hj (.inr k) (h.trans hk)
    · exact hd 0 j 0 k (by simp [hjk]) hj (h ▸ hk)
  have next : ∀ u v : Fin 6, (Graph (hexagon K)).Adj u v → v = u + 1 ∨ v = u + 5 := by
    simp only [graph_adj]
    decide
  have h₀₁ := ne 0 1 (by decide)
  have h₀₂ := ne 0 2 (by decide)
  have h₁₂ := ne 1 2 (by decide)
  rcases next _ _ (adj 0) with e₀ | e₀ <;> rcases next _ _ (adj 1) with e₁ | e₁ <;>
    rcases next _ _ (adj 2) with e₂ | e₂
  · exact h₀₁ (e₀.trans e₁.symm)
  · exact h₀₁ (e₀.trans e₁.symm)
  · exact h₀₂ (e₀.trans e₂.symm)
  · exact h₁₂ (e₁.trans e₂.symm)
  · exact h₁₂ (e₁.trans e₂.symm)
  · exact h₀₂ (e₀.trans e₂.symm)
  · exact h₀₁ (e₀.trans e₁.symm)
  · exact h₀₁ (e₀.trans e₁.symm)

private theorem utility_adj (i j : Fin 3) :
    (Graph utility).Adj (Fin.castAdd 3 i) (Fin.natAdd 3 j) := by
  simp only [utility, graph_adj]
  revert i j
  decide

/-- The nine edges of `K₃,₃` are the nine paths of a subdivision. -/
private theorem utility_subdivision : HasK33Subdivision (Graph utility) :=
  ⟨Sum.elim (Fin.castAdd 3) (Fin.natAdd 3), by decide, fun i j => (utility_adj i j).toWalk,
    fun i j => SimpleGraph.Walk.IsPath.of_adj _, fun i j => by simp,
    fun i j k l _ => by simp [SimpleGraph.InternallyDisjoint]⟩

/-- The branch vertices of the subdivision of `K₃,₃` in `subdivided`. -/
private abbrev branch : Fin 3 ⊕ Fin 3 → Fin 7 :=
  Sum.elim (fun i => ⟨i, by omega⟩) fun j => ⟨3 + j, by omega⟩

/-- An edge of `subdivided`, from the edge list. -/
private theorem subdivided_adj (u v : Fin 7) (h : u ≠ v ∧ ((u.val, v.val) ∈ subdivided.2.1 ∨
    (v.val, u.val) ∈ subdivided.2.1)) : (Graph subdivided).Adj u v := h

/-- The nine paths of the subdivision of `K₃,₃` in `subdivided`: eight edges, and the path from `0`
to `3` through `6`. -/
private def paths : ∀ i j : Fin 3, (Graph subdivided).Walk (branch (.inl i)) (branch (.inr j))
  | 0, 0 => .cons (subdivided_adj 0 6 (by decide)) (.cons (subdivided_adj 6 3 (by decide)) .nil)
  | 0, 1 => (subdivided_adj 0 4 (by decide)).toWalk
  | 0, 2 => (subdivided_adj 0 5 (by decide)).toWalk
  | 1, 0 => (subdivided_adj 1 3 (by decide)).toWalk
  | 1, 1 => (subdivided_adj 1 4 (by decide)).toWalk
  | 1, 2 => (subdivided_adj 1 5 (by decide)).toWalk
  | 2, 0 => (subdivided_adj 2 3 (by decide)).toWalk
  | 2, 1 => (subdivided_adj 2 4 (by decide)).toWalk
  | 2, 2 => (subdivided_adj 2 5 (by decide)).toWalk

/-- Only the path from `0` to `3` has an inner vertex, which is `6`. -/
private theorem inner_paths : ∀ i j : Fin 3, (paths i j).support.tail.dropLast =
    if (i, j) = (0, 0) then [(6 : Fin 7)] else [] := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem subdivided_subdivision : HasK33Subdivision (Graph subdivided) := by
  refine ⟨branch, by decide, paths, fun i j => ?_, fun i j v hv => ?_, fun i j k l hne v h h' => ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    fin_cases i <;> fin_cases j <;> decide
  · rw [inner_paths] at hv
    split_ifs at hv with h
    · obtain rfl := List.mem_singleton.1 hv
      decide
    · exact absurd hv List.not_mem_nil
  · rw [inner_paths] at h h'
    split_ifs at h h' with e e'
    · exact hne (e.trans e'.symm)
    all_goals simp_all

/-- The independent set `s` of an instance, checked on the edge list. -/
private theorem feasible {i : TriangleFreeIndependentSetInstance} (s : Finset (Fin i.1))
    (h : i.2.2 ≤ s.card ∧ ∀ u ∈ s, ∀ v ∈ s, (u.val, v.val) ∉ i.2.1) :
    TriangleFreeIndependentSetFeasible i :=
  ⟨s, h.1, fun u hu v hv _ e => e.2.elim (h.2 u hu v hv) (h.2 v hv u hu)⟩

/-- Among four vertices of the cycle on six vertices two are adjacent. -/
private theorem hexagon_infeasible : ¬TriangleFreeIndependentSetFeasible (hexagon 4) := by
  rintro ⟨s, hK, hs⟩
  have key : ∀ s : Finset (Fin 6), 4 ≤ s.card → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
      (u.val, v.val) ∈ (hexagon 4).2.1 := by decide
  obtain ⟨u, hu, v, hv, hne, h⟩ := key s hK
  exact hs hu hv hne ⟨hne, .inl h⟩

/-- The two yes-instances are accepted, and the five no-instances and a bit string that is not the
code of an instance are rejected. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ i ∈ [hexagon 3, completeFive], ∃ w, w.length ≤ p.eval (bitEncode i).length ∧
      R (bitEncode i, w) = true) ∧
    (∀ i ∈ [hexagon 4, utility, subdivided, hexagon 0, repeatedEdge], ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := independentSetK33Free_mem_NP
  refine ⟨p, R, hR, fun i hi => (h _).1 ?_, fun i hi w hlen => ?_, fun w hlen => ?_⟩
  · simp only [independentSetK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨⟨⟨by decide, by decide⟩, hexagon_free 3, by decide, by decide⟩,
        feasible {0, 2, 4} (by decide)⟩
    · exact ⟨⟨⟨by decide, by decide⟩, free_of_lt (by decide), by decide, by decide⟩,
        feasible {0} (by decide)⟩
  · rw [← Bool.not_eq_true]
    intro hw
    have ha := (h _).2 ⟨w, hlen, hw⟩
    simp only [independentSetK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hexagon_infeasible ha.2
    · exact ha.1.2.1 utility_subdivision
    · exact ha.1.2.1 subdivided_subdivision
    · exact absurd ha.1.2.2.1 (by decide)
    · exact absurd ha.1.1.1 (by decide)
  · rw [← Bool.not_eq_true]
    intro hw
    have ha := (h [true]).2 ⟨w, hlen, hw⟩
    have hn : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
    simp [independentSetK33FreeDec, hn] at ha

/-- The cycle on six vertices with bound four fails only the independent set. -/
example : WellFormed (hexagon 4) :=
  ⟨⟨by decide, by decide⟩, hexagon_free 4, by decide, by decide⟩

/-- `K₃,₃` with bound three fails only the condition on subdivisions. -/
example : (utility.2.1.Nodup ∧ ∀ e ∈ utility.2.1, e.1 < utility.1 ∧ e.2 < utility.1 ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ utility.2.1) ∧ 0 < utility.2.2 ∧ utility.2.2 ≤ utility.1 ∧
    TriangleFreeIndependentSetFeasible utility :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, feasible {0, 1, 2} (by decide)⟩

/-- `K₃,₃` with a new vertex on one edge and bound three fails only the condition on
subdivisions. -/
example : (subdivided.2.1.Nodup ∧ ∀ e ∈ subdivided.2.1, e.1 < subdivided.1 ∧
    e.2 < subdivided.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ subdivided.2.1) ∧ 0 < subdivided.2.2 ∧
    subdivided.2.2 ≤ subdivided.1 ∧ TriangleFreeIndependentSetFeasible subdivided :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, feasible {0, 1, 2} (by decide)⟩

/-- The cycle on six vertices with bound zero fails only the condition that the bound is
positive. -/
example : ((hexagon 0).2.1.Nodup ∧ ∀ e ∈ (hexagon 0).2.1, e.1 < (hexagon 0).1 ∧
    e.2 < (hexagon 0).1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ (hexagon 0).2.1) ∧
    ¬HasK33Subdivision (Graph (hexagon 0)) ∧ (hexagon 0).2.2 ≤ (hexagon 0).1 ∧
    TriangleFreeIndependentSetFeasible (hexagon 0) :=
  ⟨⟨by decide, by decide⟩, hexagon_free 0, by decide, feasible {0, 2, 4} (by decide)⟩

/-- The path with a repeated edge fails only the condition that no edge is listed twice. -/
example : (∀ e ∈ repeatedEdge.2.1, e.1 < repeatedEdge.1 ∧ e.2 < repeatedEdge.1 ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ repeatedEdge.2.1) ∧ ¬HasK33Subdivision (Graph repeatedEdge) ∧
    0 < repeatedEdge.2.2 ∧ repeatedEdge.2.2 ≤ repeatedEdge.1 ∧
    TriangleFreeIndependentSetFeasible repeatedEdge :=
  ⟨by decide, free_of_lt (by decide), by decide, by decide, feasible {0, 2} (by decide)⟩

end CSLibExtTest.Complexity.NPComplete.IndependentSetK33FreeIndependentSetK33FreeMemNP
