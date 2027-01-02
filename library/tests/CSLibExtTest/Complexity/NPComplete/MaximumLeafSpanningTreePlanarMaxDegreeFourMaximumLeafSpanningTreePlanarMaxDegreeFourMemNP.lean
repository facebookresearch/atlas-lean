/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourMaximumLeafSpanningTreePlanarMaxDegreeFourMemNP
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4 belongs to NP: tests

The verifier that `maximumLeafSpanningTreePlanarMaxDegreeFour_mem_NP` provides is used on four
instances, in all of which the star at the vertex `0` is a spanning tree:

* the fan, a planar graph whose vertex `0` has degree 4, asking for four leaves, has a certificate;
* the fan asking for five leaves is well formed but has no such spanning tree;
* the complete graph on five vertices has degrees 4 and a spanning tree with four leaves, but it is
  not planar;
* the larger fan, whose vertex `0` has degree 5, has a spanning tree with five leaves, but it breaks
  the degree bound.

The verifier rejects every short certificate for the last three.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourMaximumLeafSpanningTreePlanarMaxDegreeFourMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible)
open Cslib.Complexity.Karp (edgeGraph)

-- The theorem, in the form stated for the problem.
example : maximumLeafSpanningTreePlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  maximumLeafSpanningTreePlanarMaxDegreeFour_mem_NP

/-- The fan: the vertex `0` joined to every vertex of the path `1, 2, 3, 4`. -/
private abbrev fan : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]

/-- The fan over the path `1, 2, 3, 4, 5`. -/
private abbrev largeFan : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]

/-- The complete graph on five vertices. -/
private abbrev complete : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private instance instDecidableRelAdjEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (edgeGraph n es).Adj := fun v w =>
  decidable_of_iff (v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es))
    (by simp [edgeGraph])

private theorem accepts_iff (i : MaximumLeafSpanningTreeInstance) :
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, bitDecode_bitEncode]

/-- The star at `0` is a spanning tree in which the other `m` vertices are leaves. -/
private theorem star_feasible {m K : ℕ} {es : List (ℕ × ℕ)}
    (h : ((List.range m).map fun k => (0, k + 1)).Sublist es) (hK : K ≤ m) :
    MaximumLeafSpanningTreeFeasible (m + 1, es, K) := by
  have hreach : ∀ v : Fin (m + 1),
      (edgeGraph (m + 1) ((List.range m).map fun k => (0, k + 1))).Reachable 0 v := by
    intro v
    refine Fin.cases (SimpleGraph.Reachable.refl _) (fun k => ?_) v
    exact SimpleGraph.Adj.reachable (by simp [edgeGraph, k.succ_ne_zero.symm])
  refine ⟨_, h, List.nodup_range.map fun a b hab => by simpa using hab, by simp,
    ⟨fun u v => (hreach u).symm.trans (hreach v)⟩, Finset.univ.erase 0, by simpa using hK,
    fun v hv => ?_⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.ne_of_mem_erase hv)
  refine ⟨(0, k + 1), ⟨by simp, Or.inr (by simp)⟩, ?_⟩
  rintro e ⟨he, hev⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  simp only [Fin.val_succ] at hev
  rcases hev with hev | hev
  · omega
  · rw [hev]

/-- A drawing of the fan: `0` at the origin, and the path on a vertical line. -/
private noncomputable def fanPoint (v : Fin 5) : ℝ × ℝ := if v = 0 then (0, 0) else (1, (v : ℕ))

private theorem fanPoint_ne_zero {k : Fin 5} (hk : k ≠ 0) : fanPoint k = (1, ((k : ℕ) : ℝ)) :=
  ite_eq_right hk

/-- The points of an edge of the fan: a spoke to `k`, or the part of the path from `k` to `l`. -/
private theorem fan_segment {v w : Fin 5} {p : ℝ × ℝ} (h : (edgeGraph 5 fan).Adj v w)
    (hp : p ∈ SimpleGraph.Segment (fanPoint v) (fanPoint w)) :
    (∃ k : Fin 5, k ≠ 0 ∧ ({v, w} : Set (Fin 5)) = {0, k} ∧ p.2 = p.1 * (k : ℕ)) ∨
      ∃ k l : Fin 5, k ≠ 0 ∧ l ≠ 0 ∧ (l : ℕ) = k + 1 ∧ ({v, w} : Set (Fin 5)) = {k, l} ∧
        p.1 = 1 ∧ ((k : ℕ) : ℝ) ≤ p.2 ∧ p.2 ≤ (k : ℕ) + 1 := by
  have hadj : ∀ v w : Fin 5, (edgeGraph 5 fan).Adj v w →
      (v = 0 ∧ w ≠ 0) ∨ (w = 0 ∧ v ≠ 0) ∨ (v ≠ 0 ∧ w ≠ 0 ∧ (w : ℕ) = v + 1) ∨
        (w ≠ 0 ∧ v ≠ 0 ∧ (v : ℕ) = w + 1) := by decide
  obtain ⟨t, h0, h1, hx, hy⟩ := hp
  rcases hadj v w h with ⟨rfl, hw⟩ | ⟨rfl, hv⟩ | ⟨hv, hw, hvw⟩ | ⟨hw, hv, hvw⟩
  · rw [fanPoint_ne_zero hw] at hx hy
    simp only [fanPoint, ite_true] at hx hy
    exact Or.inl ⟨w, hw, rfl, by rw [hx, hy]; ring⟩
  · rw [fanPoint_ne_zero hv] at hx hy
    simp only [fanPoint, ite_true] at hx hy
    exact Or.inl ⟨v, hv, Set.pair_comm _ _, by rw [hx, hy]; ring⟩
  · rw [fanPoint_ne_zero hv, fanPoint_ne_zero hw] at hx hy
    simp only [hvw, Nat.cast_add, Nat.cast_one] at hx hy
    exact Or.inr ⟨v, w, hv, hw, hvw, rfl, by linarith, by linarith, by linarith⟩
  · rw [fanPoint_ne_zero hv, fanPoint_ne_zero hw] at hx hy
    simp only [hvw, Nat.cast_add, Nat.cast_one] at hx hy
    exact Or.inr ⟨w, v, hw, hv, hvw, Set.pair_comm _ _, by linarith, by linarith, by linarith⟩

private theorem fan_isPlanar : (edgeGraph 5 fan).IsPlanar := by
  have hinj : Function.Injective fanPoint := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · rw [ha, fanPoint_ne_zero hb] at hab
      simp [fanPoint] at hab
    · rw [hb, fanPoint_ne_zero ha] at hab
      simp [fanPoint] at hab
    · rw [fanPoint_ne_zero ha, fanPoint_ne_zero hb] at hab
      exact Fin.ext (by simpa using hab)
  -- A spoke and a part of the path meet at an end of both.
  have mixed : ∀ {p : ℝ × ℝ} {k i l : Fin 5}, k ≠ 0 → p.2 = p.1 * (k : ℕ) → (l : ℕ) = i + 1 →
      p.1 = 1 → ((i : ℕ) : ℝ) ≤ p.2 → p.2 ≤ (i : ℕ) + 1 →
      k ∈ ({i, l} : Set (Fin 5)) ∧ p = fanPoint k := by
    intro p k i l hk h1 h2 h3 h4 h5
    rw [h3, one_mul] at h1
    rw [h1] at h4 h5
    have h4' : (i : ℕ) ≤ k := by exact_mod_cast h4
    have h5' : (k : ℕ) ≤ i + 1 := by exact_mod_cast h5
    refine ⟨?_, by rw [fanPoint_ne_zero hk]; exact Prod.ext h3 h1⟩
    rcases Nat.lt_or_ge i k with h6 | h6
    · exact Or.inr (Fin.ext (by omega))
    · exact Or.inl (Fin.ext (by omega))
  -- Two parts of the path, the first one lower, meet at the end of the first.
  have path : ∀ {p : ℝ × ℝ} {i l j : Fin 5}, l ≠ 0 → (l : ℕ) = i + 1 → (i : ℕ) < j →
      p.1 = 1 → p.2 ≤ (i : ℕ) + 1 → ((j : ℕ) : ℝ) ≤ p.2 → l = j ∧ p = fanPoint l := by
    intro p i l j hl h1 h2 h3 h4 h5
    have h6 : ((j : ℕ) : ℝ) ≤ (i : ℕ) + 1 := h5.trans h4
    have h7 : (j : ℕ) ≤ i + 1 := by exact_mod_cast h6
    have h8 : l = j := Fin.ext (by omega)
    refine ⟨h8, ?_⟩
    rw [fanPoint_ne_zero hl]
    refine Prod.ext h3 (le_antisymm ?_ ?_)
    · simpa [h1] using h4
    · rw [h8]
      exact h5
  refine Or.inr ⟨fanPoint, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  rintro v w x y hvw hxy hne p ⟨hp, hq⟩
  suffices h : ∃ u, u ∈ ({v, w} : Set (Fin 5)) ∧ u ∈ ({x, y} : Set (Fin 5)) ∧ p = fanPoint u by
    obtain ⟨u, h1, h2, rfl⟩ := h
    exact ⟨Or.imp (congrArg fanPoint) (congrArg fanPoint) h1,
      Or.imp (congrArg fanPoint) (congrArg fanPoint) h2⟩
  rcases fan_segment hvw hp with ⟨k, hk, hs, h1⟩ | ⟨i, l, -, hl, hil, hs, h1, h2, h3⟩ <;>
    rcases fan_segment hxy hq with
      ⟨k', hk', hs', h1'⟩ | ⟨i', l', -, hl', hil', hs', h1', h2', h3'⟩ <;>
    rw [hs, hs'] at hne ⊢
  · have hkk : ((k : ℕ) : ℝ) ≠ (k' : ℕ) := by
      intro h
      exact hne (by rw [Fin.ext (Nat.cast_injective h)])
    have h0 : p.1 = 0 := by
      have h2 : p.1 * (((k : ℕ) : ℝ) - (k' : ℕ)) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hkk)
    exact ⟨0, Or.inl rfl, Or.inl rfl, Prod.ext h0 (by rw [h1, h0, zero_mul]; rfl)⟩
  · obtain ⟨h4, h5⟩ := mixed hk h1 hil' h1' h2' h3'
    exact ⟨k, Or.inr rfl, h4, h5⟩
  · obtain ⟨h4, h5⟩ := mixed hk' h1' hil h1 h2 h3
    exact ⟨k', h4, Or.inr rfl, h5⟩
  · rcases lt_trichotomy (i : ℕ) i' with h4 | h4 | h4
    · obtain ⟨h5, h6⟩ := path hl hil h4 h1 h3 h2'
      exact ⟨l, Or.inr rfl, Or.inl h5, h6⟩
    · refine absurd ?_ hne
      rw [Fin.ext h4, (Fin.ext (by omega) : l = l')]
    · obtain ⟨h5, h6⟩ := path hl' hil' h4 h1' h3' h2
      exact ⟨l', Or.inl h5, Or.inr rfl, h6⟩

private theorem fan_wellFormed {K : ℕ} (h : 0 < K) (h' : K ≤ 5) : WellFormed (5, fan, K) := by
  have hdeg : ∀ v, (edgeGraph 5 fan).degree v ≤ 4 := by decide
  refine ⟨⟨Nat.succ_pos 4, (by decide : fan.Nodup), ?_⟩, fan_isPlanar, fun v => ?_, h, h'⟩
  · change ∀ e ∈ fan, e.1 < 5 ∧ e.2 < 5 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ fan
    decide
  · convert hdeg v

/-- The fan, asking for four leaves, is accepted. -/
private theorem fan_accepted :
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode (5, fan, 4)) = true :=
  (accepts_iff _).mpr ⟨fan_wellFormed (by decide) (by decide),
    star_feasible (m := 4) (by decide) le_rfl⟩

/-- No spanning tree of the fan has five leaves: among any four edges, two share an end. -/
private theorem fan_not_feasible : ¬MaximumLeafSpanningTreeFeasible (5, fan, 5) := by
  rintro ⟨T, hT, -, hlen, -, leaves, hcard, hl⟩
  have key : ∀ T ∈ fan.sublists, T.length = 4 → ∃ v : Fin 5, ∃ e ∈ T, ∃ f ∈ T, e ≠ f ∧
      (e.1 = (v : ℕ) ∨ e.2 = (v : ℕ)) ∧ (f.1 = (v : ℕ) ∨ f.2 = (v : ℕ)) := by
    decide +kernel
  obtain ⟨v, e, he, f, hf, hef, hev, hfv⟩ := key T (List.mem_sublists.mpr hT) hlen
  have huniv : leaves = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hcard))
  exact hef ((hl v (huniv ▸ Finset.mem_univ v)).unique ⟨he, hev⟩ ⟨hf, hfv⟩)

/-- The fan, asking for five leaves, is rejected although it is well formed. -/
private theorem fan_rejected : WellFormed (5, fan, 5) ∧
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode (5, fan, 5)) = false :=
  ⟨fan_wellFormed (by decide) le_rfl,
    Bool.eq_false_iff.mpr fun h => fan_not_feasible ((accepts_iff _).mp h).2⟩

/-- The complete graph on five vertices is rejected although its degrees are 4 and it has a spanning
tree with four leaves: ten edges are too many for a planar graph on five vertices. -/
private theorem complete_rejected :
    (∀ v, (edgeGraph 5 complete).degree v = 4) ∧ MaximumLeafSpanningTreeFeasible (5, complete, 4) ∧
      maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode (5, complete, 4)) = false := by
  have hdeg : ∀ v, (edgeGraph 5 complete).degree v = 4 := by decide
  refine ⟨hdeg, star_feasible (m := 4) (by decide) le_rfl, Bool.eq_false_iff.mpr fun h => ?_⟩
  have h1 := (((accepts_iff _).mp h).1.2.1.degree_sum_bounds _ (by simp)).1
  simp [hdeg] at h1

/-- The larger fan is rejected although it has a spanning tree with five leaves: the vertex `0` has
degree 5. -/
private theorem largeFan_rejected : MaximumLeafSpanningTreeFeasible (6, largeFan, 5) ∧
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode (6, largeFan, 5)) = false := by
  refine ⟨star_feasible (m := 5) (by decide) le_rfl, Bool.eq_false_iff.mpr fun h => ?_⟩
  have h1 := ((accepts_iff _).mp h).1.2.2.1 0
  have h2 : (edgeGraph 6 largeFan).degree 0 = 5 := by decide
  have h3 : (edgeGraph 6 largeFan).degree 0 ≤ 4 := by convert h1
  omega

/-- A polynomial-time verifier accepts a short certificate for the fan with four leaves, and none
for the other three instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (5, fan, 4)).length ∧
      R (bitEncode (5, fan, 4), w) = true) ∧
    ∀ i ∈ [(5, fan, 5), (5, complete, 4), (6, largeFan, 5)], ∀ w,
      w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false := by
  obtain ⟨p, R, hR, h⟩ := maximumLeafSpanningTreePlanarMaxDegreeFour_mem_NP
  have hno : ∀ i : MaximumLeafSpanningTreeInstance,
      maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode i) = false →
      ∀ w, w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false :=
    fun i hi w hw => Bool.eq_false_iff.mpr fun hRw =>
      Bool.eq_false_iff.mp hi ((h _).mpr ⟨w, hw, hRw⟩)
  refine ⟨p, R, hR, (h _).mp fan_accepted, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨hno _ fan_rejected.2, hno _ complete_rejected.2.2, hno _ largeFan_rejected.2⟩

end CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourMaximumLeafSpanningTreePlanarMaxDegreeFourMemNP
