/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to MINIMUM LINEAR ARRANGEMENT

`satDec_polyManyOneRed_minimumLinearArrangement` uses a reduction from 3-COLOR. Triangles
encode consistency of vertex colors in a cut. Padding and taking the complement then
convert the cut bound to an arrangement bound.

The bibliographic credit in the frozen theorem statement is reproduced as supplied
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

section Helpers

open Finset
open scoped BigOperators

private abbrev Edge := ℕ × ℕ

private def square (n : ℕ) : Finset Edge := range n ×ˢ range n

private def upperEdges (n : ℕ) : Finset Edge :=
  (square n).filter fun e => e.1 < e.2

private theorem mem_upperEdges {n : ℕ} {e : Edge} :
    e ∈ upperEdges n ↔ e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := by
  simp [upperEdges, square, and_assoc]

private theorem upperEdges_mono {n m : ℕ} (h : n ≤ m) :
    upperEdges n ⊆ upperEdges m := by
  intro e he
  obtain ⟨ha, hb, hc⟩ := mem_upperEdges.mp he
  exact mem_upperEdges.mpr ⟨ha.trans_le h, hb.trans_le h, hc⟩

private def cost (E : Finset Edge) (p : ℕ → ℕ) : ℕ :=
  ∑ e ∈ E, Nat.dist (p e.1) (p e.2)

private def crossesAt (p : ℕ → ℕ) (t : ℕ) (e : Edge) : ℕ :=
  if (p e.1 ≤ t) ↔ (p e.2 ≤ t) then 0 else 1

private def cutSize (E : Finset Edge) (s : ℕ → Bool) : ℕ :=
  ∑ e ∈ E, if s e.1 = s e.2 then 0 else 1

private theorem cutSize_le_card (E : Finset Edge) (s : ℕ → Bool) :
    cutSize E s ≤ E.card := by
  calc
    cutSize E s ≤ ∑ _e ∈ E, (1 : ℕ) :=
      sum_le_sum fun e _ => by split <;> omega
    _ = E.card := by simp

private theorem dist_eq_sum_crossesAt {a b N : ℕ} (ha : a < N) (hb : b < N) :
    Nat.dist a b = ∑ t ∈ range N, crossesAt id t (a, b) := by
  have h (t : ℕ) :
      crossesAt id t (a, b) = if t ∈ Ico (min a b) (max a b) then 1 else 0 := by
    simp only [crossesAt, id_eq, mem_Ico]
    split <;> split <;> simp_all <;> omega
  have hs : Ico (min a b) (max a b) ⊆ range N := by
    intro t ht
    simp only [mem_Ico] at ht
    exact mem_range.mpr (by omega)
  simp_rw [h]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  unfold Nat.dist
  omega

private theorem cost_eq_sum_cuts {E : Finset Edge} {p : ℕ → ℕ} {N : ℕ}
    (h : ∀ e ∈ E, p e.1 < N ∧ p e.2 < N) :
    cost E p = ∑ t ∈ range N, cutSize E (fun v => decide (p v ≤ t)) := by
  unfold cost cutSize
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨hu, hv⟩ := h e he
  rw [dist_eq_sum_crossesAt hu hv]
  simp only [crossesAt, id_eq, decide_eq_decide]

private theorem square_cost (n : ℕ) (p : ℕ → ℕ) :
    cost (square n) p = 2 * cost (upperEdges n) p := by
  let lower := (square n).filter fun e => e.2 < e.1
  have hdis : Disjoint (upperEdges n) lower := by
    rw [disjoint_left]
    intro e hu hl
    have := (mem_upperEdges.mp hu).2.2
    have := (mem_filter.mp hl).2
    omega
  have hsplit : cost (square n) p = cost (upperEdges n) p + cost lower p := by
    unfold cost
    rw [← sum_union hdis]
    symm
    apply sum_subset (by
      intro e he
      rcases mem_union.mp he with he | he
      · exact (mem_filter.mp he).1
      · exact (mem_filter.mp he).1)
    intro e he hn
    have hEq : e.1 = e.2 := by
      by_contra hne
      apply hn
      rcases lt_or_gt_of_ne hne with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    simp [hEq]
  have hswap : cost lower p = cost (upperEdges n) p := by
    unfold cost
    refine sum_bij (fun e _ => e.swap) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hh, hl⟩ := mem_filter.mp he
      obtain ⟨ha, hb⟩ := mem_product.mp hh
      exact mem_upperEdges.mpr ⟨mem_range.mp hb, mem_range.mp ha, hl⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro e he
      obtain ⟨ha, hb, hlt⟩ := mem_upperEdges.mp he
      exact ⟨e.swap, mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hb, mem_range.mpr ha⟩, hlt⟩, Prod.swap_swap e⟩
    · intro e _
      exact Nat.dist_comm _ _
  rw [hsplit, hswap, two_mul]

private theorem upper_cost_invariant {N : ℕ} {l : List ℕ} (hl : l.Perm (List.range N)) :
    cost (upperEdges N) l.idxOf = cost (upperEdges N) id := by
  have hm (v : ℕ) : v ∈ l ↔ v < N := hl.mem_iff.trans List.mem_range
  have hlen : l.length = N := hl.length_eq.trans List.length_range
  have hb (v : ℕ) (hv : v < N) : l.idxOf v < N :=
    hlen ▸ List.idxOf_lt_length_of_mem ((hm v).mpr hv)
  suffices h : cost (square N) l.idxOf = cost (square N) id by
    rw [square_cost, square_cost] at h
    omega
  unfold cost
  refine sum_bij (fun e _ => (l.idxOf e.1, l.idxOf e.2)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨ha, hb'⟩ := mem_product.mp he
    exact mem_product.mpr ⟨mem_range.mpr (hb _ (mem_range.mp ha)),
      mem_range.mpr (hb _ (mem_range.mp hb'))⟩
  · intro a ha b _ h
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    exact Prod.ext ((List.idxOf_inj ((hm a.1).mpr (mem_range.mp ha₁))).mp (congrArg Prod.fst h))
      ((List.idxOf_inj ((hm a.2).mpr (mem_range.mp ha₂))).mp (congrArg Prod.snd h))
  · intro e he
    obtain ⟨ha, hb'⟩ := mem_product.mp he
    have h₁ : e.1 < l.length := hlen ▸ mem_range.mp ha
    have h₂ : e.2 < l.length := hlen ▸ mem_range.mp hb'
    refine ⟨(l[e.1], l[e.2]), mem_product.mpr
      ⟨mem_range.mpr ((hm _).mp (List.getElem_mem h₁)),
        mem_range.mpr ((hm _).mp (List.getElem_mem h₂))⟩,
      ?_⟩
    exact Prod.ext ((hl.nodup_iff.mpr List.nodup_range).idxOf_getElem _ h₁)
      ((hl.nodup_iff.mpr List.nodup_range).idxOf_getElem _ h₂)
  · intro e _
    rfl

private theorem sum_idxOf {N : ℕ} {l : List ℕ} (hl : l.Perm (List.range N)) (f : ℕ → ℕ) :
    (∑ v ∈ range N, f (l.idxOf v)) = ∑ t ∈ range N, f t := by
  have hlen : l.length = N := hl.length_eq.trans List.length_range
  have hm (v : ℕ) : v ∈ l ↔ v < N := hl.mem_iff.trans List.mem_range
  refine sum_bij (fun v _ => l.idxOf v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact mem_range.mpr (hlen ▸ List.idxOf_lt_length_of_mem ((hm v).mpr (mem_range.mp hv)))
  · intro v hv w _ h
    exact (List.idxOf_inj ((hm v).mpr (mem_range.mp hv))).mp h
  · intro t ht
    have ht' : t < l.length := hlen ▸ mem_range.mp ht
    exact ⟨l[t], mem_range.mpr ((hm _).mp (List.getElem_mem ht')),
      (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem t ht'⟩

private theorem cost_eq_sum_vertex_cuts {n N : ℕ} {E : Finset Edge} {l : List ℕ}
    (hn : n ≤ N) (hE : E ⊆ upperEdges n) (hl : l.Perm (List.range N)) :
    cost E l.idxOf = ∑ v ∈ range N, cutSize E (fun u => decide (l.idxOf u ≤ l.idxOf v)) := by
  have hb (v : ℕ) (hv : v < n) : l.idxOf v < N := by
    have hlen : l.length = N := hl.length_eq.trans List.length_range
    exact hlen ▸ List.idxOf_lt_length_of_mem
      (hl.mem_iff.mpr (List.mem_range.mpr (hv.trans_le hn)))
  rw [cost_eq_sum_cuts (N := N) (fun e he => by
    obtain ⟨hu, hv, _⟩ := mem_upperEdges.mp (hE he)
    exact ⟨hb _ hu, hb _ hv⟩), ← sum_idxOf hl]

private theorem cost_upper_lt {n M k : ℕ} {E : Finset Edge}
    (hE : E ⊆ upperEdges n) (hM : n * E.card < M)
    (hcut : ∀ s, cutSize E s < k) {l : List ℕ} (hl : l.Perm (List.range (n + M))) :
    cost E l.idxOf < M * k := by
  rw [cost_eq_sum_vertex_cuts (by omega) hE hl]
  let f (v : ℕ) := cutSize E (fun u => decide (l.idxOf u ≤ l.idxOf v))
  have he : range n ∪ Ico n (n + M) = range (n + M) := by
    ext v
    simp only [mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint (range n) (Ico n (n + M)) := by
    rw [disjoint_left]
    intro v hv hw
    exact (Nat.not_lt.mpr (mem_Ico.mp hw).1) (mem_range.mp hv)
  change ∑ v ∈ range (n + M), f v < _
  rw [← he, sum_union hd]
  have h₁ : (∑ v ∈ range n, f v) ≤ n * E.card := by
    simpa using (sum_le_sum fun v (_ : v ∈ range n) => cutSize_le_card E
      (fun u => decide (l.idxOf u ≤ l.idxOf v)))
  have h₂ : (∑ v ∈ Ico n (n + M), f v) ≤ M * (k - 1) := by
    have h (v : ℕ) : f v ≤ k - 1 := by
      have : f v < k := hcut _
      omega
    simpa using (sum_le_sum fun v (_ : v ∈ Ico n (n + M)) => h v)
  have hk : k = k - 1 + 1 := by
    have := hcut (fun _ => false)
    omega
  calc
    _ < M * (k - 1) + M := by omega
    _ = M * k := by nth_rw 2 [hk]; simp [Nat.mul_add]

private theorem exists_cost_ge {n M : ℕ} {E : Finset Edge}
    (hE : E ⊆ upperEdges n) (s : ℕ → Bool) :
    ∃ l : List ℕ, l.Perm (List.range (n + M)) ∧ M * cutSize E s ≤ cost E l.idxOf := by
  let A := (List.range n).filter s
  let B := (List.range n).filter fun v => !s v
  let D := (Ico n (n + M)).toList
  have hA (v : ℕ) : v ∈ A ↔ v < n ∧ s v = true := by simp [A]
  have hB (v : ℕ) : v ∈ B ↔ v < n ∧ s v = false := by simp [B]
  have hD (v : ℕ) : v ∈ D ↔ n ≤ v ∧ v < n + M := by simp [D]
  let l := A ++ (D ++ B)
  have hpart : (A ++ B).Perm (List.range n) := List.filter_append_perm s _
  have hbase : (List.range n ++ D).Perm (List.range (n + M)) := by
    apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr
    · intro v
      simp only [List.mem_append, List.mem_range, hD]
      omega
    · refine List.nodup_append.mpr ⟨List.nodup_range, nodup_toList _, ?_⟩
      intro v hv w hw he
      have := List.mem_range.mp hv
      have := (hD w).mp hw
      omega
  have hl : l.Perm (List.range (n + M)) :=
    ((List.perm_append_comm.append_left A).trans
      ((List.append_assoc A B D).symm ▸ hpart.append_right D)).trans hbase
  refine ⟨l, hl, ?_⟩
  rw [cost_eq_sum_vertex_cuts (by omega) hE hl]
  let f (v : ℕ) := cutSize E (fun u => decide (l.idxOf u ≤ l.idxOf v))
  have hx (v : ℕ) (hv : v ∈ Ico n (n + M)) (u : ℕ) (hu : u < n) :
      decide (l.idxOf u ≤ l.idxOf v) = s u := by
    have hvD : v ∈ D := (hD v).mpr (mem_Ico.mp hv)
    have hvA : v ∉ A := fun h => by have := (hA v).mp h; have := (hD v).mp hvD; omega
    have hpos : l.idxOf v = A.length + D.idxOf v := by
      simp only [l, List.idxOf_append_of_notMem hvA, List.idxOf_append_of_mem hvD]
    have hbound := List.idxOf_lt_length_of_mem hvD
    cases hs : s u with
    | false =>
      have huA : u ∉ A := by simp [hA, hs]
      have huD : u ∉ D := fun h => by have := (hD u).mp h; omega
      simp only [l, List.idxOf_append_of_notMem huA, List.idxOf_append_of_notMem huD]
      rw [hpos, decide_eq_false_iff_not]
      omega
    | true =>
      have huA : u ∈ A := (hA u).mpr ⟨hu, hs⟩
      have := List.idxOf_lt_length_of_mem huA
      rw [show l.idxOf u = A.idxOf u from List.idxOf_append_of_mem huA, hpos, decide_eq_true_eq]
      omega
  have hf (v : ℕ) (hv : v ∈ Ico n (n + M)) : f v = cutSize E s := by
    apply sum_congr rfl
    intro e he
    obtain ⟨h₁, h₂, _⟩ := mem_upperEdges.mp (hE he)
    simp only [hx v hv _ h₁, hx v hv _ h₂]
  calc
    M * cutSize E s = ∑ v ∈ Ico n (n + M), f v := by
      rw [Finset.sum_const_nat hf, Nat.card_Ico, Nat.add_sub_cancel_left]
    _ ≤ ∑ v ∈ range (n + M), f v := by
      apply sum_le_sum_of_subset
      exact fun v hv => mem_range.mpr (mem_Ico.mp hv).2

-- The deleted edges carry the maximization objective. Their cost plus the cost of the
-- retained edges is the same for every placement of the vertices.
private theorem complementary_cost {N : ℕ} {E : Finset Edge} (hE : E ⊆ upperEdges N)
    {l : List ℕ} (hl : l.Perm (List.range N)) :
    cost (upperEdges N \ E) l.idxOf + cost E l.idxOf = cost (upperEdges N) id := by
  rw [cost, cost, sum_sdiff hE]
  exact upper_cost_invariant hl

private def complementList (N : ℕ) (E : Finset Edge) : List Edge :=
  ((List.range N).product (List.range N)).filter
    fun e => decide (e.1 < e.2 ∧ e ∉ E)

private theorem complementList_nodup (N : ℕ) (E : Finset Edge) :
    (complementList N E).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private theorem mem_complementList {N : ℕ} {E : Finset Edge} {e : Edge} :
    e ∈ complementList N E ↔ e ∈ upperEdges N \ E := by
  obtain ⟨a, b⟩ := e
  simp [complementList, mem_upperEdges, and_assoc]

private def arrangementOfCut (n : ℕ) (E : Finset Edge) (k : ℕ) :
    MinimumLinearArrangementInstance :=
  let M := n * E.card + 1
  let N := n + M
  let total := cost (upperEdges N) id
  if M * k ≤ total then (N, complementList N E, total - M * k)
  else (1, [(0, 0)], 0)

private theorem good_arrangementOfCut {n : ℕ} {E : Finset Edge} {k : ℕ}
    (hE : E ⊆ upperEdges n) :
    WellFormed (arrangementOfCut n E k) ∧
      MinimumLinearArrangementFeasible (arrangementOfCut n E k) ↔
      ∃ s : ℕ → Bool, k ≤ cutSize E s := by
  let M := n * E.card + 1
  let N := n + M
  let total := cost (upperEdges N) id
  have hsub : E ⊆ upperEdges N := hE.trans (upperEdges_mono (Nat.le_add_right n M))
  change (WellFormed (if M * k ≤ total then (N, complementList N E, total - M * k)
      else (1, [(0, 0)], 0)) ∧
    MinimumLinearArrangementFeasible (if M * k ≤ total then
      (N, complementList N E, total - M * k) else (1, [(0, 0)], 0))) ↔ _
  have hcost (l : List ℕ) :
      ((complementList N E).map (fun e => Nat.dist (l.idxOf e.1) (l.idxOf e.2))).sum =
        cost (upperEdges N \ E) l.idxOf := by
    have he : (complementList N E).toFinset = upperEdges N \ E := by
      ext e
      rw [List.mem_toFinset, mem_complementList]
    rw [← List.sum_toFinset _ (complementList_nodup _ _), he]
    rfl
  by_cases ht : M * k ≤ total
  · rw [ite_eq_left ht]
    have hw : WellFormed (N, complementList N E, total - M * k) := by
      refine ⟨complementList_nodup _ _, fun e he => ?_⟩
      obtain ⟨ha, hb, hc⟩ := mem_upperEdges.mp (mem_sdiff.mp (mem_complementList.mp he)).1
      exact ⟨ha, hb, hc.ne, fun hr =>
        (mem_upperEdges.mp (mem_sdiff.mp (mem_complementList.mp hr)).1).2.2.not_gt hc⟩
    rw [and_iff_right hw]
    constructor
    · rintro ⟨l, hl, hc⟩
      by_contra h
      push Not at h
      have hlt := cost_upper_lt hE (M := M) (by simp [M]) h hl
      have hsum := complementary_cost hsub hl
      change _ + cost E l.idxOf = total at hsum
      change _ ≤ total - M * k at hc
      rw [hcost] at hc
      omega
    · rintro ⟨s, hs⟩
      obtain ⟨l, hl, hc⟩ := exists_cost_ge (M := M) hE s
      have hsum := complementary_cost hsub hl
      change _ + cost E l.idxOf = total at hsum
      refine ⟨l, hl, ?_⟩
      change _ ≤ total - M * k
      rw [hcost]
      exact Nat.le_sub_of_add_le (by
        have h := (Nat.mul_le_mul_left M hs).trans hc
        omega)
  · rw [ite_eq_right ht]
    constructor
    · simp [WellFormed]
    · rintro ⟨s, hs⟩
      obtain ⟨l, hl, hc⟩ := exists_cost_ge (M := M) hE s
      have hsum := complementary_cost hsub hl
      change _ + cost E l.idxOf = total at hsum
      have h := (Nat.mul_le_mul_left M hs).trans hc
      omega

/-! ### From colors to cuts -/

open Cslib.Complexity.Karp

private abbrev Triple := ℕ × ℕ × ℕ

private def colorVertex (v c : ℕ) : ℕ := 3 * v + c + 1

private def vertexTriangle (v : ℕ) : Triple :=
  (colorVertex v 0, colorVertex v 1, colorVertex v 2)

private def edgeTriangles (e : Edge) : List Triple :=
  [ (0, colorVertex e.1 0, colorVertex e.2 0),
    (0, colorVertex e.1 1, colorVertex e.2 1),
    (0, colorVertex e.1 2, colorVertex e.2 2) ]

private def triangles (n : ℕ) (es : List Edge) : List Triple :=
  (List.range n).map vertexTriangle ++ es.flatMap edgeTriangles

private def mixed (s : ℕ → Bool) (t : Triple) : Prop :=
  s t.1 ≠ s t.2.1 ∨ s t.2.1 ≠ s t.2.2

-- Each edge of a triangle is represented by a path of length three. Two fresh vertices
-- per path allow distinct paths even when they have the same pair of endpoints.
private def path (d a b : ℕ) : List Edge :=
  [(a, d), (d, d + 1), (b, d + 1)]

private def trianglePaths (d : ℕ) (t : Triple) : List Edge :=
  path d t.1 t.2.1 ++ path (d + 2) t.2.1 t.2.2 ++ path (d + 4) t.2.2 t.1

private def paths (d : ℕ) : List Triple → List Edge
  | [] => []
  | t :: ts => trianglePaths d t ++ paths (d + 6) ts

private def listCut (s : ℕ → Bool) (es : List Edge) : ℕ :=
  (es.map fun e => if s e.1 = s e.2 then 0 else 1).sum

private theorem listCut_append (s : ℕ → Bool) (es fs : List Edge) :
    listCut s (es ++ fs) = listCut s es + listCut s fs := by
  simp [listCut]

private theorem pathCut_le (s : ℕ → Bool) (d a b : ℕ) :
    listCut s (path d a b) ≤ 2 + (if s a = s b then 0 else 1) := by
  cases ha : s a <;> cases hb : s b <;> cases hd : s d <;> cases he : s (d + 1) <;>
    simp [listCut, path, ha, hb, hd, he]

private theorem triangleCut_le (s : ℕ → Bool) (t : Triple) (d : ℕ) :
    listCut s (trianglePaths d t) ≤ 8 ∧
      (listCut s (trianglePaths d t) = 8 → mixed s t) := by
  rw [trianglePaths, listCut_append, listCut_append]
  have h₁ := pathCut_le s d t.1 t.2.1
  have h₂ := pathCut_le s (d + 2) t.2.1 t.2.2
  have h₃ := pathCut_le s (d + 4) t.2.2 t.1
  cases hA : s t.1 <;> cases hB : s t.2.1 <;> cases hC : s t.2.2 <;>
    simp [mixed, hA, hB, hC] at h₁ h₂ h₃ ⊢ <;> omega

private theorem pathsCut_le (s : ℕ → Bool) (d : ℕ) (ts : List Triple) :
    listCut s (paths d ts) ≤ 8 * ts.length ∧
      (8 * ts.length ≤ listCut s (paths d ts) → ∀ t ∈ ts, mixed s t) := by
  induction ts generalizing d with
  | nil => simp [paths, listCut]
  | cons t ts ih =>
    rw [paths, listCut_append, List.length_cons]
    have h₁ := triangleCut_le s t d
    have h₂ := ih (d + 6)
    refine ⟨by omega, fun h a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h₁.2 (by omega)
    · exact h₂.2 (by omega) a ha

-- The two internal vertices of each path take the opposite value and then the
-- same value as the starting vertex. The final edge contributes the desired cut.
private theorem pathsCut_full (s : ℕ → Bool) (d : ℕ) (ts : List Triple)
    (hb : ∀ t ∈ ts, t.1 < d ∧ t.2.1 < d ∧ t.2.2 < d)
    (hm : ∀ t ∈ ts, mixed s t) :
    ∃ S : ℕ → Bool, (∀ v < d, S v = s v) ∧ listCut S (paths d ts) = 8 * ts.length := by
  induction ts generalizing d s with
  | nil => exact ⟨s, fun _ _ => rfl, rfl⟩
  | cons t ts ih =>
    let s' (v : ℕ) :=
      if v = d then !s t.1 else if v = d + 1 then s t.1
      else if v = d + 2 then !s t.2.1 else if v = d + 3 then s t.2.1
      else if v = d + 4 then !s t.2.2 else if v = d + 5 then s t.2.2 else s v
    have he (v : ℕ) (hv : v < d) : s' v = s v := by
      simp [s', show v ≠ d by omega, show v ≠ d + 1 by omega,
        show v ≠ d + 2 by omega, show v ≠ d + 3 by omega,
        show v ≠ d + 4 by omega, show v ≠ d + 5 by omega]
    obtain ⟨S, hS, hsum⟩ := ih s' (d + 6) (fun q hq => by
      have := hb q (by simp [hq])
      omega) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hb q (by simp [hq])
      simpa only [mixed, he _ h1, he _ h2, he _ h3] using hm q (by simp [hq]))
    refine ⟨S, fun v hv => (hS v (by omega)).trans (he v hv), ?_⟩
    obtain ⟨h1, h2, h3⟩ := hb t (by simp)
    have ht : mixed s t := hm t (by simp)
    rw [paths, listCut_append, hsum, List.length_cons]
    have htSum : listCut S (trianglePaths d t) = 8 := by
      simp only [trianglePaths, path, listCut, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      simp only [show d + 2 + 1 = d + 3 by omega, show d + 4 + 1 = d + 5 by omega]
      simp only [hS t.1 (by omega), hS t.2.1 (by omega), hS t.2.2 (by omega),
        hS d (by omega), hS (d + 1) (by omega), hS (d + 2) (by omega), hS (d + 3) (by omega),
        hS (d + 4) (by omega), hS (d + 5) (by omega), he _ h1, he _ h2, he _ h3]
      have h0 : s' d = !s t.1 := by simp [s']
      have h1' : s' (d + 1) = s t.1 := by simp [s']
      have h2' : s' (d + 2) = !s t.2.1 := by simp [s']
      have h3' : s' (d + 3) = s t.2.1 := by simp [s']
      have h4' : s' (d + 4) = !s t.2.2 := by simp [s']
      have h5' : s' (d + 5) = s t.2.2 := by simp [s']
      rw [h0, h1', h2', h3', h4', h5']
      cases ha : s t.1 <;> cases hb : s t.2.1 <;> cases hc : s t.2.2 <;>
        simp [mixed, ha, hb, hc] at ht ⊢
    omega

private theorem triangles_bound {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ t ∈ triangles n es, t.1 < 3 * n + 1 ∧ t.2.1 < 3 * n + 1 ∧ t.2.2 < 3 * n + 1 := by
  intro t ht
  simp only [triangles, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨e, he, ht⟩
  · have := List.mem_range.mp hv
    simp only [vertexTriangle, colorVertex]
    omega
  · obtain ⟨h₁, h₂⟩ := hb e he
    simp only [edgeTriangles, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [colorVertex] <;> omega

private theorem mixed_triangles_iff {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ s : ℕ → Bool, ∀ t ∈ triangles n es, mixed s t) ↔
      ∃ f, ColProper f es := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    let f (v : ℕ) : Fin 3 :=
      if s (colorVertex v 0) = s 0 then 0
      else if s (colorVertex v 1) = s 0 then 1 else 2
    have hp (v : ℕ) (hv : v < n) : s (colorVertex v (f v).val) = s 0 := by
      have h := hs (vertexTriangle v) (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.mpr hv)))
      cases h0 : s 0 <;> cases ha : s (colorVertex v 0) <;>
        cases hb : s (colorVertex v 1) <;> cases hc : s (colorVertex v 2) <;>
        simp [f, mixed, vertexTriangle, h0, ha, hb, hc] at h ⊢
    exact ⟨f, fun e he hEq => by
      have h (j : Fin 3) :
          (0, colorVertex e.1 j.val, colorVertex e.2 j.val) ∈ triangles n es := by
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
        fin_cases j <;> simp [edgeTriangles]
      have hmix := hs _ (h (f e.2))
      change s 0 ≠ s (colorVertex e.1 (f e.2).val) ∨
        s (colorVertex e.1 (f e.2).val) ≠ s (colorVertex e.2 (f e.2).val) at hmix
      obtain ⟨hu, hv⟩ := hb e he
      rw [← hEq, hp _ hu, hEq, hp _ hv] at hmix
      exact hmix.elim (fun h => h rfl) (fun h => h rfl)⟩
  · rintro ⟨f, hf⟩
    let s (v : ℕ) := decide (v ≠ 0 ∧ (v - 1) % 3 ≠ (f ((v - 1) / 3)).val)
    have h0 : s 0 = false := by simp [s]
    have hc (v : ℕ) (j : Fin 3) : s (colorVertex v j.val) = decide (j ≠ f v) := by
      simp only [s, colorVertex, show 3 * v + j.val + 1 ≠ 0 by omega,
        Nat.add_sub_cancel, show (3 * v + j.val) % 3 = j.val by omega,
        show (3 * v + j.val) / 3 = v by omega, ne_eq, Fin.val_inj, not_false_eq_true, true_and]
    refine ⟨s, fun t ht => ?_⟩
    simp only [triangles, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨v, _, rfl⟩ | ⟨e, he, ht⟩
    · simp only [mixed, vertexTriangle]
      rw [show s (colorVertex v 0) = decide ((0 : Fin 3) ≠ f v) from hc v 0,
        show s (colorVertex v 1) = decide ((1 : Fin 3) ≠ f v) from hc v 1,
        show s (colorVertex v 2) = decide ((2 : Fin 3) ≠ f v) from hc v 2]
      generalize f v = j
      fin_cases j <;> decide
    · have hm (j : Fin 3) : mixed s (0, colorVertex e.1 j.val, colorVertex e.2 j.val) := by
        simp only [mixed, h0, hc]
        by_cases h₁ : j = f e.1
        · have h₂ : j ≠ f e.2 := by
            intro h₂
            exact hf e he (h₁.symm.trans h₂)
          simp [h₁, hf e he]
        · simp [h₁]
      simp only [edgeTriangles, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hm 0
      · exact hm 1
      · exact hm 2

private theorem path_good {d j a b : ℕ} (hd : d ≤ j) (ha : a < d) (hb : b < d) :
    (path j a b).Nodup ∧ ∀ e ∈ path j a b, d ≤ e.2 ∧ e.2 < j + 2 ∧ e.1 < e.2 := by
  constructor
  · simp [path]
    omega
  · intro e he
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp <;> omega

private theorem append_good {d m n : ℕ} {es fs : List Edge}
    (he : es.Nodup ∧ ∀ e ∈ es, d ≤ e.2 ∧ e.2 < m ∧ e.1 < e.2)
    (hf : fs.Nodup ∧ ∀ e ∈ fs, m ≤ e.2 ∧ e.2 < n ∧ e.1 < e.2)
    (hdm : d ≤ m) (hmn : m ≤ n) :
    (es ++ fs).Nodup ∧ ∀ e ∈ es ++ fs, d ≤ e.2 ∧ e.2 < n ∧ e.1 < e.2 := by
  refine ⟨List.nodup_append.mpr ⟨he.1, hf.1, ?_⟩, fun e hm => ?_⟩
  · rintro e h₁ _ h₂ rfl
    exact (Nat.not_lt_of_ge (hf.2 e h₂).1) (he.2 e h₁).2.1
  · rcases List.mem_append.mp hm with h | h
    · obtain ⟨hl, hu, he'⟩ := he.2 e h
      exact ⟨hl, hu.trans_le hmn, he'⟩
    · obtain ⟨hl, hu, he'⟩ := hf.2 e h
      exact ⟨hdm.trans hl, hu, he'⟩

private theorem paths_good {d : ℕ} {ts : List Triple}
    (hb : ∀ t ∈ ts, t.1 < d ∧ t.2.1 < d ∧ t.2.2 < d) :
    (paths d ts).Nodup ∧
      ∀ e ∈ paths d ts, d ≤ e.2 ∧ e.2 < d + 6 * ts.length ∧ e.1 < e.2 := by
  induction ts generalizing d with
  | nil => simp [paths]
  | cons t ts ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hb t (by simp)
    have ha := path_good (Nat.le_refl d) h₁ h₂
    have hb' := path_good (Nat.le_refl (d + 2)) (h₂.trans_le (by omega))
      (h₃.trans_le (by omega))
    have hc := path_good (Nat.le_refl (d + 4)) (h₃.trans_le (by omega))
      (h₁.trans_le (by omega))
    have hab := append_good ha hb' (by omega) (by omega)
    have habc := append_good hab hc (by omega) (by omega)
    have ht := ih (d := d + 6) (fun a ha => by
      have := hb a (by simp [ha])
      omega)
    simpa only [paths, trianglePaths, List.length_cons, show d + 4 + 2 = d + 6 by omega,
      show d + 6 + 6 * ts.length = d + 6 * (ts.length + 1) by omega] using
      append_good habc ht (by omega) (by omega)

private def baseCount (n : ℕ) (es : List Edge) : ℕ := 3 * n + 1 + 6 * (n + 3 * es.length)

private def colorEdges (n : ℕ) (es : List Edge) : List Edge :=
  paths (3 * n + 1) (triangles n es)

private def cutBound (n : ℕ) (es : List Edge) : ℕ := 8 * (n + 3 * es.length)

private theorem triangles_length (n : ℕ) (es : List Edge) :
    (triangles n es).length = n + 3 * es.length := by
  have h : (es.flatMap edgeTriangles).length = 3 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, ih, edgeTriangles, List.length_cons,
        List.length_nil]
      omega
  simp [triangles, h]

private theorem paths_length (d : ℕ) (ts : List Triple) :
    (paths d ts).length = 9 * ts.length := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    simp only [paths, trianglePaths, path, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private theorem colorEdges_good {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (colorEdges n es).Nodup ∧ (colorEdges n es).toFinset ⊆ upperEdges (baseCount n es) := by
  have hh := paths_good (triangles_bound hb)
  refine ⟨hh.1, fun e he => ?_⟩
  obtain ⟨_, h, hlt⟩ := hh.2 e (List.mem_toFinset.mp he)
  rw [triangles_length] at h
  exact mem_upperEdges.mpr ⟨hlt.trans h, h, hlt⟩

private theorem colorCut_correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ s : ℕ → Bool, cutBound n es ≤ cutSize (colorEdges n es).toFinset s) ↔
      ∃ f, ColProper f es := by
  have hcut (s : ℕ → Bool) : cutSize (colorEdges n es).toFinset s =
      listCut s (colorEdges n es) :=
    List.sum_toFinset _ (colorEdges_good hb).1
  rw [← mixed_triangles_iff hb]
  constructor
  · rintro ⟨s, hs⟩
    rw [hcut, cutBound, ← triangles_length] at hs
    exact ⟨s, (pathsCut_le s _ _).2 hs⟩
  · rintro ⟨s, hs⟩
    obtain ⟨S, _, hS⟩ := pathsCut_full s _ _ (triangles_bound hb) hs
    rw [triangles_length] at hS
    exact ⟨S, by rw [hcut]; exact hS.ge⟩

private theorem arrangementOfColor_correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumLinearArrangementDec (BitstringEncoding.bitEncode
      (arrangementOfCut (baseCount n es) (colorEdges n es).toFinset (cutBound n es))) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', colorable_iff_exists_colProper hb]
  simp only [minimumLinearArrangementDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  rw [good_arrangementOfCut (colorEdges_good hb').2, colorCut_correct hb']

/-! ### Polynomial-time operations on the graph encoding -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool

private def zeros (n : ℕ) : Bits := List.replicate n false

private def encodedLength (w : Bits) : Bits := bitEncode w.length

private theorem polyEncodedLength : IsPolyTime encodedLength := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  have he (x : Bits) : firstFrame (delimit (encodeNat x.length)) = encodedLength x := by
    simpa only [List.append_nil, encodedLength, BinaryNatEncoding.bitEncode_nat] using
      firstFrame_delimit (encodeNat x.length) []
  simpa only [Function.comp_def, he] using h

private theorem polyZerosLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => zeros (f x).length) := by
  simpa only [Function.comp_def, Polynomial.eval_X, zeros] using hf.comp (polySize Polynomial.X)

private theorem polyLoop {n : Bits → ℕ} {f : Bits → ℕ → Bits}
    (hn : IsPolyTime fun x => zeros (n x))
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) :=
  polyFlatMapRange hn hf

private theorem polyUnaryAdd {a b : Bits → ℕ} (ha : IsPolyTime fun x => zeros (a x))
    (hb : IsPolyTime fun x => zeros (b x)) :
    IsPolyTime fun x => zeros (a x + b x) := by
  simpa only [zeros, List.replicate_add] using polyAppend ha hb

private theorem polyUnaryMul {a b : Bits → ℕ} (ha : IsPolyTime fun x => zeros (a x))
    (hb : IsPolyTime fun x => zeros (b x)) :
    IsPolyTime fun x => zeros (a x * b x) := by
  have h (m n : ℕ) : ((List.range m).flatMap fun _ => zeros n) = zeros (m * n) := by
    induction m with
    | zero => simp [zeros]
    | succ m ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      rw [Nat.succ_mul]
      exact (List.replicate_add _ _ _).symm
  simpa only [h] using polyLoop (f := fun x _ => zeros (b x)) ha (polyAfterFrame.comp hb)

private theorem polyNumber {f : Bits → ℕ} (hf : IsPolyTime fun x => zeros (f x)) :
    IsPolyTime fun x => bitEncode (f x) := by
  simpa only [Function.comp_def, encodedLength, zeros, List.length_replicate] using
    hf.comp polyEncodedLength

private theorem polyUnarySub {a b : Bits → ℕ} (ha : IsPolyTime fun x => zeros (a x))
    (hb : IsPolyTime fun x => bitEncode (b x)) :
    IsPolyTime fun x => zeros (a x - b x) := by
  have hh (m n : ℕ) :
      ((List.range m).flatMap fun j => if j < n then [] else [false]) = zeros (m - n) := by
    induction m with
    | zero => simp [zeros]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      split
      · rename_i h
        simp [show m - n = 0 by omega, show m + 1 - n = 0 by omega, zeros]
      · rename_i h
        rw [show m + 1 - n = (m - n) + 1 by omega]
        simp only [zeros, List.replicate_add, List.replicate_one]
  have hc : IsPolyTime fun s => decide ((firstFrame s).length < b (afterFrame s)) := by
    simpa only [Function.comp_def, encodedLength, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat] using
      polyNatLt (polyFirstFrame.comp polyEncodedLength) (polyAfterFrame.comp hb)
  have hbody : IsPolyTime fun s =>
      if (firstFrame s).length < b (afterFrame s) then [] else [false] := by
    simpa only [decide_eq_true_eq] using polyIte hc (polyConst []) (polyConst [false])
  simpa only [hh] using polyLoop (f := fun x j => if j < b x then [] else [false]) ha hbody

-- Keep the vertex and endpoint counts unary inside the frames, so their lengths
-- can serve as the bounds of the enumeration loops.
private def row (e : Edge) : Bits := delimit (zeros e.1) ++ zeros e.2

private def rows (es : List Edge) : Bits := (es.map (delimit ∘ row)).flatten

private def graphStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def framedGraph : Bits → Bits := scan graphStep (fun _ => []) none

private theorem framedGraph_encodeE (n : ℕ) (es : List Edge) :
    framedGraph (encodeE n es) = delimit (zeros n) ++ rows es := by
  let run := scan graphStep (fun _ => [])
  have hN (v : ℕ) (r : Bits) :
      run none (List.replicate v true ++ false :: r) =
        delimit (zeros v) ++ run (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      simp only [zeros, List.replicate_succ, List.cons_append, run, scan, graphStep] at ih ⊢
      exact congrArg (([true, false] : Bits) ++ ·) ih
  have hR (v : ℕ) (r : Bits) :
      run (some true) (List.replicate v true ++ false :: r) =
        delimit (zeros v) ++ run (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change [true, false] ++ run (some true) (List.replicate v true ++ false :: r) = _
      exact congrArg (([true, false] : Bits) ++ ·) ih
  have hL (v : ℕ) (r p q : Bits) (hs : run (some true) r = delimit p ++ q) :
      run (some false) (List.replicate v true ++ false :: r) =
        delimit (delimit (zeros v) ++ p) ++ q := by
    induction v with
    | zero =>
      change [true, false] ++ run (some true) r = _
      rw [hs]
      rfl
    | succ v ih =>
      change [true, true, true, false] ++
        run (some false) (List.replicate v true ++ false :: r) = _
      rw [ih]
      rfl
  rw [encodeE_eq, framedGraph]
  change run none _ = _
  rw [hN]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have hcons : edgeBits ((a, b) :: es) =
        List.replicate a true ++ false :: (List.replicate b true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hcons, hL _ _ _ _ (hR _ _), ih]
    rfl

private def vertexCount (x : Bits) := (firstFrame x).length

private def rowCount (x : Bits) := (marks [false] (afterFrame x)).length

private def indexedRow (x : Bits) (i : ℕ) :=
  frameAt (bitEncode i) (afterFrame x)

private def readRow (x : Bits) (i : ℕ) : Edge :=
  ((firstFrame (indexedRow x i)).length, (afterFrame (indexedRow x i)).length)

private theorem vertexCount_frame (n : ℕ) (es : List Edge) :
    vertexCount (delimit (zeros n) ++ rows es) = n := by
  simp [vertexCount, zeros]

private theorem rowCount_frame (n : ℕ) (es : List Edge) :
    rowCount (delimit (zeros n) ++ rows es) = es.length := by
  simp only [rowCount, afterFrame_delimit, rows, ← List.map_map, marks_frames, List.length_map,
    List.flatten_replicate_singleton, List.length_replicate]

private theorem readRow_frame {n : ℕ} {es : List Edge} {i : ℕ} (hi : i < es.length) :
    readRow (delimit (zeros n) ++ rows es) i = es[i] := by
  have hj : i < (es.map row).length := by simpa using hi
  simp only [readRow, indexedRow, afterFrame_delimit, rows, ← List.map_map, frameAt,
    undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    List.getD_eq_getElem _ _ hj, List.getElem_map, row, firstFrame_delimit, afterFrame_delimit,
    zeros, List.length_replicate]

private theorem paths_append (d : ℕ) (ts us : List Triple) :
    paths d (ts ++ us) = paths d ts ++ paths (d + 6 * ts.length) us := by
  induction ts generalizing d with
  | nil => simp [paths]
  | cons t ts ih =>
    simp only [List.cons_append, paths, ih, List.length_cons, List.append_assoc]
    rw [show d + 6 * (ts.length + 1) = d + 6 + 6 * ts.length by omega]

private theorem paths_range (d m w : ℕ) (f : ℕ → List Triple) (h : ∀ i, (f i).length = w) :
    paths d ((List.range m).flatMap f) =
      (List.range m).flatMap (fun i => paths (d + 6 * w * i) (f i)) := by
  have hlen (j : ℕ) : ((List.range j).flatMap f).length = w * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih, h, Nat.mul_succ]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, paths_append, hlen, ih, Nat.mul_assoc]

open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Unary (f : Bits → ℕ) : Prop := IsPolyTime fun x => zeros (f x)

private theorem unaryConst (n : ℕ) : Unary fun _ => n := polyConst _

private theorem unaryVertexCount : Unary vertexCount := polyZerosLength polyFirstFrame

private theorem unaryRowCount : Unary rowCount :=
  polyZerosLength (polyAfterFrame.comp (polyBlocks _ _ _))

private theorem encodeEdges_append (es fs : List Edge) :
    bitEncode (es ++ fs) = bitEncode es ++ bitEncode fs := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem encodeEdges_flatMap {α : Type} (xs : List α) (f : α → List Edge) :
    bitEncode (xs.flatMap f) = xs.flatMap (fun x => bitEncode (f x)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem polyEncodeEdges_append {es fs : Bits → List Edge}
    (he : IsPolyTime fun x => bitEncode (es x)) (hf : IsPolyTime fun x => bitEncode (fs x)) :
    IsPolyTime fun x => bitEncode (es x ++ fs x) := by
  simpa only [encodeEdges_append] using polyAppend he hf

private theorem polyEdge {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => bitEncode (a x, b x) :=
  polyPack (polyNumber ha) (polyNumber hb)

private theorem polyEdge_cons {a b : Bits → ℕ} {es : Bits → List Edge}
    (ha : Unary a) (hb : Unary b) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode ((a x, b x) :: es x) := by
  simpa only [bitEncode_cons, Function.comp_def] using
    polyAppend ((polyEdge ha hb).comp polyDelimit) he

private theorem polyPath {d a b : Bits → ℕ} (hd : Unary d) (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => bitEncode (path (d x) (a x) (b x)) := by
  have hs := polyUnaryAdd hd (unaryConst 1)
  exact polyEdge_cons ha hd (polyEdge_cons hd hs (polyEdge_cons hb hs (polyConst [])))

private theorem polyTrianglePaths {d a b c : Bits → ℕ}
    (hd : Unary d) (ha : Unary a) (hb : Unary b) (hc : Unary c) :
    IsPolyTime fun x => bitEncode (trianglePaths (d x) (a x, b x, c x)) := by
  exact polyEncodeEdges_append
    (polyEncodeEdges_append (polyPath hd ha hb) (polyPath (polyUnaryAdd hd (unaryConst 2)) hb hc))
    (polyPath (polyUnaryAdd hd (unaryConst 4)) hc ha)

private theorem unaryColorVertex {v : Bits → ℕ} (hv : Unary v) (j : ℕ) :
    Unary fun x => colorVertex (v x) j :=
  polyUnaryAdd (polyUnaryAdd (polyUnaryMul (unaryConst 3) hv) (unaryConst j)) (unaryConst 1)

private def vertexPathsCode (x : Bits) : Bits :=
  (List.range (vertexCount x)).flatMap fun i =>
    bitEncode (trianglePaths (3 * vertexCount x + 1 + 6 * i) (vertexTriangle i))

private theorem polyVertexPathsCode : IsPolyTime vertexPathsCode := by
  have hi := polyZerosLength polyFirstFrame
  have hn := polyAfterFrame.comp unaryVertexCount
  apply polyLoop unaryVertexCount
  exact polyTrianglePaths
    (polyUnaryAdd (polyUnaryAdd (polyUnaryMul (unaryConst 3) hn) (unaryConst 1))
      (polyUnaryMul (unaryConst 6) hi))
    (unaryColorVertex hi 0) (unaryColorVertex hi 1) (unaryColorVertex hi 2)

private def rowPathsCode (x : Bits) : Bits :=
  (List.range (rowCount x)).flatMap fun i =>
    bitEncode (paths (3 * vertexCount x + 1 + 6 * vertexCount x + 18 * i)
      (edgeTriangles (readRow x i)))

private theorem polyRowPathsCode : IsPolyTime rowPathsCode := by
  have hi := polyZerosLength polyFirstFrame
  have hn := polyAfterFrame.comp unaryVertexCount
  have hr : IsPolyTime fun s => indexedRow (afterFrame s) (firstFrame s).length :=
    polyFrameAt (polyFirstFrame.comp polyEncodedLength) (polyAfterFrame.comp polyAfterFrame)
  have hu := polyZerosLength (hr.comp polyFirstFrame)
  have hv := polyZerosLength (hr.comp polyAfterFrame)
  have hd := polyUnaryAdd
    (polyUnaryAdd (polyUnaryAdd (polyUnaryMul (unaryConst 3) hn) (unaryConst 1))
      (polyUnaryMul (unaryConst 6) hn))
    (polyUnaryMul (unaryConst 18) hi)
  have hd' := polyUnaryAdd hd (unaryConst 6)
  have hd'' := polyUnaryAdd hd' (unaryConst 6)
  apply polyLoop unaryRowCount
  simpa only [paths, edgeTriangles, List.append_nil, Function.comp_def, readRow] using
    polyEncodeEdges_append
      (polyTrianglePaths hd (unaryConst 0) (unaryColorVertex hu 0) (unaryColorVertex hv 0))
      (polyEncodeEdges_append
        (polyTrianglePaths hd' (unaryConst 0) (unaryColorVertex hu 1) (unaryColorVertex hv 1))
        (polyTrianglePaths hd'' (unaryConst 0) (unaryColorVertex hu 2) (unaryColorVertex hv 2)))

private def colorEdgesCode (x : Bits) : Bits := vertexPathsCode x ++ rowPathsCode x

private theorem polyColorEdgesCode : IsPolyTime colorEdgesCode :=
  polyAppend polyVertexPathsCode polyRowPathsCode

private theorem colorEdgesCode_frame (n : ℕ) (es : List Edge) :
    colorEdgesCode (delimit (zeros n) ++ rows es) = bitEncode (colorEdges n es) := by
  let x := delimit (zeros n) ++ rows es
  have hw : (List.range es.length).map (readRow x) = es := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simpa only [List.getElem_map, List.getElem_range] using readRow_frame (n := n) hj
  have hflat : (List.range es.length).flatMap (edgeTriangles ∘ readRow x) =
      es.flatMap edgeTriangles :=
    (List.flatMap_map (readRow x) edgeTriangles _).symm.trans (congrArg _ hw)
  have hvertices : ((List.range n).flatMap fun i => [vertexTriangle i]) =
      (List.range n).map vertexTriangle := by
    simpa only [List.flatMap_singleton'] using
      (List.flatMap_map vertexTriangle (fun t => [t]) (List.range n)).symm
  change colorEdgesCode x = _
  simp only [colorEdgesCode, vertexPathsCode, rowPathsCode, colorEdges,
    show vertexCount x = n from vertexCount_frame _ _,
    show rowCount x = es.length from rowCount_frame _ _, triangles, paths_append,
    List.length_map, List.length_range, encodeEdges_append]
  rw [← hvertices, ← hflat, paths_range _ _ 1 _ (fun _ => rfl),
    paths_range _ _ 3 _ (fun _ => rfl)]
  simp only [Nat.mul_one, encodeEdges_flatMap, Function.comp_apply, paths, List.append_nil]

/-! ### Polynomial-time emission of the arrangement instance -/

private def paddedPairs (N : ℕ) : List Edge := (List.range N).product (List.range N)

private theorem polyPairs {N : Bits → ℕ} {f : Bits → Edge → Bits} (hN : Unary N)
    (hf : IsPolyTime fun s => f (afterFrame (afterFrame s))
      ((firstFrame (afterFrame s)).length, (firstFrame s).length)) :
    IsPolyTime fun x => (paddedPairs (N x)).flatMap (f x) := by
  have h := polyLoop (f := fun x i => (List.range (N x)).flatMap fun j => f x (i, j)) hN
    (polyLoop (n := fun x => N (afterFrame x))
      (f := fun s j => f (afterFrame s) ((firstFrame s).length, j)) (polyAfterFrame.comp hN) hf)
  simpa only [paddedPairs, List.product, List.flatMap_assoc, List.flatMap_map,
    Function.comp_apply] using h

private def base (x : Bits) : ℕ := 3 * vertexCount x + 1 + 6 * (vertexCount x + 3 * rowCount x)

private def triangleCount (x : Bits) : ℕ := vertexCount x + 3 * rowCount x

private def padding (x : Bits) : ℕ := base x * (9 * triangleCount x) + 1

private def numVertices (x : Bits) : ℕ := base x + padding x

private def objective (x : Bits) : ℕ := padding x * (8 * triangleCount x)

private theorem unaryTriangleCount : Unary triangleCount :=
  polyUnaryAdd unaryVertexCount (polyUnaryMul (unaryConst 3) unaryRowCount)

private theorem unaryBase : Unary base :=
  polyUnaryAdd (polyUnaryAdd (polyUnaryMul (unaryConst 3) unaryVertexCount) (unaryConst 1))
    (polyUnaryMul (unaryConst 6) unaryTriangleCount)

private theorem unaryPadding : Unary padding :=
  polyUnaryAdd (polyUnaryMul unaryBase (polyUnaryMul (unaryConst 9) unaryTriangleCount))
    (unaryConst 1)

private theorem unaryNumVertices : Unary numVertices := polyUnaryAdd unaryBase unaryPadding

private theorem unaryObjective : Unary objective :=
  polyUnaryMul unaryPadding (polyUnaryMul (unaryConst 8) unaryTriangleCount)

private def totalWord (x : Bits) : Bits :=
  (paddedPairs (numVertices x)).flatMap fun e => zeros (e.2 - e.1)

private theorem polyTotalWord : IsPolyTime totalWord :=
  polyPairs unaryNumVertices
    (polyUnarySub (polyZerosLength polyFirstFrame)
      (polyNumber (polyZerosLength (polyAfterFrame.comp polyFirstFrame))))

private theorem totalWord_length (x : Bits) :
    (totalWord x).length = cost (upperEdges (numVertices x)) id := by
  let N := numVertices x
  have hset : (paddedPairs N).toFinset = square N := by
    ext e
    rcases e with ⟨a, b⟩
    simp [paddedPairs, square]
  simp only [totalWord, List.length_flatMap, zeros, List.length_replicate]
  have hnd : (paddedPairs N).Nodup := List.nodup_range.product List.nodup_range
  rw [← List.sum_toFinset _ hnd, hset]
  symm
  unfold cost
  calc
    ∑ e ∈ upperEdges N, Nat.dist (id e.1) (id e.2) =
        ∑ e ∈ upperEdges N, (e.2 - e.1) := by
      apply sum_congr rfl
      intro e he
      exact Nat.dist_eq_sub_of_le (mem_upperEdges.mp he).2.2.le
    _ = ∑ e ∈ square N, (e.2 - e.1) := by
      apply sum_subset (fun _ h => (mem_filter.mp h).1)
      intro e he hn
      apply Nat.sub_eq_zero_of_le
      exact Nat.le_of_not_gt fun h => hn (mem_filter.mpr ⟨he, h⟩)

private def decodedEdge (x : Bits) : Edge :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def sameEdge (x y : Bits) : Bool := decide (decodedEdge x = decodedEdge y)

private theorem polySameEdge :
    IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) := by
  have h := IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  simpa only [sameEdge, decodedEdge, Prod.mk.injEq, Bool.decide_and, Function.comp_def] using h

private theorem decodedEdge_eq {x : Bits} {e : Edge} (h : bitDecode x = some e) :
    decodedEdge x = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem anySameEdge_encode (e : Edge) (es : List Edge) :
    anyF sameEdge (bitEncode e) (bitEncode es) = decide (e ∈ es) := by
  rw [anyF_decode (bitDecode_bitEncode es) (Q := fun a => decide (e = a))]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨a, ha, h⟩ => h.symm ▸ ha, fun h => ⟨e, h, rfl⟩⟩
  · intro _ _ h
    rw [sameEdge, decodedEdge_eq h, decodedEdge_eq (bitDecode_bitEncode e)]

private def complementCode (x : Bits) : Bits :=
  (paddedPairs (numVertices x)).flatMap fun e =>
    if e.1 < e.2 then
      if anyF sameEdge (bitEncode e) (colorEdgesCode x) then [] else delimit (bitEncode e)
    else []

private theorem polyComplementCode : IsPolyTime complementCode := by
  have ha := polyZerosLength (polyAfterFrame.comp polyFirstFrame)
  have hb := polyZerosLength polyFirstFrame
  have he := polyEdge ha hb
  have hm := polyAnyF polySameEdge he ((polyAfterFrame.comp polyAfterFrame).comp polyColorEdgesCode)
  have hlt : IsPolyTime fun s =>
      decide ((firstFrame (afterFrame s)).length < (firstFrame s).length) := by
    simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat, Function.comp_def] using
      polyNatLt (polyNumber ha) (polyNumber hb)
  apply polyPairs unaryNumVertices
  simpa only [decide_eq_true_eq, Function.comp_def] using
    polyIte hlt (polyIte hm (polyConst []) (he.comp polyDelimit)) (polyConst [])

private theorem complementCode_spec (x : Bits) (es : List Edge)
    (h : colorEdgesCode x = bitEncode es) :
    complementCode x = bitEncode (complementList (numVertices x) es.toFinset) := by
  simp only [complementCode, h, anySameEdge_encode]
  simp only [complementList, paddedPairs, bitEncode_eq_flatMap, List.mem_toFinset]
  generalize (List.range (numVertices x)).product (List.range (numVertices x)) = ps
  induction ps with
  | nil => rfl
  | cons e ps ih =>
    simp at ih
    by_cases h₁ : e.1 < e.2 <;> by_cases h₂ : e ∈ es <;> simp [h₁, h₂, ih]

private def emitArrangement (x : Bits) : Bits :=
  if (totalWord x).length < objective x then
    bitEncode ((1, [(0, 0)], 0) : MinimumLinearArrangementInstance)
  else delimit (bitEncode (numVertices x)) ++
    (delimit (complementCode x) ++ bitEncode ((totalWord x).length - objective x))

private theorem polyEmitArrangement : IsPolyTime emitArrangement := by
  have ht := polyEncodedLength
  have h := polyTotalWord.comp ht
  have hk := polyNumber unaryObjective
  have hlt : IsPolyTime fun x => decide ((totalWord x).length < objective x) := by
    simpa only [Function.comp_def, encodedLength, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat] using polyNatLt h hk
  unfold emitArrangement
  simpa only [decide_eq_true_eq] using
    polyIte hlt (polyConst (bitEncode ((1, [(0, 0)], 0) : MinimumLinearArrangementInstance)))
      (polyPack (polyNumber unaryNumVertices) (polyPack polyComplementCode
        (polyNumber (polyUnarySub (polyZerosLength polyTotalWord) hk))))

private theorem emitArrangement_spec {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    emitArrangement (framedGraph (encodeE n es)) = bitEncode
      (arrangementOfCut (baseCount n es) (colorEdges n es).toFinset (cutBound n es)) := by
  rw [framedGraph_encodeE]
  let x := delimit (zeros n) ++ rows es
  have hcard : (colorEdges n es).toFinset.card = 9 * (n + 3 * es.length) := by
    rw [List.toFinset_card_of_nodup (colorEdges_good hb).1, colorEdges, paths_length,
      triangles_length]
  have hbase : base x = baseCount n es := by
    simp only [x, base, baseCount, vertexCount_frame, rowCount_frame]
  have ht : triangleCount x = n + 3 * es.length := by
    simp only [x, triangleCount, vertexCount_frame, rowCount_frame]
  have hp : padding x = baseCount n es * (colorEdges n es).toFinset.card + 1 := by
    rw [padding, hbase, ht, hcard]
  have hn : numVertices x = baseCount n es + padding x := by rw [numVertices, hbase]
  have hk : objective x = padding x * cutBound n es := by rw [objective, ht, cutBound]
  change emitArrangement x = _
  rw [emitArrangement, totalWord_length, complementCode_spec _ _ (colorEdgesCode_frame n es),
    hn, hk, hp, arrangementOfCut]
  split <;> rename_i h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
    rfl

end Helpers

/-- **SAT reduces to MINIMUM LINEAR ARRANGEMENT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM LINEAR ARRANGEMENT. -/
public theorem satDec_polyManyOneRed_minimumLinearArrangement :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumLinearArrangementDec
    := by
  let f : List Bool → List Bool := emitArrangement ∘ framedGraph
  have hf : ComplexityTheory.IsPolyTime f :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan _ _ _).comp polyEmitArrangement
  refine ⟨f ∘ Cslib.Complexity.Karp.reduceCol, Cslib.Complexity.Karp.isPolyTime_reduceCol.comp hf,
    fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  change _ = minimumLinearArrangementDec
    (emitArrangement (framedGraph (Cslib.Complexity.Karp.reduceCol x)))
  rw [hx, emitArrangement_spec (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)]
  exact arrangementOfColor_correct hb

end MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement
