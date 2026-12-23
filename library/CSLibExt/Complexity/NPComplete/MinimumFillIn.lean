/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Encoding
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to MINIMUM FILL-IN

Reduce from minimum linear arrangement. Make the rows and the columns two cliques.
Each edge has one column per row, initially joined to that row. The two endpoint
columns also see the opposite endpoint. In a chordal completion the rows have nested
neighborhoods across the cut, so each column must contain an initial segment of a
common row order. For each edge the two extra incidences change the cost of filling
these segments by the distance between its endpoints minus two.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

open Finset
open MinimumLinearArrangement (MinimumLinearArrangementFeasible minimumLinearArrangementDec)
open Cslib.Algorithms.Lean.MinimumFill (aug_adj)

private abbrev Edge := ℕ × ℕ
private abbrev Col := Edge × ℕ

/-! ### Removing isolated vertices -/

private theorem filter_dist (t : ℕ → Bool) (l : List ℕ) {a b : ℕ} (ha : t a) (hb : t b) :
    Nat.dist ((l.filter t).idxOf a) ((l.filter t).idxOf b) ≤
      Nat.dist (l.idxOf a) (l.idxOf b) := by
  have aux (x : ℕ) (hx : t x) (m : List ℕ) : (m.filter t).idxOf x ≤ m.idxOf x := by
    induction m with
    | nil => exact le_rfl
    | cons y m ih =>
      by_cases h : y = x
      · simp [h, hx]
      · cases hy : t y <;> simp [hy, List.idxOf_cons_ne _ h] <;> omega
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have h₁ := aux a ha l
    have h₂ := aux b hb l
    unfold Nat.dist at *
    by_cases hx : x = a
    · subst x
      by_cases h : a = b
      · simp [h]
      · simp [ha, List.idxOf_cons_ne _ h]; omega
    by_cases hy : x = b
    · subst x
      simp [hb, List.idxOf_cons_ne _ hx]; omega
    cases h : t x <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      List.idxOf_cons_ne _ hx, List.idxOf_cons_ne _ hy] <;> omega

-- Keep the active vertices in their current order, relabel them and append all unused labels.
private theorem relabel {l : List ℕ} (hl : l.Nodup) (s : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (hf : ∀ x ∈ s, f x < n) (hi : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    ∃ q : List ℕ, q.Perm (List.range n) ∧ ∀ x ∈ s, x ∈ l → ∀ y ∈ s, y ∈ l →
      Nat.dist (q.idxOf (f x)) (q.idxOf (f y)) ≤ Nat.dist (l.idxOf x) (l.idxOf y) := by
  let t := fun x => decide (x ∈ s)
  let u := l.filter t
  let v := u.map f
  have mem (x) : x ∈ u ↔ x ∈ l ∧ x ∈ s := by simp [u, t]
  have hu : u.Nodup := hl.filter t
  have hv : v.Nodup := hu.map_on fun x hx y hy => hi x ((mem x).mp hx).2 y ((mem y).mp hy).2
  let q := v ++ (List.range n).filter (fun x => decide (x ∉ v))
  have hq : q.Nodup := by
    refine List.nodup_append.mpr ⟨hv, List.nodup_range.filter _, ?_⟩
    rintro x hx y hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have pos (x) (hx : x ∈ s) (hxl : x ∈ l) : q.idxOf (f x) = u.idxOf x := by
    have hm := (mem x).mpr ⟨hxl, hx⟩
    rw [show q = v ++ _ from rfl, List.idxOf_append_of_mem (List.mem_map_of_mem hm)]
    have hlt : u.idxOf x < v.length := by simpa [v] using List.idxOf_lt_length_of_mem hm
    simpa [v, List.getElem_idxOf] using hv.idxOf_getElem _ hlt
  refine ⟨q, (List.perm_ext_iff_of_nodup hq List.nodup_range).mpr ?_, ?_⟩
  · intro x
    simp only [q, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    have h : x ∈ v → x < n := by
      intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hf y ((mem y).mp hy).2
    tauto
  · intro x hx hxl y hy hyl
    rw [pos x hx hxl, pos y hy hyl]
    exact filter_dist t l (decide_eq_true hx) (decide_eq_true hy)

private def labels (E : List Edge) := E.flatMap fun e => [e.1, e.2]

-- Only first occurrences index active rows. Four spare rows keep the per-edge
-- overhead nonnegative, even for an empty edge list.
private def size (E : List Edge) := (labels E ++ [0, 0, 0, 0]).length

private def cost (E : List Edge) (p : ℕ → ℕ) :=
  (E.map fun e => Nat.dist (p e.1) (p e.2)).sum

private theorem endpoints {E : List Edge} {e : Edge} (he : e ∈ E) :
    e.1 ∈ labels E ∧ e.2 ∈ labels E := by
  exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

private theorem small {E : List Edge} {x : ℕ} (hx : x ∈ labels E) :
    (labels E).idxOf x < size E := by
  have := List.idxOf_lt_length_of_mem hx
  simp [size]; omega

private theorem cost_le {E : List Edge} {p q : ℕ → ℕ}
    (h : ∀ e ∈ E, Nat.dist (p e.1) (p e.2) ≤ Nat.dist (q e.1) (q e.2)) :
    cost E p ≤ cost E q := by
  unfold cost
  induction E with
  | nil => exact le_rfl
  | cons e es ih =>
    exact Nat.add_le_add (h _ (.head _)) (ih fun x hx => h x (.tail _ hx))

private theorem compress {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K)) :
    MinimumLinearArrangementFeasible (n, E, K) ↔
    ∃ l : List ℕ, l.Perm (List.range (size E)) ∧ cost E (l.idxOf ∘ (labels E).idxOf) ≤ K := by
  have bound (x) (hx : x ∈ labels E) : x < n := by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    have h := hw.2 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2.1
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨q, hq, hd⟩ := relabel (hl.nodup_iff.mpr List.nodup_range) (labels E)
      (labels E).idxOf (size E) (fun _ hx => small hx) (fun _ hx _ _ => (List.idxOf_inj hx).mp)
    refine ⟨q, hq, (cost_le (q := l.idxOf) ?_).trans h⟩
    intro e he
    have mem (x) (hx : x ∈ labels E) := hl.mem_iff.mpr (List.mem_range.mpr (bound x hx))
    exact hd _ (endpoints he).1 (mem _ (endpoints he).1) _ (endpoints he).2 (mem _ (endpoints he).2)
  · rintro ⟨l, hl, h⟩
    let f := fun (x : ℕ) => (labels E)[x]?.getD 0
    have inv (x) (hx : x ∈ labels E) : f ((labels E).idxOf x) = x := by
      simp [f, List.getElem?_idxOf hx]
    obtain ⟨q, hq, hd⟩ := relabel (hl.nodup_iff.mpr List.nodup_range)
      ((labels E).map (labels E).idxOf) f n (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rw [inv a ha]; exact bound a ha) (by
        intro x hx y hy he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        rw [inv a ha, inv b hb] at he
        rw [he])
    refine ⟨q, hq, (cost_le (p := q.idxOf) ?_).trans h⟩
    intro e he
    obtain ⟨ha, hb⟩ := endpoints he
    have mem (x) (hx : x ∈ labels E) := hl.mem_iff.mpr (List.mem_range.mpr (small hx))
    simpa only [Function.comp_apply, inv _ ha, inv _ hb] using
      hd _ (List.mem_map_of_mem ha) (mem _ ha) _ (List.mem_map_of_mem hb) (mem _ hb)

/-! ### Counting the missing incidences in one edge block -/

private def mate (a b v : ℕ) := if v = a then b else if v = b then a else v

private def missing (l : List ℕ) (v w u : ℕ) : Bool :=
  decide (l.idxOf u ≤ max (l.idxOf v) (l.idxOf w) ∧ u ≠ v ∧ u ≠ w)

-- Reindex by position as in the private sum_idxOf in MinimumLinearArrangement.
private theorem position_sum {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) (f : ℕ → ℕ) :
    (∑ v ∈ range n, f (l.idxOf v)) = ∑ i ∈ range n, f i := by
  have len : l.length = n := hl.length_eq.trans List.length_range
  have mem (v) : v ∈ l ↔ v ∈ range n := hl.mem_iff.trans (List.mem_range.trans mem_range.symm)
  refine sum_bij (fun v _ => l.idxOf v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    rw [mem_range, ← len]
    exact List.idxOf_lt_length_of_mem ((mem v).mpr hv)
  · exact fun v hv _ _ => (List.idxOf_inj ((mem v).mpr hv)).mp
  · intro i hi
    have hi' : i < l.length := by rw [len]; exact mem_range.mp hi
    exact ⟨l[i], (mem _).mp (List.getElem_mem hi'),
      (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem i hi'⟩

private def fillCount (n : ℕ) (l : List ℕ) (v w : ℕ) :=
  ((range n).filter fun u => missing l v w u).card

private theorem column_count {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n))
    {v w : ℕ} (hv : v < n) (hw : w < n) :
    fillCount n l v w + (if v = w then 0 else 1) = max (l.idxOf v) (l.idxOf w) := by
  let k := max (l.idxOf v) (l.idxOf w)
  let S := (range n).filter fun u => l.idxOf u ≤ k
  have bound (u) (hu : u < n) : l.idxOf u < n := by
    simpa [hl.length_eq] using List.idxOf_lt_length_of_mem (hl.mem_iff.mpr (List.mem_range.mpr hu))
  have hk : k < n := max_lt (bound _ hv) (bound _ hw)
  have card : S.card = k + 1 := by
    have h : (range n).filter (fun i => i ≤ k) = range (k + 1) := by
      ext i; simp; omega
    calc
      S.card = ∑ u ∈ range n, if l.idxOf u ≤ k then 1 else 0 := by
        rw [← sum_filter]; simp [S]
      _ = ∑ i ∈ range n, if i ≤ k then 1 else 0 :=
        position_sum hl (fun i => if i ≤ k then 1 else 0)
      _ = k + 1 := by rw [← sum_filter, h]; simp
  have eq : fillCount n l v w = ((S.erase v).erase w).card := by
    unfold fillCount
    congr 1
    ext u
    simp [S, k, missing]; tauto
  have mv : v ∈ S := mem_filter.mpr ⟨mem_range.mpr hv, le_max_left _ _⟩
  have mw : w ∈ S := mem_filter.mpr ⟨mem_range.mpr hw, le_max_right _ _⟩
  have h₁ := card_erase_add_one mv
  rw [eq]
  change _ = k
  split
  · rename_i h
    rw [← h, erase_idem]; omega
  · rename_i h
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨Ne.symm h, mw⟩)
    omega

private def overhead (n : ℕ) := n * (n - 1) / 2 - 2

private theorem block_count {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) (hn : 4 ≤ n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (∑ v ∈ range n, fillCount n l v (mate a b v)) =
      overhead n + Nat.dist (l.idxOf a) (l.idxOf b) := by
  have point (v) (hv : v ∈ range n) :
      fillCount n l v (mate a b v) + (if v = a then 1 else 0) + (if v = b then 1 else 0) =
      l.idxOf v + (if v = a then l.idxOf b - l.idxOf a else 0) +
        (if v = b then l.idxOf a - l.idxOf b else 0) := by
    by_cases h : v = a
    · subst v
      have := column_count hl ha hb
      simp [mate, hne] at *; omega
    by_cases h' : v = b
    · subst v
      have := column_count hl hb ha
      simp [mate, h] at *; omega
    simpa [mate, h, h'] using column_count hl (mem_range.mp hv) (mem_range.mp hv)
  have h := sum_congr rfl point
  have total : (∑ v ∈ range n, l.idxOf v) = n * (n - 1) / 2 :=
    (position_sum hl id).trans (sum_range_id n)
  simp only [sum_add_distrib, sum_ite_eq', mem_range, ha, hb, ↓reduceIte, total] at h
  have := Nat.mul_le_mul hn (show 3 ≤ n - 1 by omega)
  unfold overhead Nat.dist
  omega

/-! ### The two cliques and the cross edges -/

private def columns (E : List Edge) := E ×ˢ List.range (size E)

private def other (E : List Edge) (c : Col) :=
  mate ((labels E).idxOf c.1.1) ((labels E).idxOf c.1.2) c.2

private def number (E : List Edge) (c : Col) := size E + (columns E).idxOf c

private def order (E : List Edge) := size E + (columns E).length

private def inside (E : List Edge) : List Edge :=
  ((List.range (order E)) ×ˢ (List.range (order E))).filter fun e =>
    decide (e.1 < e.2 ∧ (e.1 < size E ↔ e.2 < size E))

private def cross (E : List Edge) (p : Col → ℕ → Bool) : List Edge :=
  (columns E).flatMap fun c =>
    ((List.range (size E)).filter (p c)).map fun u => (u, number E c)

private def initial (E : List Edge) (c : Col) (u : ℕ) := decide (u = c.2 ∨ u = other E c)

private def additions (E : List Edge) (l : List ℕ) :=
  cross E fun c => missing l c.2 (other E c)

private abbrev graph (E : List Edge) (K : ℕ) : MinimumFillInInstance :=
  (order E, inside E ++ cross E (initial E), E.length * overhead (size E) + K)

variable {E : List Edge} {K : ℕ} {c : Col} {u v : ℕ}

private theorem column_bounds (hc : c ∈ columns E) :
    c.2 < size E ∧ other E c < size E := by
  obtain ⟨he, hv⟩ := List.mem_product.mp hc
  have h := List.mem_range.mp hv
  refine ⟨h, ?_⟩
  unfold other mate
  split_ifs
  · exact small (endpoints he).2
  · exact small (endpoints he).1
  · exact h

private theorem number_bounds (hc : c ∈ columns E) :
    size E ≤ number E c ∧ number E c < order E :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.idxOf_lt_length_of_mem hc) _⟩

private theorem number_inj {d : Col} (hc : c ∈ columns E) (h : number E c = number E d) :
    c = d := (List.idxOf_inj hc).mp (Nat.add_left_cancel h)

private theorem columns_nodup (h : E.Nodup) : (columns E).Nodup :=
  h.product List.nodup_range

private theorem column_of_number (h : E.Nodup) (hv : v < order E) (hv' : size E ≤ v) :
    ∃ c ∈ columns E, number E c = v := by
  have hi : v - size E < (columns E).length := by unfold order at hv; omega
  refine ⟨_, List.getElem_mem hi, ?_⟩
  rw [number, (columns_nodup h).idxOf_getElem _ hi, Nat.add_sub_of_le hv']

private theorem mem_inside : (u, v) ∈ inside E ↔
    u < order E ∧ v < order E ∧ u < v ∧ (u < size E ↔ v < size E) := by
  simp [inside, List.mem_product, and_assoc]

private theorem mem_cross {p : Col → ℕ → Bool} :
    (u, v) ∈ cross E p ↔ ∃ c ∈ columns E, u < size E ∧ p c u ∧ number E c = v := by
  simp [cross, List.mem_flatMap, List.mem_map, and_assoc]

private theorem cross_bounds {p : Col → ℕ → Bool} (h : (u, v) ∈ cross E p) :
    u < size E ∧ size E ≤ v ∧ v < order E := by
  obtain ⟨d, hd, hu, _, rfl⟩ := mem_cross.mp h
  exact ⟨hu, number_bounds hd⟩

private theorem cross_at {p : Col → ℕ → Bool} (hc : c ∈ columns E) (hu : u < size E) :
    (u, number E c) ∈ cross E p ↔ p c u := by
  refine ⟨fun h => ?_, fun h => mem_cross.mpr ⟨c, hc, hu, h, rfl⟩⟩
  obtain ⟨d, hd, _, h, he⟩ := mem_cross.mp h
  exact number_inj hd he ▸ h

private theorem cross_nodup (h : E.Nodup) (p : Col → ℕ → Bool) : (cross E p).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_range.filter _).map
    (fun _ _ he => (Prod.mk.inj he).1), (columns_nodup h).pairwise_of_forall_ne ?_⟩
  intro c hc d _ hne z hz hz'
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
  obtain ⟨y, _, he⟩ := List.mem_map.mp hz'
  exact hne (number_inj hc (Prod.mk.inj he.symm).2)

private theorem edge_bounds (h : (u, v) ∈ (graph E K).2.1) : u < v ∧ v < order E := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨(mem_inside.mp h).2.2.1, (mem_inside.mp h).2.1⟩
  · obtain ⟨hu, hv, hv'⟩ := cross_bounds h
    exact ⟨lt_of_lt_of_le hu hv, hv'⟩

private theorem graph_wellFormed (h : E.Nodup) : WellFormed (graph E K) := by
  constructor
  · refine List.nodup_append.mpr ⟨(List.nodup_range.product List.nodup_range).filter _,
      cross_nodup h _, ?_⟩
    rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨a, b, _⟩ := cross_bounds hv
    exact not_lt.mpr b ((mem_inside.mp hu).2.2.2.mp a)
  · rintro ⟨u, v⟩ huv
    obtain ⟨lt, hv⟩ := edge_bounds huv
    exact ⟨lt.trans hv, hv, lt.ne, fun h' => lt.asymm (edge_bounds h').1⟩

private theorem edge_at (hc : c ∈ columns E) (hu : u < size E) :
    (u, number E c) ∈ (graph E K).2.1 ↔ u = c.2 ∨ u = other E c := by
  have h := (number_bounds hc).1
  simp [mem_inside, hu, not_lt.mpr h, cross_at hc hu, initial]

private theorem additions_legal (l : List ℕ) (h : (u, v) ∈ additions E l) :
    u < order E ∧ v < order E ∧ u ≠ v ∧ (v, u) ∉ additions E l ∧
      (v, u) ∉ (graph E K).2.1 ∧ (u, v) ∉ (graph E K).2.1 := by
  obtain ⟨hu, hv, hv'⟩ := cross_bounds h
  have lt := lt_of_lt_of_le hu hv
  refine ⟨lt.trans hv', hv', lt.ne, fun h' => not_lt.mpr hv (cross_bounds h').1,
    fun h' => lt.asymm (edge_bounds h').1, ?_⟩
  obtain ⟨c, hc, _, hm, rfl⟩ := mem_cross.mp h
  rw [edge_at hc hu]
  exact not_or.mpr (of_decide_eq_true hm).2

private theorem filter_length (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((range n).filter fun x => p x).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p), List.toFinset_filter,
    List.toFinset_range]

private theorem additions_length {l : List ℕ} (hl : l.Perm (List.range (size E)))
    (h : E.Nodup) (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (additions E l).length =
      E.length * overhead (size E) + cost E (l.idxOf ∘ (labels E).idxOf) := by
  have sum_list {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) (f : α → ℕ) :
      (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
    rw [sum_list_map_count]
    exact sum_congr rfl fun a ha => by rw [List.nodup_iff_count_eq_one.mp hL a
      (List.mem_toFinset.mp ha), one_smul]
  have prod : (columns E).toFinset = E.toFinset ×ˢ range (size E) := by
    ext ⟨e, v⟩; simp [columns, List.mem_product]
  unfold additions cross cost
  rw [List.length_flatMap, sum_list (columns_nodup h), sum_list h, prod, sum_product]
  have per (e) (he : e ∈ E.toFinset) :
      (∑ v ∈ range (size E),
        (((List.range (size E)).filter (missing l v (other E (e, v)))).map
          fun u => (u, number E (e, v))).length) =
        overhead (size E) + Nat.dist (l.idxOf ((labels E).idxOf e.1))
          (l.idxOf ((labels E).idxOf e.2)) := by
    have he' := List.mem_toFinset.mp he
    obtain ⟨ha, hb⟩ := endpoints he'
    have hn : 4 ≤ size E := by simp [size]
    simpa only [List.length_map, filter_length, other, fillCount] using
      block_count hl hn (small ha) (small hb) (fun heq => hne _ he' ((List.idxOf_inj ha).mp heq))
  rw [sum_congr rfl per, sum_add_distrib, sum_const, List.toFinset_card_of_nodup h, smul_eq_mul]
  rfl

/-! ### Perfect elimination and nested neighborhoods -/

private def sees (E A : List Edge) (x : ℕ) (c : Col) : Prop :=
  x = c.2 ∨ x = other E c ∨ (x, number E c) ∈ A ∨ (number E c, x) ∈ A

private theorem across {A : List Edge} {x y : Fin (order E)} (hx : x.val < size E)
    (hc : c ∈ columns E) (hy : number E c = y.val) :
    (GraphAug (graph E K) A).Adj x y ↔ sees E A x.val c := by
  have lt : x.val < y.val := hy ▸ lt_of_lt_of_le hx (number_bounds hc).1
  have ne : x ≠ y := fun h => lt.ne (congrArg Fin.val h)
  have no : (y.val, x.val) ∉ (graph E K).2.1 := fun h => lt.asymm (edge_bounds h).1
  rw [aug_adj, and_iff_right ne]
  change ((x.val, y.val) ∈ (graph E K).2.1 ∨ (y.val, x.val) ∈ (graph E K).2.1 ∨
    (x.val, y.val) ∈ A ∨ (y.val, x.val) ∈ A) ↔ _
  rw [or_iff_right no, ← hy, edge_at hc hx, sees, or_assoc]

private theorem same_side {A : List Edge} {x y : Fin (order E)} (hne : x ≠ y)
    (h : x.val < size E ↔ y.val < size E) : (GraphAug (graph E K) A).Adj x y := by
  rw [aug_adj]
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun he => hne (Fin.ext he)) with lt | gt
  · exact Or.inl (List.mem_append_left _ (mem_inside.mpr ⟨x.isLt, y.isLt, lt, h⟩))
  · exact Or.inr (Or.inl (List.mem_append_left _ (mem_inside.mpr ⟨y.isLt, x.isLt, gt, h.symm⟩)))

private theorem descending {α : Type} [DecidableEq α] (L : List α) (w : α → ℕ) :
    ∃ l : List α, l.Perm L ∧ ∀ x ∈ L, ∀ y ∈ L, l.idxOf x < l.idxOf y → w y ≤ w x := by
  let r := fun x y => decide (w y ≤ w x)
  have perm := List.mergeSort_perm L r
  have pair : (L.mergeSort r).Pairwise fun x y => r x y = true :=
    List.pairwise_mergeSort (fun _ _ _ a b => by simp only [r, decide_eq_true_eq] at *; omega)
      (fun _ _ => by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; omega) L
  refine ⟨_, perm, fun x hx y hy h => ?_⟩
  have i := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr hx)
  have j := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr hy)
  have := List.pairwise_iff_getElem.mp pair _ _ i j h
  simpa only [List.getElem_idxOf, r, decide_eq_true_eq] using this

private theorem completed_at {l : List ℕ} (hc : c ∈ columns E) (hu : u < size E) :
    sees E (additions E l) u c ↔ l.idxOf u ≤ max (l.idxOf c.2) (l.idxOf (other E c)) := by
  have no : (number E c, u) ∉ additions E l := fun h =>
    not_lt.mpr (number_bounds hc).1 (cross_bounds h).1
  rw [sees, or_iff_left no, additions, cross_at hc hu, missing, decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl | h)
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact h.1
  · tauto

private theorem feasible_of_order (h : E.Nodup) (l : List ℕ)
    (hk : (additions E l).length ≤ (graph E K).2.2) : MinimumFillInFeasible (graph E K) := by
  let rank := fun x : Fin (order E) => if x.val < size E then l.idxOf x.val + 1 else 0
  obtain ⟨ord, perm, later⟩ := descending (List.finRange (order E)) rank
  refine ⟨ord, perm, additions E l, cross_nodup h _, hk, ?_, ?_⟩
  · rintro ⟨u, v⟩ huv
    exact additions_legal l huv
  intro x a b hab hxa hxb adjA adjB
  have step (a b : Fin (order E)) (ha : a.val < size E) (hb : ¬b.val < size E)
      (hxa : ord.idxOf x < ord.idxOf a) (adj : (GraphAug (graph E K) (additions E l)).Adj x b) :
      (GraphAug (graph E K) (additions E l)).Adj a b := by
    have le := later x (by simp) a (by simp) hxa
    change (if a.val < size E then l.idxOf a.val + 1 else 0) ≤
      (if x.val < size E then l.idxOf x.val + 1 else 0) at le
    rw [ite_eq_left ha] at le
    split at le
    · rename_i hx
      obtain ⟨c, hc, he⟩ := column_of_number h b.isLt (le_of_not_gt hb)
      rw [across hx hc he, completed_at hc hx] at adj
      rw [across ha hc he, completed_at hc ha]
      exact le_trans (Nat.le_of_succ_le_succ le) adj
    · omega
  by_cases ha : a.val < size E <;> by_cases hb : b.val < size E
  · exact same_side hab (iff_of_true ha hb)
  · exact step a b ha hb hxa adjB
  · exact (step b a hb ha hxb adjA).symm
  · exact same_side hab (iff_of_false ha hb)

-- The earliest vertex on a four-cycle forces a diagonal.
private theorem diagonal {n : ℕ} {G : SimpleGraph (Fin n)} {ord : List (Fin n)}
    (perm : ord.Perm (List.finRange n))
    (peo : ∀ x a b, a ≠ b → ord.idxOf x < ord.idxOf a → ord.idxOf x < ord.idxOf b →
      G.Adj x a → G.Adj x b → G.Adj a b)
    {a b c d : Fin n} (ac : a ≠ c) (bd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    G.Adj a c ∨ G.Adj b d := by
  have diff {x y} (h : G.Adj x y) : ord.idxOf x ≠ ord.idxOf y :=
    fun he => h.ne ((List.idxOf_inj (perm.mem_iff.mpr (List.mem_finRange x))).mp he)
  by_contra! h
  have ha : ¬(ord.idxOf a < ord.idxOf b ∧ ord.idxOf a < ord.idxOf d) :=
    fun lt => h.2 (peo a b d bd lt.1 lt.2 ab da.symm)
  have hb : ¬(ord.idxOf b < ord.idxOf a ∧ ord.idxOf b < ord.idxOf c) :=
    fun lt => h.1 (peo b a c ac lt.1 lt.2 ab.symm bc)
  have hc : ¬(ord.idxOf c < ord.idxOf b ∧ ord.idxOf c < ord.idxOf d) :=
    fun lt => h.2 (peo c b d bd lt.1 lt.2 bc.symm cd)
  have hd : ¬(ord.idxOf d < ord.idxOf a ∧ ord.idxOf d < ord.idxOf c) :=
    fun lt => h.1 (peo d a c ac lt.1 lt.2 da cd.symm)
  have := diff ab
  have := diff bc
  have := diff cd
  have := diff da
  omega

private theorem nested {A : List Edge} {ord : List (Fin (order E))}
    (perm : ord.Perm (List.finRange (order E)))
    (peo : ∀ x a b, a ≠ b → ord.idxOf x < ord.idxOf a → ord.idxOf x < ord.idxOf b →
      (GraphAug (graph E K) A).Adj x a → (GraphAug (graph E K) A).Adj x b →
      (GraphAug (graph E K) A).Adj a b) {d : Col}
    (hu : u < size E) (hv : v < size E) (hc : c ∈ columns E) (hd : d ∈ columns E)
    (huc : sees E A u c) (hvd : sees E A v d) : sees E A u d ∨ sees E A v c := by
  by_cases huv : u = v
  · exact Or.inl (huv.symm ▸ hvd)
  by_cases hcd : c = d
  · exact Or.inl (hcd ▸ huc)
  let x : Fin (order E) := ⟨u, lt_of_lt_of_le hu (Nat.le_add_right _ _)⟩
  let y : Fin (order E) := ⟨v, lt_of_lt_of_le hv (Nat.le_add_right _ _)⟩
  let z : Fin (order E) := ⟨number E d, (number_bounds hd).2⟩
  let w : Fin (order E) := ⟨number E c, (number_bounds hc).2⟩
  have xw : (GraphAug (graph E K) A).Adj x w := (across hu hc rfl).mpr huc
  have yz : (GraphAug (graph E K) A).Adj y z := (across hv hd rfl).mpr hvd
  have xy : (GraphAug (graph E K) A).Adj x y :=
    same_side (fun he => huv (congrArg Fin.val he)) (iff_of_true hu hv)
  have zw : (GraphAug (graph E K) A).Adj z w := same_side
    (fun he => hcd (number_inj hc (congrArg Fin.val he.symm)))
    (iff_of_false (not_lt.mpr (number_bounds hd).1) (not_lt.mpr (number_bounds hc).1))
  have xz : x ≠ z := fun he => (lt_of_lt_of_le hu (number_bounds hd).1).ne (congrArg Fin.val he)
  have yw : y ≠ w := fun he => (lt_of_lt_of_le hv (number_bounds hc).1).ne (congrArg Fin.val he)
  exact (diagonal perm peo xz yw xy yz zw xw.symm).imp
    (across hu hd rfl).mp (across hv hc rfl).mp

private theorem order_of_feasible (h : E.Nodup) (hf : MinimumFillInFeasible (graph E K)) :
    ∃ l : List ℕ, l.Perm (List.range (size E)) ∧ (additions E l).length ≤ (graph E K).2.2 := by
  classical
  obtain ⟨ord, perm, A, nd, hk, _, peo⟩ := hf
  let row := fun u => (columns E).toFinset.filter (sees E A u)
  have mem (x c) : c ∈ row x ↔ c ∈ columns E ∧ sees E A x c := by simp [row]
  obtain ⟨l, hl, sorted⟩ := descending (List.range (size E)) (fun x => (row x).card)
  have mono {x y : ℕ} (hx : x < size E) (hy : y < size E) (le : l.idxOf x ≤ l.idxOf y) :
      row y ⊆ row x := by
    rcases le.eq_or_lt with eq | lt
    · rw [(List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr hx))).mp eq]
    have card := sorted x (List.mem_range.mpr hx) y (List.mem_range.mpr hy) lt
    by_contra nsub
    have rev : row x ⊆ row y := by
      obtain ⟨d, hy', hx'⟩ := Finset.not_subset.mp nsub
      obtain ⟨hd, hyd⟩ := (mem _ _).mp hy'
      intro c hxc
      obtain ⟨hc, hxc'⟩ := (mem _ _).mp hxc
      refine (mem _ _).mpr ⟨hc, ?_⟩
      exact (nested perm peo hx hy hc hd hxc' hyd).resolve_left
        (fun hxd => hx' ((mem _ _).mpr ⟨hd, hxd⟩))
    exact nsub (eq_of_subset_of_card_le rev card).ge
  let orient := fun e : Edge => if e.1 < e.2 then e else e.swap
  have sub : (additions E l).toFinset ⊆ A.toFinset.image orient := by
    rintro ⟨u, v⟩ huv
    obtain ⟨c, hc, hu, hm, rfl⟩ := mem_cross.mp (List.mem_toFinset.mp huv)
    have lt := lt_of_lt_of_le hu (number_bounds hc).1
    obtain ⟨le, ne₁, ne₂⟩ := of_decide_eq_true hm
    obtain ⟨ha, hb⟩ := column_bounds hc
    have hit : c ∈ row u := by
      rcases le_max_iff.mp le with h₁ | h₂
      · exact mono hu ha h₁ ((mem _ _).mpr ⟨hc, Or.inl rfl⟩)
      · exact mono hu hb h₂ ((mem _ _).mpr ⟨hc, Or.inr (Or.inl rfl)⟩)
    rcases ((mem _ _).mp hit).2 with he | he | he | he
    · exact absurd he ne₁
    · exact absurd he ne₂
    · exact mem_image.mpr ⟨_, List.mem_toFinset.mpr he, by simp [orient, lt]⟩
    · exact mem_image.mpr ⟨_, List.mem_toFinset.mpr he, by simp [orient, lt.asymm]⟩
  refine ⟨l, hl, le_trans ?_ hk⟩
  have card := (card_le_card sub).trans card_image_le
  rw [List.toFinset_card_of_nodup (show (additions E l).Nodup from cross_nodup h _),
    List.toFinset_card_of_nodup nd] at card
  exact card

private theorem correct {n : ℕ} (hw : WellFormed (n, E, K)) :
    MinimumLinearArrangementFeasible (n, E, K) ↔ MinimumFillInFeasible (graph E K) := by
  rw [compress hw]
  have eq (l : List ℕ) (hl : l.Perm (List.range (size E))) :
      (additions E l).length ≤ (graph E K).2.2 ↔ cost E (l.idxOf ∘ (labels E).idxOf) ≤ K := by
    rw [additions_length hl hw.1 (fun e he => (hw.2 e he).2.2.1)]
    exact Nat.add_le_add_iff_left
  constructor
  · rintro ⟨l, hl, hk⟩
    exact feasible_of_order hw.1 l ((eq l hl).mpr hk)
  · intro hf
    obtain ⟨l, hl, hk⟩ := order_of_feasible hw.1 hf
    exact ⟨l, hl, (eq l hl).mp hk⟩

/-! ### Polynomial time on the binary encoding -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFilter {L : α → List β} {p : α × β → Bool} (hL : PolyRaw L) (hp : PolyRaw p) :
    PolyRaw (fun a => (L a).filter fun b => p (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p (a, b) then [b] else []) hL
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction L a with
  | nil => rfl
  | cons b bs ih => cases h : p (a, b) <;> simp [h, ih]

private theorem rawProduct {L : α → List β} {M : α → List γ} (hL : PolyRaw L) (hM : PolyRaw M) :
    PolyRaw (fun a => (L a) ×ˢ (M a)) := by
  exact PolyRaw.listFlatMap (f := fun a b => (M a).map fun c => (b, c)) hL
    (PolyRaw.listMap (f := fun q c => (q.2, c)) (PolyRaw.fst.comp hM)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawNatEq : PolyRaw (fun p : ℕ × ℕ => p.1 == p.2) :=
  PolyRaw.natEq.congr fun _ => by simp [beq_eq_decide]

private theorem rawPairEq [BEq α] [BEq β]
    (h₁ : PolyRaw (fun p : α × α => p.1 == p.2))
    (h₂ : PolyRaw (fun p : β × β => p.1 == p.2)) :
    PolyRaw (fun p : (α × β) × (α × β) => p.1 == p.2) := by
  have a : PolyRaw (fun p : (α × β) × (α × β) => (p.1.1, p.2.1)) :=
    (PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)
  have b : PolyRaw (fun p : (α × β) × (α × β) => (p.1.2, p.2.2)) :=
    (PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
  exact (PolyRaw.boolOp Bool.and (a.comp h₁) (b.comp h₂)).congr fun ⟨⟨_, _⟩, _, _⟩ => rfl

-- As in SerializabilityOfDatabaseHistoriesMemNP's private rawIndex, filter indexed
-- entries and take the first matching index, defaulting to the list length.
private theorem rawIndex [BEq α] (he : PolyRaw (fun p : α × α => p.1 == p.2)) :
    PolyRaw (fun p : List α × α => p.1.idxOf p.2) := by
  have head : PolyRaw (fun p : List ℕ × ℕ => p.1.headD p.2) := by
    refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
      polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
        (polyFirstFrame.comp polyFirstFrame), ?_⟩
    rintro ⟨l, d⟩
    cases l with
    | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
    | cons a l =>
      have ne : delimit (Computability.encodeNat a) ≠ [] := by
        intro h
        simpa [length_delimit] using congrArg List.length h
      simp [PolyRaw.encode_pair, PolyRaw.encode_cons, ne]
  have test : PolyRaw (fun q : (List α × α) × (α × ℕ) => (q.2.1, q.1.2)) :=
    (PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp PolyRaw.snd)
  have hits := rawFilter (PolyRaw.fst.comp PolyRaw.zipIdx) (test.comp he)
  have indices := PolyRaw.listMap (f := fun _ p => p.2) hits (PolyRaw.snd.comp PolyRaw.snd)
  exact ((indices.pair (PolyRaw.fst.comp PolyRaw.length)).comp head).congr fun ⟨l, a⟩ => by
    simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
      List.findIdx?_eq_fst_find?_zipIdx]

end

private def valid (i : MinimumFillInInstance) : Bool :=
  i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    decide (i.2.1.count e = 1) && decide (i.2.1.count (e.2, e.1) = 0)

private theorem valid_iff (i : MinimumFillInInstance) : valid i ↔ WellFormed i := by
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.count_eq_zero, WellFormed, List.nodup_iff_count_eq_one]
  grind

private theorem rawValid : PolyRaw valid := by
  have count : PolyRaw (fun q : List Edge × Edge => q.1.count q.2) := by
    have pair : PolyRaw (fun q : (List Edge × Edge) × Edge => (q.2, q.1.2)) :=
      PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)
    exact ((rawFilter PolyRaw.fst (pair.comp (rawPairEq rawNatEq rawNatEq))).comp
      PolyRaw.length).congr fun q => (List.count_eq_length_filter (l := q.1) (a := q.2)).symm
  have es : PolyRaw (fun i : MinimumFillInInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have n : PolyRaw (fun p : MinimumFillInInstance × Edge => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have a : PolyRaw (fun p : MinimumFillInInstance × Edge => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun p : MinimumFillInInstance × Edge => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have good := PolyRaw.boolOp (fun x y => x && !y)
    (PolyRaw.boolOp Bool.and (rawLt a n) (rawLt b n)) (rawEq a b)
  have once := rawEq (((PolyRaw.fst.comp es).pair (a.pair b)).comp count) (PolyRaw.const 1)
  have absent := rawEq (((PolyRaw.fst.comp es).pair (b.pair a)).comp count) (PolyRaw.const 0)
  have ok := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and good once) absent
  have bad := rawFilter es (PolyRaw.boolOp (fun x _ => !x) ok (PolyRaw.const false))
  refine (rawEq (bad.comp PolyRaw.length) (PolyRaw.const 0)).congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff, valid,
    List.all_eq_true]
  simp

private theorem rawLabels : PolyRaw labels :=
  PolyRaw.listFlatMap (f := fun (_ : List Edge) (e : Edge) => [e.1, e.2]) PolyRaw.id
    (PolyRaw.cons (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.singleton (PolyRaw.snd.comp PolyRaw.snd)))

private theorem rawSize : PolyRaw size :=
  (rawLabels.append (PolyRaw.const [0, 0, 0, 0])).comp PolyRaw.length

private theorem rawRows : PolyRaw (fun E => List.range (size E)) :=
  (rawLabels.append (PolyRaw.const [0, 0, 0, 0])).comp PolyRaw.rangeLength

private theorem rawColumns : PolyRaw columns := rawProduct PolyRaw.id rawRows

private theorem rawOrder : PolyRaw order := rawSize.natAdd (rawColumns.comp PolyRaw.length)

private theorem rawInside : PolyRaw inside := by
  have vertices : PolyRaw (fun E => List.range (order E)) := by
    have ids := PolyRaw.listMap (f := fun _ c => c.2) rawColumns (PolyRaw.snd.comp PolyRaw.snd)
    exact ((rawRows.append ids).comp PolyRaw.rangeLength).congr fun E => by simp [order]
  have a : PolyRaw (fun p : List Edge × Edge => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun p : List Edge × Edge => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have n : PolyRaw (fun p : List Edge × Edge => size p.1) := PolyRaw.fst.comp rawSize
  have same := PolyRaw.boolOp (· == ·) (rawLt a n) (rawLt b n)
  exact (rawFilter (rawProduct vertices vertices) (PolyRaw.boolOp Bool.and (rawLt a b) same)).congr
    fun _ => rfl

private theorem rawCross : PolyRaw (fun E => cross E (initial E)) := by
  have es : PolyRaw (fun p : List Edge × Col => p.1) := PolyRaw.fst
  have a : PolyRaw (fun p : List Edge × Col => p.2.1.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have b : PolyRaw (fun p : List Edge × Col => p.2.1.2) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have v : PolyRaw (fun p : List Edge × Col => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have x := ((es.comp rawLabels).pair a).comp (rawIndex rawNatEq)
  have y := ((es.comp rawLabels).pair b).comp (rawIndex rawNatEq)
  have w : PolyRaw (fun p : List Edge × Col => other p.1 p.2) := by
    refine (PolyRaw.ite (rawEq v x) y (PolyRaw.ite (rawEq v y) x v)).congr fun p => ?_
    simp only [decide_eq_true_eq, other, mate]
  have idCol := ((es.comp rawColumns).pair PolyRaw.snd).comp
    (rawIndex (rawPairEq (rawPairEq rawNatEq rawNatEq) rawNatEq))
  have num : PolyRaw (fun p : List Edge × Col => number p.1 p.2) := (es.comp rawSize).natAdd idCol
  have test : PolyRaw (fun q : (List Edge × Col) × ℕ => initial q.1.1 q.1.2 q.2) := by
    refine (PolyRaw.boolOp Bool.or (rawEq PolyRaw.snd (PolyRaw.fst.comp v))
      (rawEq PolyRaw.snd (PolyRaw.fst.comp w))).congr fun q => ?_
    apply Bool.eq_iff_iff.mpr
    simp [initial]
  have hit := rawFilter (es.comp rawRows) test
  exact PolyRaw.listFlatMap (f := fun E c =>
    ((List.range (size E)).filter (initial E c)).map fun u => (u, number E c)) rawColumns
      (PolyRaw.listMap (f := fun q u => (u, number q.1 q.2)) hit
        (PolyRaw.snd.pair (PolyRaw.fst.comp num)))

-- Invalid instances and decoding failures map to a malformed edge list.
private def reject : MinimumFillInInstance := (0, [(0, 0)], 0)

private def reduce (i : MinimumFillInInstance) := if valid i then graph i.2.1 i.2.2 else reject

private theorem rawReduce : PolyRaw reduce := by
  have es : PolyRaw (fun i : MinimumFillInInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have pad : PolyRaw (fun E => overhead (size E)) :=
    ((rawSize.natMul (rawSize.natSub (PolyRaw.const 1))).natDiv (PolyRaw.const 2)).natSub
      (PolyRaw.const 2)
  have bound := ((es.comp PolyRaw.length).natMul (es.comp pad)).natAdd
    (PolyRaw.snd.comp PolyRaw.snd)
  exact PolyRaw.ite rawValid ((es.comp rawOrder).pair
    ((es.comp (rawInside.append rawCross)).pair bound)) (PolyRaw.const reject)

private theorem reduce_iff (i : MinimumFillInInstance) :
    (MinimumLinearArrangement.WellFormed i ∧ MinimumLinearArrangementFeasible i) ↔
      (WellFormed (reduce i) ∧ MinimumFillInFeasible (reduce i)) := by
  change (WellFormed i ∧ _) ↔ _
  unfold reduce
  split
  · rename_i h
    have hw := (valid_iff i).mp h
    rw [and_iff_right hw, and_iff_right (graph_wellFormed hw.1)]
    exact correct (n := i.1) hw
  · rename_i h
    simp [mt (valid_iff i).mpr h, show ¬WellFormed reject by simp [reject, WellFormed]]

/-- **SAT reduces to MINIMUM FILL-IN (CHORDAL COMPLETION).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM FILL-IN; M. Yannakakis, "Computing the minimum fill-in is
NP-complete" (1981). -/
public theorem satDec_polyManyOneRed_minimumFillIn :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumFillInDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
    ⟨fun x => bitEncode ((bitDecode (α := MinimumFillInInstance) x).elim reject reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
          polyCanonical_nat))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat)) rawReduce reject).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumFillInInstance) x with
  | none =>
    simp [minimumLinearArrangementDec, minimumFillInDec, hx, bitDecode_bitEncode, reject,
      WellFormed]
  | some i =>
    simp only [minimumLinearArrangementDec, minimumFillInDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_iff i)

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
