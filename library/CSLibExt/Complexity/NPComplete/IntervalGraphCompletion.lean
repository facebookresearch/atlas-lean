/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to INTERVAL GRAPH COMPLETION

Reduce from MINIMUM LINEAR ARRANGEMENT. One clique consists of rows, the other of columns.
Each column specifies one or two required rows. For a fixed row order we fill each column
through its last required row. Intervals realize this completion, and every interval completion
contains such a fill since the rows' neighborhoods in the other clique must be nested.

A block of singleton columns, one per row, has constant fill cost. For each source edge we
use another such block, requiring both endpoints in both of their columns. This changes its
cost by the distance between the endpoints minus two. The initial block keeps the budget
positive even for an empty edge list. Only incident vertices need row labels.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

open MetaMathlibExt BitstringEncoding Finset
open MinimumLinearArrangement (MinimumLinearArrangementFeasible MinimumLinearArrangementInstance
  minimumLinearArrangementDec)

private abbrev Edge := ℕ × ℕ
private abbrev Edges := List Edge

/-! ### Packing the incident vertices -/

private def labels (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private def cost (E : Edges) (p : ℕ → ℕ) :=
  (E.map fun e => Nat.dist (p e.1) (p e.2)).sum

/-- Sort the active labels by their distinct positions, then append all unused rows. Gaps
between active positions can only shrink. -/
private theorem pack {n : ℕ} (s : List ℕ) (a p : ℕ → ℕ)
    (ha : ∀ x ∈ s, a x < n) (ia : ∀ x ∈ s, ∀ y ∈ s, a x = a y → x = y)
    (ip : ∀ x ∈ s, ∀ y ∈ s, p x = p y → x = y) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ x ∈ s, ∀ y ∈ s,
      Nat.dist (l.idxOf (a x)) (l.idxOf (a y)) ≤ Nat.dist (p x) (p y) := by
  let r := fun x y => decide (p x ≤ p y)
  let t := s.toFinset.toList.mergeSort r
  have ht : t.Perm s.toFinset.toList := List.mergeSort_perm _ _
  have hm (x) : x ∈ t ↔ x ∈ s := ht.mem_iff.trans (by simp)
  have hd : t.Nodup := ht.symm.nodup (nodup_toList _)
  have hs : t.Pairwise (fun x y => p x < p y) := by
    have hw : t.Pairwise (fun x y => r x y = true) := List.pairwise_mergeSort
      (by simp only [r, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [r, le_total]) _
    exact (hw.and hd).imp_of_mem fun hx hy h =>
      lt_of_le_of_ne (of_decide_eq_true h.1) (mt (ip _ ((hm _).mp hx) _ ((hm _).mp hy)) h.2)
  have gap (i j : ℕ) (hi : i < t.length) (hj : j < t.length) (hij : i ≤ j) :
      p t[i] + j ≤ p t[j] + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have hj' : j < t.length := by omega
      have := List.pairwise_iff_getElem.mp hs j (j + 1) hj' hj (by omega)
      have := ih hj'
      omega
  let u := t.map a
  have hu : u.Nodup := hd.map_on fun x hx y hy => ia x ((hm _).mp hx) y ((hm _).mp hy)
  let v := (List.range n).filter fun x => decide (x ∉ u)
  have hv (x) : x ∈ v ↔ x < n ∧ x ∉ u := by simp [v]
  have hnd : (u ++ v).Nodup := List.nodup_append.mpr
    ⟨hu, List.nodup_range.filter _, fun _ hx _ hy e => ((hv _).mp hy).2 (e ▸ hx)⟩
  refine ⟨u ++ v, (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr ?_, ?_⟩
  · intro x
    rw [List.mem_append, hv, List.mem_range]
    by_cases hx : x ∈ u
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact iff_of_true (Or.inl hx) (ha y ((hm _).mp hy))
    · simp [hx]
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hm x).mpr hx)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hm y).mpr hy)
    have pos (k) (hk : k < t.length) : (u ++ v).idxOf (a t[k]) = k := by
      rw [List.idxOf_append_of_mem (List.mem_map_of_mem (List.getElem_mem hk)),
        List.getElem_map_rev a (l := t) (n := k) (h := hk), hu.idxOf_getElem]
    rw [pos i hi, pos j hj]
    unfold Nat.dist
    rcases le_total i j with h | h
    · have := gap i j hi hj h
      omega
    · have := gap j i hj hi h
      omega

private theorem packed_cost {E : Edges} {n K : ℕ} (a : ℕ → ℕ)
    (ha : ∀ x ∈ labels E, a x < n) (ia : ∀ x ∈ labels E, ∀ y ∈ labels E, a x = a y → x = y) :
    (∃ l : List ℕ, l.Perm (List.range n) ∧ cost E (fun x => l.idxOf (a x)) ≤ K) ↔
    ∃ p : ℕ → ℕ, (∀ x ∈ labels E, ∀ y ∈ labels E, p x = p y → x = y) ∧ cost E p ≤ K := by
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨_, fun x hx y hy he => ia x hx y hy ?_, h⟩
    exact (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr (ha x hx)))).mp he
  · rintro ⟨p, hp, h⟩
    obtain ⟨l, hl, hd⟩ := pack _ _ p ha ia hp
    refine ⟨l, hl, le_trans (List.sum_le_sum ?_) h⟩
    intro e he
    exact hd _ (List.mem_append_left _ (List.mem_map_of_mem he)) _
      (List.mem_append_right _ (List.mem_map_of_mem he))

/-! ### Columns and fill cost -/

private def height (l : List ℕ) (c : Edge) := max (l.idxOf c.1) (l.idxOf c.2)

private def fill (l : List ℕ) (c : Edge) := height l c - if c.1 = c.2 then 0 else 1

private def block (n : ℕ) (a b : ℕ) : Edges :=
  (List.range n).map fun u => if u = a then (a, b) else if u = b then (a, b) else (u, u)

private def columns (n : ℕ) (E : Edges) : Edges :=
  (List.range n).map (fun u => (u, u)) ++ E.flatMap fun e => block n e.1 e.2

private def triangle (n : ℕ) := n * (n - 1) / 2

private theorem sum_positions {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∑ x ∈ range n, l.idxOf x = triangle n := by
  have len := hl.length_eq.trans List.length_range
  have hm (x) : x ∈ l ↔ x ∈ range n := hl.mem_iff.trans (by simp)
  rw [triangle, ← sum_range_id]
  refine sum_bij (fun x _ => l.idxOf x) (fun x hx => mem_range.mpr ?_)
    (fun x hx _ _ => (List.idxOf_inj ((hm x).mpr hx)).mp) ?_ (fun _ _ => rfl)
  · rwa [← len, List.idxOf_lt_length_iff, hm]
  · intro j hj
    have h : j < l.length := by rw [len]; exact mem_range.mp hj
    exact ⟨l[j], (hm _).mp (List.getElem_mem h), (hl.symm.nodup List.nodup_range).idxOf_getElem j h⟩

private theorem block_cost {n a b : ℕ} {l : List ℕ} (hl : l.Perm (List.range n))
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ((block n a b).map (fill l)).sum + 2 = triangle n + Nat.dist (l.idxOf a) (l.idxOf b) := by
  have hd := mt (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr ha))).mp hab
  let f (u : ℕ) := fill l (if u = a then (a, b) else if u = b then (a, b) else (u, u))
  have he (u : ℕ) : f u + (if u = a then 1 else 0) + (if u = b then 1 else 0) =
      l.idxOf u + (if u = a then l.idxOf b - l.idxOf a else 0) +
        (if u = b then l.idxOf a - l.idxOf b else 0) := by
    by_cases h : u = a
    · subst u; simp [f, fill, height, hab]; omega
    by_cases h' : u = b
    · subst u; simp [f, fill, height, hab, Ne.symm hab]; omega
    simp [f, fill, height, h, h']
  have h := sum_congr (s₁ := range n) rfl (fun u _ => he u)
  simp only [sum_add_distrib, sum_ite_eq', mem_range, ha, hb, ↓reduceIte, sum_positions hl] at h
  rw [block, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  change (∑ u ∈ range n, f u) + 2 = _
  unfold Nat.dist
  omega

private theorem columns_cost {n : ℕ} {E : Edges} {l : List ℕ} (hl : l.Perm (List.range n))
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ((columns n E).map (fill l)).sum + 2 * E.length =
      triangle n + E.length * triangle n + cost E l.idxOf := by
  have h : ((E.flatMap fun e => block n e.1 e.2).map (fill l)).sum + 2 * E.length =
      E.length * triangle n + cost E l.idxOf := by
    induction E with
    | nil => simp [cost]
    | cons e E ih =>
      obtain ⟨ha, hb, hd⟩ := he e (by simp)
      specialize ih fun x hx => he x (by simp [hx])
      have := block_cost hl ha hb hd
      simp only [cost, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
        List.map_cons, List.sum_cons, Nat.add_mul, one_mul] at ih ⊢
      omega
  have hs : (((List.range n).map fun u => (u, u)).map (fill l)).sum = triangle n := by
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simpa [Function.comp_def, fill, height] using sum_positions hl
  rw [columns, List.map_append, List.sum_append, hs, add_assoc, h, add_assoc]

/-! ### The two cliques -/

open Fin (castAdd natAdd)

private def keep (n : ℕ) (C : Edges) (e : Edge) : Bool :=
  let c := C.getD (e.2 - n) (0, 0)
  decide (e.1 < e.2) && (decide (e.2 < n) || !decide (e.1 < n) ||
    decide (e.1 = c.1) || decide (e.1 = c.2))

private def edges (n : ℕ) (C : Edges) : Edges :=
  let vs := List.range (n + C.length)
  (vs ×ˢ vs).filter (keep n C)

private abbrev instanceOf (n : ℕ) (C : Edges) (K : ℕ) : IntervalGraphCompletionInstance :=
  (n + C.length, edges n C, K)

private theorem mem_edges {n i j : ℕ} {C : Edges} : (i, j) ∈ edges n C ↔
    i < n + C.length ∧ j < n + C.length ∧ i < j ∧ (j < n ∨ n ≤ i ∨
      i = (C.getD (j - n) (0, 0)).1 ∨ i = (C.getD (j - n) (0, 0)).2) := by
  simp only [edges, keep, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    or_assoc, and_assoc]

private theorem wellFormed_instanceOf (n : ℕ) (C : Edges) {K : ℕ} (hk : 0 < K) :
    WellFormed (instanceOf n C K) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, hk⟩
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj, lt, _⟩ := mem_edges.mp h
  exact ⟨hi, hj, lt.ne, fun h' => lt.asymm (mem_edges.mp h').2.2.1⟩

private def Cliques (n m : ℕ) (G : SimpleGraph (Fin (n + m))) : Prop :=
  (∀ i k : Fin n, i ≠ k → G.Adj (castAdd m i) (castAdd m k)) ∧
  (∀ j k : Fin m, j ≠ k → G.Adj (natAdd n j) (natAdd n k))

private theorem apart {n m : ℕ} (i : Fin n) (j : Fin m) : castAdd m i ≠ natAdd n j :=
  (catalanCapacityDist_recurrence.castAdd_lt_natAdd i j).ne

private theorem input_spec (n : ℕ) (C : Edges) (K : ℕ) :
    Cliques n C.length (Graph (instanceOf n C K)) ∧
    ∀ i : Fin n, ∀ j : Fin C.length,
      (Graph (instanceOf n C K)).Adj (castAdd C.length i) (natAdd n j) ↔
        i.val = (C.get j).1 ∨ i.val = (C.get j).2 := by
  simp only [Cliques, Graph, instanceOf, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    mem_edges, Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]
  refine ⟨⟨fun i k h => ⟨mt (Fin.castAdd_injective _ _).eq_iff.mp h, ?_⟩,
    fun j k h => ⟨mt (Fin.natAdd_injective _ _).eq_iff.mp h, ?_⟩⟩, fun i j => ?_⟩
  · have := mt Fin.ext h
    omega
  · have := mt Fin.ext h
    omega
  · rw [List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem, and_iff_right (apart i j)]
    omega

private theorem le_of_cross {n m : ℕ} {G H : SimpleGraph (Fin (n + m))}
    (hh : Cliques n m H) (h : ∀ i j, G.Adj (castAdd m i) (natAdd n j) →
      H.Adj (castAdd m i) (natAdd n j)) : G ≤ H := by
  intro x y
  induction x using Fin.addCases <;> induction y using Fin.addCases
  · exact fun e => hh.1 _ _ (fun he => e.ne (congrArg _ he))
  · exact h _ _
  · exact fun e => (h _ _ e.symm).symm
  · exact fun e => hh.2 _ _ (fun he => e.ne (congrArg _ he))

private theorem intervals_meet {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  simp [hab, hcd]

/-- Rows end at the common right endpoint, columns start at zero. -/
private theorem realize_order (n : ℕ) (C : Edges) (l : List ℕ) :
    ∃ H : SimpleGraph (Fin (n + C.length)), IsIntervalGraph H ∧ Cliques n C.length H ∧
      ∀ i : Fin n, ∀ j : Fin C.length, H.Adj (castAdd C.length i) (natAdd n j) ↔
        l.idxOf i.val ≤ height l (C.get j) := by
  let a : Fin (n + C.length) → ℝ := Fin.addCases (fun i => ↑(l.idxOf i.val)) (fun _ => 0)
  let b : Fin (n + C.length) → ℝ := Fin.addCases (fun _ => ↑l.length)
    (fun j => ↑(height l (C.get j)))
  have hab (x) : a x ≤ b x := by
    induction x using Fin.addCases <;> simp [a, b, List.idxOf_le_length]
  let H : SimpleGraph (Fin (n + C.length)) := {
    Adj x y := x ≠ y ∧ a x ≤ b y ∧ a y ≤ b x
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  refine ⟨H, ⟨a, b, hab, fun x y h => (and_iff_right h).trans
    (intervals_meet (hab x) (hab y)).symm⟩, ⟨fun i k h => ?_, fun i k h => ?_⟩, fun i j => ?_⟩
  · exact ⟨mt (Fin.castAdd_injective _ _).eq_iff.mp h,
      by simp [a, b, List.idxOf_le_length], by simp [a, b, List.idxOf_le_length]⟩
  · exact ⟨mt (Fin.natAdd_injective _ _).eq_iff.mp h, by simp [a, b], by simp [a, b]⟩
  · simp [H, a, b, apart]

/-- Opposite missing chords of a four-cycle would force contradictory endpoint inequalities. -/
private theorem nested {n m : ℕ} {H : SimpleGraph (Fin (n + m))} (hc : Cliques n m H)
    (hi : IsIntervalGraph H) (x y : Fin n) (j k : Fin m)
    (hx : H.Adj (castAdd m x) (natAdd n j)) (hy : H.Adj (castAdd m y) (natAdd n k)) :
    H.Adj (castAdd m x) (natAdd n k) ∨ H.Adj (castAdd m y) (natAdd n j) := by
  obtain ⟨a, b, hab, hadj⟩ := hi
  have meet (u v) (h : u ≠ v) := (hadj u v h).trans (intervals_meet (hab u) (hab v))
  by_cases h : x = y
  · exact Or.inl (h.symm ▸ hy)
  by_cases h' : j = k
  · exact Or.inl (h' ▸ hx)
  obtain ⟨h₁, h₂⟩ := (meet _ _ (apart _ _)).mp hx
  obtain ⟨h₃, h₄⟩ := (meet _ _ (apart _ _)).mp hy
  obtain ⟨h₅, h₆⟩ := (meet _ _ (hc.1 x y h).ne).mp (hc.1 x y h)
  obtain ⟨h₇, h₈⟩ := (meet _ _ (hc.2 j k h').ne).mp (hc.2 j k h')
  rw [meet _ _ (apart x k), meet _ _ (apart y j)]
  by_contra hn
  rcases not_and_or.mp (not_or.mp hn).1 with h | h <;>
    rcases not_and_or.mp (not_or.mp hn).2 with g | g <;> order

private theorem order_of_interval {n m : ℕ} {H : SimpleGraph (Fin (n + m))}
    (hc : Cliques n m H) (hi : IsIntervalGraph H) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ x y : Fin n, l.idxOf x.val ≤ l.idxOf y.val →
      ∀ j, H.Adj (castAdd m y) (natAdd n j) → H.Adj (castAdd m x) (natAdd n j) := by
  classical
  let N (x : ℕ) : Set (Fin m) := {j | ∃ h : x < n, H.Adj (castAdd m ⟨x, h⟩) (natAdd n j)}
  have total (x y) : N y ⊆ N x ∨ N x ⊆ N y := by
    by_contra! h
    obtain ⟨j, ⟨hy, hj⟩, h₁⟩ := Set.not_subset.mp h.1
    obtain ⟨k, ⟨hx, hk⟩, h₂⟩ := Set.not_subset.mp h.2
    exact (nested hc hi _ _ _ _ hj hk).elim (fun e => h₂ ⟨hy, e⟩) (fun e => h₁ ⟨hx, e⟩)
  let r := fun x y => decide (N y ⊆ N x)
  let l := (List.range n).mergeSort r
  have hl : l.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun x y => N y ⊆ N x) := by
    simpa only [r, decide_eq_true_eq] using List.pairwise_mergeSort (le := r)
      (by simp only [r, decide_eq_true_eq]; exact fun _ _ _ h g => g.trans h)
      (by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact total) (List.range n)
  refine ⟨l, hl, fun x y h j hj => ?_⟩
  have hm (u : Fin n) := hl.mem_iff.mpr (List.mem_range.mpr u.isLt)
  rcases h.eq_or_lt with h | h
  · rwa [Fin.ext ((List.idxOf_inj (hm x)).mp h)]
  have ht := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem (hm x))
    (List.idxOf_lt_length_of_mem (hm y)) h
  rw [List.getElem_idxOf, List.getElem_idxOf] at ht
  exact (ht (show j ∈ N y.val from ⟨y.isLt, hj⟩)).choose_spec

/-! ### Counting the added edges -/

/-- An unordered extra edge has a unique orientation from the first clique to the second. -/
private theorem count_cross {n m : ℕ} {G H : SimpleGraph (Fin (n + m))}
    (hg : Cliques n m G) (A : Fin m → Finset (Fin n))
    (ha : ∀ i j, i ∈ A j ↔ H.Adj (castAdd m i) (natAdd n j) ∧
      ¬G.Adj (castAdd m i) (natAdd n j)) :
    (H.edgeSet \ G.edgeSet).ncard = ∑ j, (A j).card := by
  let S := (univ ×ˢ univ : Finset (Fin m × Fin n)).filter fun p => p.2 ∈ A p.1
  let f (p : Fin m × Fin n) := s(castAdd m p.2, natAdd n p.1)
  have inj : Function.Injective f := by
    intro p q h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext (Fin.natAdd_injective _ _ h.2) (Fin.castAdd_injective _ _ h.1)
    · exact (apart _ _ h.1).elim
  have he : H.edgeSet \ G.edgeSet = f '' (S : Set (Fin m × Fin n)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      constructor
      · rintro ⟨h, g⟩
        rw [SimpleGraph.mem_edgeSet] at h g
        induction x using Fin.addCases <;> induction y using Fin.addCases
        · exact (g (hg.1 _ _ (fun e => h.ne (congrArg _ e)))).elim
        · exact ⟨(_, _), by simpa [S] using (ha _ _).mpr ⟨h, g⟩, rfl⟩
        · exact ⟨(_, _), by simpa [S] using (ha _ _).mpr ⟨h.symm, fun e => g e.symm⟩,
            Sym2.eq_swap⟩
        · exact (g (hg.2 _ _ (fun e => h.ne (congrArg _ e)))).elim
      · rintro ⟨p, hp, e⟩
        rw [← e]
        exact (ha p.2 p.1).mp (by simpa [S] using hp)
  rw [he, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset]
  unfold S
  rw [card_filter, sum_product]
  simp

private def extras (n : ℕ) (l : List ℕ) (c : Edge) :=
  univ.filter fun i : Fin n => l.idxOf i.val ≤ height l c ∧ ¬(i.val = c.1 ∨ i.val = c.2)

private theorem extras_card {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n))
    (c : Edge) (ha : c.1 < n) (hb : c.2 < n) : (extras n l c).card = fill l c := by
  let P := univ.filter fun i : Fin n => l.idxOf i.val ≤ height l c
  let B : Finset (Fin n) := {⟨c.1, ha⟩, ⟨c.2, hb⟩}
  have hm (x) : x ∈ l ↔ x < n := hl.mem_iff.trans List.mem_range
  have hp : P.card = height l c + 1 := by
    have hh : height l c < l.length := max_lt (List.idxOf_lt_length_of_mem ((hm _).mpr ha))
      (List.idxOf_lt_length_of_mem ((hm _).mpr hb))
    rw [← card_range (height l c + 1)]
    refine card_bij (fun i _ => l.idxOf i.val) (fun i hi => ?_)
      (fun i _ _ _ h => Fin.ext ((List.idxOf_inj ((hm _).mpr i.isLt)).mp h)) ?_
    · simpa [P, Nat.lt_succ_iff] using hi
    · intro k hk
      have h := mem_range.mp hk
      have hk' : k < l.length := by omega
      have pos := (hl.symm.nodup List.nodup_range).idxOf_getElem k hk'
      exact ⟨⟨l[k], (hm _).mp (List.getElem_mem hk')⟩, by simp [P, pos]; omega, pos⟩
  have sub : B ⊆ P := by
    intro i hi
    simp only [B, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [P, height]
  have he : extras n l c = P \ B := by
    ext i
    simp [extras, P, B, Fin.ext_iff]
  rw [he, card_sdiff_of_subset sub, hp, fill]
  by_cases h : c.1 = c.2
  · simp [B, h]
  · rw [show B.card = 2 from card_pair (fun e => h (congrArg Fin.val e)), ite_eq_right h]
    omega

private theorem feasible_iff_order {n K : ℕ} {C : Edges}
    (hc : ∀ c ∈ C, c.1 < n ∧ c.2 < n) :
    IntervalGraphCompletionFeasible (instanceOf n C K) ↔
      ∃ l : List ℕ, l.Perm (List.range n) ∧ (C.map (fill l)).sum ≤ K := by
  obtain ⟨hg, cross⟩ := input_spec n C K
  have count (l : List ℕ) (hl : l.Perm (List.range n)) (H : SimpleGraph (Fin (n + C.length)))
      (hadj : ∀ i : Fin n, ∀ j : Fin C.length, H.Adj (castAdd C.length i) (natAdd n j) ↔
        l.idxOf i.val ≤ height l (C.get j)) :
      (H.edgeSet \ (Graph (instanceOf n C K)).edgeSet).ncard = (C.map (fill l)).sum := by
    rw [count_cross (H := H) hg (fun j => extras n l (C.get j))
      (by intro i j; simp only [extras, mem_filter, mem_univ, true_and, hadj, cross])]
    calc
      _ = ∑ j, fill l (C.get j) := sum_congr rfl fun j _ =>
        extras_card hl _ (hc _ (C.get_mem j)).1 (hc _ (C.get_mem j)).2
      _ = (C.map (fill l)).sum := by
        rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  constructor
  · rintro ⟨H, hG, hk, hi⟩
    have hh : Cliques n C.length H := ⟨fun x y h => hG (hg.1 x y h),
      fun x y h => hG (hg.2 x y h)⟩
    obtain ⟨l, hl, hsort⟩ := order_of_interval hh hi
    obtain ⟨J, _, _, hJ⟩ := realize_order n C l
    have sub : J ≤ H := by
      apply le_of_cross hh
      intro i j he
      obtain ⟨ha, hb⟩ := hc _ (C.get_mem j)
      rcases le_max_iff.mp ((hJ i j).mp he) with h | h
      · exact hsort i ⟨_, ha⟩ h j (hG ((cross _ _).mpr (Or.inl rfl)))
      · exact hsort i ⟨_, hb⟩ h j (hG ((cross _ _).mpr (Or.inr rfl)))
    refine ⟨l, hl, ?_⟩
    rw [← count l hl J hJ]
    exact (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (SimpleGraph.edgeSet_mono sub))).trans hk
  · rintro ⟨l, hl, hk⟩
    obtain ⟨H, hi, hh, hH⟩ := realize_order n C l
    refine ⟨H, le_of_cross hh ?_, (count l hl H hH).le.trans hk, hi⟩
    intro i j he
    rw [hH, height]
    rcases (cross i j).mp he with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

/-! ### The reduction on instances -/

private def budget (n m K : ℕ) := triangle n + m * triangle n + K - 2 * m

private theorem build_correct {n K : ℕ} {E : Edges} (hn : 3 ≤ n)
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let I := instanceOf n (columns n E) (budget n E.length K)
    (WellFormed I ∧ IntervalGraphCompletionFeasible I) ↔
      ∃ l : List ℕ, l.Perm (List.range n) ∧ cost E l.idxOf ≤ K := by
  have ht : 3 ≤ triangle n := by
    have := Nat.mul_le_mul hn (show 2 ≤ n - 1 by omega)
    unfold triangle
    omega
  have hm := Nat.mul_le_mul_left E.length ht
  have hk : 0 < budget n E.length K := by unfold budget; omega
  have hc : ∀ c ∈ columns n E, c.1 < n ∧ c.2 < n := by
    intro c h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_range.mp hu, List.mem_range.mp hu⟩
    · obtain ⟨e, he', hc⟩ := List.mem_flatMap.mp h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ha, hb, _⟩ := he _ he'
      split_ifs <;> simp [ha, hb, List.mem_range.mp hu]
  dsimp only
  rw [and_iff_right (wellFormed_instanceOf _ _ hk), feasible_iff_order hc]
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  have := columns_cost hl he
  unfold budget
  omega

private def valid (i : MinimumLinearArrangementInstance) : Bool :=
  decide i.2.1.Nodup && i.2.1.all fun e =>
    decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      i.2.1.all fun q => !(decide (q.1 = e.2) && decide (q.2 = e.1))

private theorem valid_iff (i : MinimumLinearArrangementInstance) :
    valid i = true ↔ MinimumLinearArrangement.WellFormed i := by
  have rev (e : Edge) : (∀ q ∈ i.2.1, ¬(q.1 = e.2 ∧ q.2 = e.1)) ↔ (e.2, e.1) ∉ i.2.1 :=
    ⟨fun h he => h _ he ⟨rfl, rfl⟩, fun h q hq he =>
      h ((show q = (e.2, e.1) from Prod.ext he.1 he.2) ▸ hq)⟩
  have notTrue (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  simp only [valid, MinimumLinearArrangement.WellFormed, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, notTrue, rev, and_assoc, ne_eq]

private def rowCount (E : Edges) := (labels E ++ [0, 0, 0]).length

private def rename (E : Edges) := E.map fun e => ((labels E).idxOf e.1, (labels E).idxOf e.2)

private def reduce (i : MinimumLinearArrangementInstance) : IntervalGraphCompletionInstance :=
  let n := rowCount i.2.1
  if valid i then instanceOf n (columns n (rename i.2.1)) (budget n i.2.1.length i.2.2)
  else (0, [], 0)

private theorem reduce_correct (i : MinimumLinearArrangementInstance) :
    (MinimumLinearArrangement.WellFormed i ∧ MinimumLinearArrangementFeasible i) ↔
      (WellFormed (reduce i) ∧ IntervalGraphCompletionFeasible (reduce i)) := by
  rcases i with ⟨n, E, K⟩
  by_cases h : valid (n, E, K) = true
  · have hw := (valid_iff _).mp h
    have ha : ∀ x ∈ labels E, x < n := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).2.1
    have hb (x) (hx : x ∈ labels E) : (labels E).idxOf x < rowCount E := by
      have := List.idxOf_lt_length_of_mem hx
      simp [rowCount]; omega
    have hi (x) (hx : x ∈ labels E) (y) (_ : y ∈ labels E) :=
      (List.idxOf_inj (y := y) hx).mp
    have he : ∀ e ∈ rename E, e.1 < rowCount E ∧ e.2 < rowCount E ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      have hx : q.1 ∈ labels E := List.mem_append_left _ (List.mem_map_of_mem hq)
      have hy : q.2 ∈ labels E := List.mem_append_right _ (List.mem_map_of_mem hq)
      exact ⟨hb _ hx, hb _ hy, mt (hi _ hx _ hy) (hw.2 q hq).2.2.1⟩
    have eq := (packed_cost (K := K) id ha (fun _ _ _ _ => fun e => e)).trans
      (packed_cost (labels E).idxOf hb hi).symm
    have hc := build_correct (K := K) (by simp [rowCount]) he
    rw [show (rename E).length = E.length by simp [rename]] at hc
    simp only [reduce, h, ↓reduceIte, and_iff_right hw, hc]
    simpa only [MinimumLinearArrangementFeasible, cost, rename, List.map_map, Function.comp_def,
      id_eq] using eq
  · have hw := mt (valid_iff _).mpr h
    simp [reduce, h, hw, WellFormed]

/-! ### Polynomial time on the canonical encoding

The list operations below adapt the private filter, head and index arguments in
`CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesMemNP`. All ranges in
the construction are lengths of explicit lists, never the binary input vertex count.
-/

open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open Computability ComplexityTheory

private theorem rawFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).filter (p x) := by
  refine (listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (PolyRaw.ite hp (singleton snd) nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons y ys ih => cases h : p x y <;> simp [h, ih]

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).all (p x) := by
  have h := rawFilter (p := fun x y => !p x y) hl (boolOp (fun b _ => !b) hp hp)
  exact ((pair (h.comp length) (const 0)).comp natEq).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp [List.filter_eq_nil_iff, List.all_eq_true]

private theorem rawHead {α : Type} [BitstringEncoding α] :
    PolyRaw fun p : List α × α => p.1.headD p.2 := by
  refine ⟨_, polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
    (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [encode_pair, encode_nil]
  | cons a l =>
    have h : delimit (bitEncode a) ≠ [] := by
      intro e
      simpa [length_delimit] using congrArg List.length e
    simp [encode_pair, encode_cons, h]

private theorem rawIndex : PolyRaw fun q : List ℕ × ℕ => q.1.idxOf q.2 := by
  have test : PolyRaw fun q : (List ℕ × ℕ) × Edge => q.2.1 == q.1.2 :=
    ((pair (comp snd fst) (comp fst snd)).comp natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hits := rawFilter (p := fun q e => e.1 == q.2) (fst.comp zipIdx) test
  have indices := listMap (f := fun _ e => e.2) hits (snd.comp snd)
  refine ((pair indices (fst.comp length)).comp rawHead).congr fun ⟨l, a⟩ => ?_
  simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
    List.findIdx?_eq_fst_find?_zipIdx]

private theorem rawValid : PolyRaw valid := by
  have nd : PolyRaw fun E : Edges => decide E.Nodup := by
    refine ⟨_, polyBit (BanksWinner.polyNodupRaw false polyId), fun E => ?_⟩
    rw [BanksWinner.nodupRaw_pair (bitDecode_bitEncode E), encode_bool]
  have rev : PolyRaw fun q : (MinimumLinearArrangementInstance × Edge) × Edge =>
      !(decide (q.2.1 = q.1.2.2) && decide (q.2.2 = q.1.2.1)) := by
    have a : PolyRaw fun q : (MinimumLinearArrangementInstance × Edge) × Edge => q.1.2 :=
      (fst.comp snd)
    exact boolOp (fun b _ => !b) (boolOp Bool.and (((snd.comp fst).pair (a.comp snd)).comp natEq)
      (((snd.comp snd).pair (a.comp fst)).comp natEq)) (const true)
  have allRev : PolyRaw fun q : MinimumLinearArrangementInstance × Edge =>
      q.1.2.1.all fun e => !(decide (e.1 = q.2.2) && decide (e.2 = q.2.1)) :=
    rawAll (p := fun (q : MinimumLinearArrangementInstance × Edge) (e : Edge) =>
      !(decide (e.1 = q.2.2) && decide (e.2 = q.2.1)))
      (fst.comp (snd.comp fst)) rev
  have one : PolyRaw fun q : MinimumLinearArrangementInstance × Edge =>
      decide (q.2.1 < q.1.1) && decide (q.2.2 < q.1.1) && !decide (q.2.1 = q.2.2) &&
        q.1.2.1.all fun e => !(decide (e.1 = q.2.2) && decide (e.2 = q.2.1)) := by
    have n : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => q.1.1 := fst.comp fst
    exact boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (((snd.comp fst).pair n).comp natLt)
      (((snd.comp snd).pair n).comp natLt))
      (boolOp (fun b _ => !b) (snd.comp natEq) (const true))) allRev
  exact boolOp Bool.and ((snd.comp fst).comp nd)
    (rawAll (p := fun (i : MinimumLinearArrangementInstance) (e : Edge) =>
      decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
        i.2.1.all fun q => !(decide (q.1 = e.2) && decide (q.2 = e.1)))
      (snd.comp fst) one)

private theorem rawLabels : PolyRaw labels :=
  append (listMap (f := fun _ (e : Edge) => e.1) PolyRaw.id (snd.comp fst))
    (listMap (f := fun _ (e : Edge) => e.2) PolyRaw.id (snd.comp snd))

private theorem rawRename : PolyRaw rename := by
  have h : PolyRaw fun q : Edges × Edge => labels q.1 := fst.comp rawLabels
  exact listMap (f := fun E e => ((labels E).idxOf e.1, (labels E).idxOf e.2)) PolyRaw.id
    (((h.pair (snd.comp fst)).comp rawIndex).pair ((h.pair (snd.comp snd)).comp rawIndex))

private theorem rawColumns : PolyRaw fun q : List ℕ × Edges => columns q.1.length q.2 := by
  have h : PolyRaw fun q : (List ℕ × Edges) × Edge => List.range q.1.1.length :=
    (fst.comp fst).comp rangeLength
  have u : PolyRaw fun q : ((List ℕ × Edges) × Edge) × ℕ => q.2 := snd
  have e : PolyRaw fun q : ((List ℕ × Edges) × Edge) × ℕ => q.1.2 := fst.comp snd
  have b : PolyRaw fun q : (List ℕ × Edges) × Edge => block q.1.1.length q.2.1 q.2.2 :=
    listMap (f := fun (q : (List ℕ × Edges) × Edge) u =>
      if u = q.2.1 then q.2 else if u = q.2.2 then q.2 else (u, u)) h
      ((PolyRaw.ite ((u.pair (e.comp fst)).comp natEq) e
        (PolyRaw.ite ((u.pair (e.comp snd)).comp natEq) e (pair u u))).congr fun _ => by simp)
  exact append (listMap (f := fun _ u => (u, u)) (fst.comp rangeLength) (pair snd snd))
    (listFlatMap (f := fun (q : List ℕ × Edges) (e : Edge) => block q.1.length e.1 e.2) snd b)

private theorem rawKeep :
    PolyRaw fun q : (List ℕ × Edges) × Edge => keep q.1.1.length q.1.2 q.2 := by
  have n : PolyRaw fun q : (List ℕ × Edges) × Edge => q.1.1.length := (fst.comp fst).comp length
  have i : PolyRaw fun q : (List ℕ × Edges) × Edge => q.2.1 := snd.comp fst
  have j : PolyRaw fun q : (List ℕ × Edges) × Edge => q.2.2 := snd.comp snd
  have g : PolyRaw fun p : Edges × ℕ => p.1.getD p.2 (0, 0) := by
    refine ((dropTakeOne.pair (const (0, 0))).comp rawHead).congr fun ⟨l, k⟩ => ?_
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]
  have c := ((fst.comp snd).pair (natSub j n)).comp g
  exact boolOp Bool.and ((pair i j).comp natLt) (boolOp Bool.or (boolOp Bool.or
    (boolOp Bool.or ((pair j n).comp natLt)
      (boolOp (fun b _ => !b) ((pair i n).comp natLt) (const true)))
    ((i.pair (c.comp fst)).comp natEq)) ((i.pair (c.comp snd)).comp natEq))

private theorem rawEdges : PolyRaw fun q : List ℕ × Edges => edges q.1.length q.2 := by
  have vs : PolyRaw fun q : List ℕ × Edges => List.range (q.1.length + q.2.length) := by
    have v : PolyRaw fun q : List ℕ × Edges => q.1 ++ q.2.map Prod.fst :=
      append fst (listMap (f := fun _ (e : Edge) => e.1) snd (snd.comp fst))
    exact (v.comp rangeLength).congr fun q => by simp
  have row : PolyRaw fun q : (List ℕ × Edges) × ℕ =>
      (List.range (q.1.1.length + q.1.2.length)).map (Prod.mk q.2) :=
    listMap (f := fun q i => (q.2, i)) (fst.comp vs) ((fst.comp snd).pair snd)
  exact rawFilter (p := fun q => keep q.1.length q.2)
    (listFlatMap (f := fun q i => (List.range (q.1.length + q.2.length)).map (Prod.mk i)) vs row)
    rawKeep

private theorem rawReduce : PolyRaw reduce := by
  have e : PolyRaw fun i : MinimumLinearArrangementInstance => i.2.1 := snd.comp fst
  have v := (e.comp rawLabels).append (const [0, 0, 0])
  have n := v.comp length
  have m := e.comp length
  have c := (v.pair (e.comp rawRename)).comp rawColumns
  have t := natDiv (natMul n (natSub n (const 1))) (const 2)
  have k := natSub (natAdd (natAdd t (natMul m t)) (snd.comp snd)) (natMul (const 2) m)
  exact PolyRaw.ite rawValid (pair (natAdd n (c.comp length))
    (pair ((v.pair c).comp rawEdges) k)) (const (0, [], 0))

/-- **SAT reduces to INTERVAL GRAPH COMPLETION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT35]; Yamaguchi, Araki, and
Kashiwabara (1995); Villanger, Heggernes, Paul, and Telle (2009). -/
public theorem satDec_polyManyOneRed_intervalGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intervalGraphCompletionDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
    ⟨fun x => bitEncode
      ((bitDecode (α := MinimumLinearArrangementInstance) x).elim (0, [], 0) reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
          polyCanonical_nat))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat)) rawReduce (0, [], 0)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumLinearArrangementInstance) x with
  | none => simp [minimumLinearArrangementDec, intervalGraphCompletionDec, hx, WellFormed]
  | some i =>
    simp only [minimumLinearArrangementDec, intervalGraphCompletionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct i)

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
