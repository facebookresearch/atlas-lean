/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Spans
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tours as cyclic lists of points

The indexed tour length agrees with the sum of the discretized distances on the
cyclic list of points. A spanning path with short closing edge gives a tour with
the prescribed surcharge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

def loc (p : Pt) : ℤ × ℤ := (p.1, p.2)

noncomputable def price (e : Pt × Pt) := discreteDist (loc e.1) (loc e.2)

private theorem diff_sq (a b : ℕ) :
    ((a : ℤ) - b) ^ 2 = (((a - b + (b - a) : ℕ) : ℤ)) ^ 2 := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, ← neg_sub, neg_sq]
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]

theorem price_le (p q : Pt) (n : ℕ) : price (p, q) ≤ n ↔ sq p q ≤ n ^ 2 := by
  simp only [price, discreteDist, loc, diff_sq, Nat.ceil_le, Real.sqrt_le_iff,
    Nat.cast_nonneg, true_and, sq]
  norm_cast

theorem price_bound (p q : Pt) : price (p, q) ≤ 6 + fee p q := by
  rw [price_le]
  unfold fee
  split_ifs
  · exact le_trans ‹sq p q ≤ 36› (by decide)
  · exact le_trans ‹sq p q ≤ 49› (by decide)
  · rw [pow_two]
    exact le_trans (by omega : sq p q ≤ 6 + sq p q) (Nat.le_mul_of_pos_right _ (by omega))

def arcs : List Pt → List (Pt × Pt)
  | [] => []
  | p :: t => (p :: t).zip (t ++ [p])

theorem arcs_src (l : List Pt) : (arcs l).map Prod.fst = l := by
  cases l with
  | nil => rfl
  | cons p t => simp [arcs, List.map_fst_zip]

theorem arcs_dst (l : List Pt) : ((arcs l).map Prod.snd).Perm l := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons p t =>
    have h : ((arcs (p :: t)).map Prod.snd) = t ++ [p] := by simp [arcs, List.map_snd_zip]
    rw [h]; exact List.perm_append_comm

theorem arcs_length (l : List Pt) : (arcs l).length = l.length := by
  simpa using congrArg List.length (arcs_src l)

private theorem arcs_nth (l : List Pt) (j : ℕ) (hj : j < l.length) :
    (arcs l)[j]'(by rwa [arcs_length]) =
      (l[j], l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  cases l with
  | nil => simp at hj
  | cons p t =>
    simp only [arcs, List.getElem_zip, Prod.mk.injEq, true_and]
    by_cases h : j < t.length
    · simp only [List.getElem_append_left h,
        Nat.mod_eq_of_lt (by simpa using h : j + 1 < (p :: t).length), List.getElem_cons_succ]
    · have he : j = t.length := by simp at hj; omega
      subst j
      simp

def decodeTour (ps : List Pt) (t : List ℕ) := t.map fun j => ps.getD j (0, 0)

theorem decode_perm {ps : List Pt} {t : List ℕ} (ht : t.Perm (List.range ps.length)) :
    (decodeTour ps t).Perm ps := by
  have he : decodeTour ps (List.range ps.length) = ps := by
    apply List.ext_getElem (by simp [decodeTour])
    intro i _ hi
    simp [decodeTour, List.getElem?_eq_getElem hi]
  exact (ht.map _).trans (List.Perm.of_eq he)

theorem tour_cost (ps : List Pt) (t : List ℕ) (ht : t.Perm (List.range ps.length)) :
    tourLength ((ps.map pack).map point) t = ((arcs (decodeTour ps t)).map price).sum := by
  unfold tourLength
  apply congrArg List.sum
  apply List.ext_getElem (by simp [arcs_length, decodeTour])
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  have hq (k : ℕ) (hk : k < t.length) :
      ((ps.map pack).map point).getD (t.getD k 0) (0, 0) = loc ((decodeTour ps t)[k]'(by
        simpa [decodeTour] using hk)) := by
    have hn : t[k] < ps.length := List.mem_range.mp (ht.mem_iff.mp (List.getElem_mem _))
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hn)]
    simp [decodeTour, List.getElem?_eq_getElem hn, loc, point, pack, toInt]
  rw [List.getElem_map, List.getElem_range, List.getElem_map,
    arcs_nth _ j (by simpa [decodeTour] using hj), hq j hj,
    hq _ (Nat.mod_lt _ (by omega))]
  simp only [price, decodeTour, List.length_map]

private theorem arcs_bound (p : Pt) (t : List Pt) (q : Pt) :
    (((p :: t).zip (t ++ [q])).map price).sum ≤
      6 * (p :: t).length + fees ((p :: t) ++ [q]) := by
  induction t generalizing p with
  | nil => simpa [fees] using price_bound p q
  | cons u t ih =>
    have h := ih u
    have h' := price_bound p u
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.length_cons] at h ⊢
    rw [fees]
    omega

theorem spans_feasible {ps : List Pt} {p q : Pt} {c : ℕ} (hd : ps.Nodup)
    (h : Spans ps p q c) (hq : sq q p ≤ 36) :
    GeometricTravelingSalesmanFeasible (ps.map pack, 6 * ps.length + c) := by
  obtain ⟨l, hl, hp, hlast, hf⟩ := h
  let idx := fun x => ps.idxOf x
  have ht : (l.map idx).Perm (List.range ps.length) := by
    apply (hl.map idx).trans
    apply List.Perm.of_eq
    apply List.ext_getElem (by simp)
    intro i _ _
    rw [List.getElem_map, List.getElem_range]; exact hd.idxOf_getElem _ _
  refine ⟨l.map idx, by simpa using ht, ?_⟩
  have he : decodeTour ps (l.map idx) = l := by
    rw [decodeTour, List.map_map]
    apply Eq.trans _ (List.map_id l)
    apply List.map_congr_left
    intro x hx
    have hlt := List.idxOf_lt_length_of_mem (hl.mem_iff.mp hx)
    exact (List.getD_eq_getElem ps _ hlt).trans (List.getElem_idxOf hlt)
  change tourLength ((ps.map pack).map point) _ ≤ _
  rw [tour_cost ps _ ht, he]
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hp
  have hb := arcs_bound p t p
  rw [fees_append hlast (q := p) rfl, hf, hl.length_eq] at hb
  simpa [arcs, fees, fee, hq] using hb

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
