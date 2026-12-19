/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AdditionChainSequenceDefs
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Colex

/-!
Internal reduction from 3-COLOR on the graphs produced by `Cslib.Complexity.Karp.reduceCol` to
EXACT COVER BY 3-SETS (X3C). The second step goes from X3C with $q\ge2$, triples $a<b<c<3q$ and
pairwise distinct $(a,b)$ pairs to ADDITION CHAIN FOR A SEQUENCE. This construction is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Internal

open Cslib.Complexity.Karp (ColProper)

/-! ### Part 1: 3-COLOR to Exact Cover by 3-Sets (X3C) -/

def colR (es : List (ℕ × ℕ)) : ℕ := es.length + 1
def colQ (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := 4 * n * colR es + es.length

def idxA (R w r c : ℕ) : ℕ := 3 * (w * R + r) + c
def idxB (n R w r c : ℕ) : ℕ := 3 * n * R + 3 * (w * R + r) + c
def idxP (n R w r c : ℕ) : ℕ := 6 * n * R + 3 * (w * R + r) + c
def idxD (n R w r c : ℕ) : ℕ := 9 * n * R + 3 * (w * R + r) + c
def idxT0 (n R eIdx : ℕ) : ℕ := 12 * n * R + 3 * eIdx
def idxT1 (n R eIdx : ℕ) : ℕ := 12 * n * R + 3 * eIdx + 1
def idxT2 (n R eIdx : ℕ) : ℕ := 12 * n * R + 3 * eIdx + 2

def other1 : ℕ → ℕ
  | 0 => 1
  | _ => 0

def other2 : ℕ → ℕ
  | 2 => 1
  | _ => 2

def tripleU (n R w r c : ℕ) : ℕ × ℕ × ℕ :=
  (idxA R w r c, idxB n R w r c, idxP n R w r c)

def tripleV (n R w r c : ℕ) : ℕ × ℕ × ℕ :=
  (idxA R w ((r + 1) % R) c, idxB n R w r c, idxD n R w r c)

def tripleW (n R w r c : ℕ) : ℕ × ℕ × ℕ :=
  (idxP n R w r (other1 c), idxP n R w r (other2 c), idxD n R w r c)

def tripleEu (n R eIdx u c : ℕ) : ℕ × ℕ × ℕ :=
  (idxP n R u (eIdx + 1) (other1 c), idxP n R u (eIdx + 1) (other2 c), idxT1 n R eIdx)

def tripleEv (n R eIdx v c : ℕ) : ℕ × ℕ × ℕ :=
  (idxP n R v (eIdx + 1) (other1 c), idxP n R v (eIdx + 1) (other2 c), idxT2 n R eIdx)

def tripleE0 (n R eIdx u v cu cv : ℕ) : ℕ × ℕ × ℕ :=
  let du := idxD n R u (eIdx + 1) cu
  let dv := idxD n R v (eIdx + 1) cv
  (min du dv, max du dv, idxT0 n R eIdx)

def distinctColorPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

def triplesU (n R : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun w =>
    (List.range R).flatMap fun r =>
      (List.range 3).map fun c => tripleU n R w r c

def triplesV (n R : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun w =>
    (List.range R).flatMap fun r =>
      (List.range 3).map fun c => tripleV n R w r c

def triplesW0 (n R : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun w =>
    (List.range 3).map fun c => tripleW n R w 0 c

def triplesForEdge (n R eIdx : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range n).flatMap fun w =>
    (List.range 3).map fun c =>
      if w = e.1 then tripleEu n R eIdx e.1 c
      else if w = e.2 then tripleEv n R eIdx e.2 c
      else tripleW n R w (eIdx + 1) c) ++
  distinctColorPairs.map fun p => tripleE0 n R eIdx e.1 e.2 p.1 p.2

def colTriplesAux (n R : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  triplesU n R ++ triplesV n R ++ triplesW0 n R ++
    es.zipIdx.flatMap fun p => triplesForEdge n R p.2 p.1

def colTriples (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  colTriplesAux n (colR es) es

def inT (x : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def ExactCover (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ C : Finset (ℕ × ℕ × ℕ),
    (∀ t ∈ C, t ∈ S) ∧
    (∀ x < 3 * q, ∃! t ∈ C, inT x t)

private theorem idx_bounds {n R w r c : ℕ} (hw : w < n) (hr : r < R) (hc : c < 3) :
    idxA R w r c < 3 * n * R ∧
    3 * n * R ≤ idxB n R w r c ∧ idxB n R w r c < 6 * n * R ∧
    6 * n * R ≤ idxP n R w r c ∧ idxP n R w r c < 9 * n * R ∧
    9 * n * R ≤ idxD n R w r c ∧ idxD n R w r c < 12 * n * R := by
  have h1 : w * R + r < n * R := by
    calc w * R + r < w * R + R := Nat.add_lt_add_left hr _
      _ = (w + 1) * R := by ring
      _ ≤ n * R := Nat.mul_le_mul_right R hw
  simp only [idxA, idxB, idxP, idxD]
  have h3 : 3 * n * R = 3 * (n * R) := by ring
  have h6 : 6 * n * R = 6 * (n * R) := by ring
  have h9 : 9 * n * R = 9 * (n * R) := by ring
  have h12 : 12 * n * R = 12 * (n * R) := by ring
  omega

private theorem idx_inj {R w₁ r₁ c₁ w₂ r₂ c₂ : ℕ}
    (hr₁ : r₁ < R) (hc₁ : c₁ < 3) (hr₂ : r₂ < R) (hc₂ : c₂ < 3)
    (h : 3 * (w₁ * R + r₁) + c₁ = 3 * (w₂ * R + r₂) + c₂) :
    w₁ = w₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by omega
  have hwr : w₁ * R + r₁ = w₂ * R + r₂ := by omega
  have hR : 0 < R := by omega
  have hw : w₁ = w₂ := by
    have hq : (R * w₁ + r₁) / R = (R * w₂ + r₂) / R := by
      rw [Nat.mul_comm R w₁, Nat.mul_comm R w₂, hwr]
    rw [Nat.mul_add_div hR, Nat.mul_add_div hR, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at hq
    omega
  subst hw
  exact ⟨rfl, by omega, hc⟩

private theorem other_lt {c : ℕ} (hc : c < 3) :
    other1 c < other2 c ∧ other2 c < 3 ∧ c ≠ other1 c ∧ c ≠ other2 c := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ => decide

private theorem other_mem {c x : ℕ} (hc : c < 3) (hx : x < 3) :
    (x = other1 c ∨ x = other2 c) ↔ x ≠ c := by
  match c, hc, x, hx with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => decide

private theorem mem_zipIdx_spec {α : Type} {l : List α} {x : α} {i : ℕ}
    (h : (x, i) ∈ l.zipIdx) : ∃ hi : i < l.length, l[i] = x ∧ x ∈ l :=
  ⟨(List.mem_zipIdx' h).1, (List.mem_zipIdx' h).2.symm, List.fst_mem_of_mem_zipIdx h⟩

private theorem getElem_mem_zipIdx {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    (l[i], i) ∈ l.zipIdx :=
  List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)

private theorem zipIdx_snd_pairwise {α : Type} (l : List α) :
    l.zipIdx.Pairwise fun p₁ p₂ => p₁.2 ≠ p₂.2 := by
  have aux : ∀ (l : List α) (k : ℕ), (l.zipIdx k).Pairwise fun p₁ p₂ => p₁.2 ≠ p₂.2 := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a l ih =>
      intro k
      simp only [List.zipIdx_cons, List.pairwise_cons]
      refine ⟨fun p hp => ?_, ih (k + 1)⟩
      have aux2 : ∀ (m : List α) (j : ℕ), p ∈ m.zipIdx j → j ≤ p.2 := by
        intro m
        induction m with
        | nil => intro j h; simp at h
        | cons b m ihm =>
          intro j h
          simp only [List.zipIdx_cons, List.mem_cons] at h
          rcases h with rfl | h
          · exact le_rfl
          · have := ihm (j + 1) h; omega
      have := aux2 l (k + 1) hp
      omega
  exact aux l 0

theorem colTriples_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (colTriples n es).length = 9 * n * colR es + 6 * es.length := by
  have hU : (triplesU n (colR es)).length = 3 * n * colR es := by
    simp [triplesU, List.length_flatMap, List.sum_replicate, mul_comm, mul_assoc]
  have hV : (triplesV n (colR es)).length = 3 * n * colR es := by
    simp [triplesV, List.length_flatMap, List.sum_replicate, mul_comm, mul_assoc]
  have hW0 : (triplesW0 n (colR es)).length = 3 * n := by
    simp [triplesW0, List.length_flatMap, List.sum_replicate, mul_comm]
  have hE : ∀ p ∈ es.zipIdx, (triplesForEdge n (colR es) p.2 p.1).length = 3 * n + 6 := by
    intro p _
    simp [triplesForEdge, distinctColorPairs, List.length_flatMap, List.sum_replicate, mul_comm]
  have hEF : (es.zipIdx.flatMap fun p => triplesForEdge n (colR es) p.2 p.1).length =
      es.length * (3 * n + 6) := by
    rw [List.length_flatMap, List.map_congr_left hE, List.map_const', List.length_zipIdx,
      List.sum_replicate, smul_eq_mul]
  change (triplesU n (colR es) ++ triplesV n (colR es) ++ triplesW0 n (colR es) ++
    es.zipIdx.flatMap fun p => triplesForEdge n (colR es) p.2 p.1).length = _
  simp only [List.length_append, hU, hV, hW0, hEF]
  simp only [colR]
  ring

theorem distinctColorPairs_mem {p : ℕ × ℕ} (h : p ∈ distinctColorPairs) :
    p.1 < 3 ∧ p.2 < 3 ∧ p.1 ≠ p.2 := by
  simp only [distinctColorPairs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem colTriples_mem_cases {n : ℕ} {es : List (ℕ × ℕ)} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ colTriples n es) :
    (∃ w < n, ∃ r < colR es, ∃ c < 3, t = tripleU n (colR es) w r c) ∨
    (∃ w < n, ∃ r < colR es, ∃ c < 3, t = tripleV n (colR es) w r c) ∨
    (∃ w < n, ∃ c < 3, t = tripleW n (colR es) w 0 c) ∨
    (∃ eIdx : ℕ, ∃ hi : eIdx < es.length, ∃ w < n, ∃ c < 3,
      t = if w = es[eIdx].1 then tripleEu n (colR es) eIdx es[eIdx].1 c
          else if w = es[eIdx].2 then tripleEv n (colR es) eIdx es[eIdx].2 c
          else tripleW n (colR es) w (eIdx + 1) c) ∨
    (∃ eIdx : ℕ, ∃ hi : eIdx < es.length, ∃ cu < 3, ∃ cv < 3, cu ≠ cv ∧
      t = tripleE0 n (colR es) eIdx es[eIdx].1 es[eIdx].2 cu cv) := by
  simp only [colTriples, colTriplesAux, triplesU, triplesV, triplesW0, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at ht
  rcases ht with ((⟨w, hw, r, hr, c, hc, rfl⟩ | ⟨w, hw, r, hr, c, hc, rfl⟩) |
    ⟨w, hw, c, hc, rfl⟩) | ⟨⟨e, eIdx⟩, hez, hte⟩
  · exact Or.inl ⟨w, hw, r, hr, c, hc, rfl⟩
  · exact Or.inr (Or.inl ⟨w, hw, r, hr, c, hc, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, hw, c, hc, rfl⟩))
  · obtain ⟨hi, hget, _⟩ := mem_zipIdx_spec hez
    subst hget
    simp only [triplesForEdge, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hte
    rcases hte with ⟨w, hw, c, hc, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eIdx, hi, w, hw, c, hc, rfl⟩)))
    · obtain ⟨h1, h2, hne⟩ := distinctColorPairs_mem hp
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eIdx, hi, p.1, h1, p.2, h2, hne, rfl⟩)))

theorem colTriples_ordered {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ colTriples n es, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * colQ n es := by
  intro t ht
  have hR : 0 < colR es := Nat.succ_pos _
  have hq : 3 * colQ n es = 12 * n * colR es + 3 * es.length := by simp [colQ]; ring
  rcases colTriples_mem_cases ht with ⟨w, hw, r, hr, c, hc, rfl⟩ | ⟨w, hw, r, hr, c, hc, rfl⟩ |
    ⟨w, hw, c, hc, rfl⟩ | ⟨eIdx, hi, w, hw, c, hc, rfl⟩ | ⟨eIdx, hi, cu, hcu, cv, hcv, _, rfl⟩
  · have := idx_bounds hw hr hc; simp only [tripleU, hq]; omega
  · have := idx_bounds hw (Nat.mod_lt (r + 1) hR) hc; have := idx_bounds hw hr hc
    simp only [tripleV, hq]; omega
  · have ho := other_lt hc
    have hb1 := idx_bounds hw hR (by omega : other1 c < 3)
    have hb2 := idx_bounds hw hR (by omega : other2 c < 3)
    have hb3 := idx_bounds hw hR hc
    simp only [tripleW, idxP, hq] at hb1 hb2 hb3 ⊢; omega
  · obtain ⟨hu, hv, _⟩ := hb es[eIdx] (List.getElem_mem hi)
    have hr : eIdx + 1 < colR es := by simp [colR]; omega
    have ho := other_lt hc
    split_ifs
    · have hb1 := idx_bounds hu hr (by omega : other1 c < 3)
      have hb2 := idx_bounds hu hr (by omega : other2 c < 3)
      simp only [tripleEu, idxP, idxT1, hq] at hb1 hb2 ⊢; omega
    · have hb1 := idx_bounds hv hr (by omega : other1 c < 3)
      have hb2 := idx_bounds hv hr (by omega : other2 c < 3)
      simp only [tripleEv, idxP, idxT2, hq] at hb1 hb2 ⊢; omega
    · have hb1 := idx_bounds hw hr (by omega : other1 c < 3)
      have hb2 := idx_bounds hw hr (by omega : other2 c < 3)
      have hb3 := idx_bounds hw hr hc
      simp only [tripleW, idxP, hq] at hb1 hb2 hb3 ⊢; omega
  · obtain ⟨hu, hv, huv⟩ := hb es[eIdx] (List.getElem_mem hi)
    have hr : eIdx + 1 < colR es := by simp [colR]; omega
    have hdu := idx_bounds hu hr hcu; have hdv := idx_bounds hv hr hcv
    have hne : idxD n (colR es) es[eIdx].1 (eIdx + 1) cu ≠
        idxD n (colR es) es[eIdx].2 (eIdx + 1) cv := by
      intro heq; simp only [idxD] at heq
      exact huv (idx_inj (w₁ := es[eIdx].1) (w₂ := es[eIdx].2) hr hcu hr hcv (by omega)).1
    simp only [tripleE0, idxT0, hq]; omega

theorem colTriples_fst_snd_nodup {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ((colTriples n es).map fun t => (t.1, t.2.1)).Nodup := by
  set R := colR es
  have hR2 : 2 ≤ R := by simp [R, colR]; omega
  have hR0 : 0 < R := by omega
  let pU := (triplesU n R).map fun t => (t.1, t.2.1)
  let pV := (triplesV n R).map fun t => (t.1, t.2.1)
  let pW0 := (triplesW0 n R).map fun t => (t.1, t.2.1)
  let pE := (es.zipIdx.flatMap fun p => triplesForEdge n R p.2 p.1).map fun t => (t.1, t.2.1)
  simp only [colTriples, colTriplesAux, List.map_append]
  change (pU ++ pV ++ pW0 ++ pE).Nodup
  have hU_nd : pU.Nodup := by
    have : pU = (List.range n).flatMap fun w => (List.range R).flatMap fun r =>
        (List.range 3).map fun c => (idxA R w r c, idxB n R w r c) := by
      simp [pU, triplesU, tripleU, List.map_flatMap, List.map_map, Function.comp_def]
    rw [this]
    refine List.nodup_flatMap.2 ⟨fun w _ => List.nodup_flatMap.2 ⟨fun r _ => ?_, ?_⟩, ?_⟩
    · refine List.Nodup.map (fun c₁ c₂ h => by simp [idxA] at h; omega) List.nodup_range
    · refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hne => ?_) List.nodup_range
      simp only [List.disjoint_iff_ne, List.mem_map, List.mem_range]
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
      simp only [Prod.mk.injEq, idxA] at heq
      exact hne (idx_inj (w₁ := w) (w₂ := w) (List.mem_range.1 hr₁) hc₁
        (List.mem_range.1 hr₂) hc₂ heq.1).2.1
    · refine List.Pairwise.imp_of_mem (fun {w₁ w₂} _ _ hne => ?_) List.nodup_range
      simp only [List.disjoint_iff_ne, List.mem_flatMap, List.mem_map, List.mem_range]
      rintro _ ⟨r₁, hr₁, c₁, hc₁, rfl⟩ _ ⟨r₂, hr₂, c₂, hc₂, rfl⟩ heq
      simp only [Prod.mk.injEq, idxA] at heq
      exact hne (idx_inj (w₁ := w₁) (w₂ := w₂) hr₁ hc₁ hr₂ hc₂ heq.1).1
  have hV_nd : pV.Nodup := by
    have : pV = (List.range n).flatMap fun w => (List.range R).flatMap fun r =>
        (List.range 3).map fun c => (idxA R w ((r + 1) % R) c, idxB n R w r c) := by
      simp [pV, triplesV, tripleV, List.map_flatMap, List.map_map, Function.comp_def]
    rw [this]
    refine List.nodup_flatMap.2 ⟨fun w _ => List.nodup_flatMap.2 ⟨fun r _ => ?_, ?_⟩, ?_⟩
    · refine List.Nodup.map (fun c₁ c₂ h => by simp [idxB] at h; omega) List.nodup_range
    · refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hne => ?_) List.nodup_range
      simp only [List.disjoint_iff_ne, List.mem_map, List.mem_range]
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
      simp only [Prod.mk.injEq, idxB] at heq
      exact hne (idx_inj (w₁ := w) (w₂ := w) (List.mem_range.1 hr₁) hc₁
        (List.mem_range.1 hr₂) hc₂ (by omega)).2.1
    · refine List.Pairwise.imp_of_mem (fun {w₁ w₂} _ _ hne => ?_) List.nodup_range
      simp only [List.disjoint_iff_ne, List.mem_flatMap, List.mem_map, List.mem_range]
      rintro _ ⟨r₁, hr₁, c₁, hc₁, rfl⟩ _ ⟨r₂, hr₂, c₂, hc₂, rfl⟩ heq
      simp only [Prod.mk.injEq, idxB] at heq
      exact hne (idx_inj (w₁ := w₁) (w₂ := w₂) hr₁ hc₁ hr₂ hc₂ (by omega)).1
  have hW0_nd : pW0.Nodup := by
    have : pW0 = (List.range n).flatMap fun w =>
        (List.range 3).map fun c => (idxP n R w 0 (other1 c), idxP n R w 0 (other2 c)) := by
      simp [pW0, triplesW0, tripleW, List.map_flatMap, List.map_map, Function.comp_def]
    rw [this]
    refine List.nodup_flatMap.2 ⟨fun w _ => ?_, ?_⟩
    · refine List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ h => ?_) List.nodup_range
      simp only [List.mem_range] at hc₁ hc₂
      simp only [Prod.mk.injEq, idxP] at h
      match c₁, hc₁, c₂, hc₂ with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
      | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ =>
        simp [other1, other2] at h
    · refine List.Pairwise.imp_of_mem (fun {w₁ w₂} _ _ hne => ?_) List.nodup_range
      simp only [List.disjoint_iff_ne, List.mem_map, List.mem_range]
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
      simp only [Prod.mk.injEq, idxP] at heq
      have ho₁ := other_lt hc₁; have ho₂ := other_lt hc₂
      exact hne (idx_inj (w₁ := w₁) (w₂ := w₂) hR0 (by omega) hR0 (by omega) (by omega)).1
  have hE_nd : pE.Nodup := by
    have hEF : pE = es.zipIdx.flatMap fun p =>
        (triplesForEdge n R p.2 p.1).map fun t => (t.1, t.2.1) := by
      simp [pE, List.map_flatMap]
    rw [hEF]
    refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · rintro ⟨e, eIdx⟩ hez
      obtain ⟨heIdx, _, heMem⟩ := mem_zipIdx_spec hez
      obtain ⟨hu, hv, huv⟩ := hb e heMem
      have hr : eIdx + 1 < R := by simp [R, colR]; omega
      simp only [triplesForEdge, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
      refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun w _ => ?_, ?_⟩
        · refine List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ h => ?_) List.nodup_range
          simp only [List.mem_range] at hc₁ hc₂
          split_ifs at h
          all_goals simp only [tripleEu, tripleEv, tripleW, Prod.mk.injEq, idxP] at h
          all_goals
            match c₁, hc₁, c₂, hc₂ with
            | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
            | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ =>
              simp [other1, other2] at h
        · refine List.Pairwise.imp_of_mem (fun {w₁ w₂} _ _ hne => ?_) List.nodup_range
          simp only [List.disjoint_iff_ne, List.mem_map, List.mem_range]
          rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
          have ho₁ := other_lt hc₁; have ho₂ := other_lt hc₂
          split_ifs at heq <;> subst_vars <;>
            simp only [tripleEu, tripleEv, tripleW, Prod.mk.injEq, idxP] at heq <;>
            exact hne (idx_inj (w₁ := _) (w₂ := _) hr (by omega) hr (by omega) (by omega)).1
      · refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ h => ?_) (by decide : distinctColorPairs.Nodup)
        have h1 := distinctColorPairs_mem hp₁
        have h2 := distinctColorPairs_mem hp₂
        simp only [tripleE0, Prod.mk.injEq] at h
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · have hm₁ : idxD n R e.1 (eIdx + 1) p₁.1 < idxD n R e.2 (eIdx + 1) p₁.2 := by
            simp only [idxD]; have : (e.1 + 1) * R ≤ e.2 * R := Nat.mul_le_mul_right R hlt
            have : e.1 * R + (eIdx + 1) < e.2 * R := by nlinarith
            omega
          have hm₂ : idxD n R e.1 (eIdx + 1) p₂.1 < idxD n R e.2 (eIdx + 1) p₂.2 := by
            simp only [idxD]; have : (e.1 + 1) * R ≤ e.2 * R := Nat.mul_le_mul_right R hlt
            have : e.1 * R + (eIdx + 1) < e.2 * R := by nlinarith
            omega
          rw [min_eq_left hm₁.le, min_eq_left hm₂.le, max_eq_right hm₁.le, max_eq_right hm₂.le] at h
          simp only [idxD] at h; exact Prod.ext (by omega) (by omega)
        · have hm₁ : idxD n R e.2 (eIdx + 1) p₁.2 < idxD n R e.1 (eIdx + 1) p₁.1 := by
            simp only [idxD]; have : (e.2 + 1) * R ≤ e.1 * R := Nat.mul_le_mul_right R hgt
            have : e.2 * R + (eIdx + 1) < e.1 * R := by nlinarith
            omega
          have hm₂ : idxD n R e.2 (eIdx + 1) p₂.2 < idxD n R e.1 (eIdx + 1) p₂.1 := by
            simp only [idxD]; have : (e.2 + 1) * R ≤ e.1 * R := Nat.mul_le_mul_right R hgt
            have : e.2 * R + (eIdx + 1) < e.1 * R := by nlinarith
            omega
          rw [min_eq_right hm₁.le, min_eq_right hm₂.le, max_eq_left hm₁.le, max_eq_left hm₂.le] at h
          simp only [idxD] at h; exact Prod.ext (by omega) (by omega)
      · intro x hx y hy heq
        subst heq
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
        obtain ⟨w, hw, c, hc, rfl⟩ := hx
        obtain ⟨p, hp, hpe⟩ := hy
        have hp' := distinctColorPairs_mem hp
        have ho := other_lt hc
        have hdu := idx_bounds hu hr hp'.1; have hdv := idx_bounds hv hr hp'.2.1
        have hlo : 9 * n * R ≤ (tripleE0 n R eIdx e.1 e.2 p.1 p.2).1 := by
          simp only [tripleE0]; omega
        split_ifs at hpe <;> subst_vars
        · have hb1 := idx_bounds hu hr (by omega : other1 c < 3)
          simp only [tripleEu, Prod.mk.injEq] at hpe; omega
        · have hb1 := idx_bounds hv hr (by omega : other1 c < 3)
          simp only [tripleEv, Prod.mk.injEq] at hpe; omega
        · have hb1 := idx_bounds hw hr (by omega : other1 c < 3)
          simp only [tripleW, Prod.mk.injEq] at hpe; omega
    · refine (zipIdx_snd_pairwise es).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
      have hi₁ := (mem_zipIdx_spec hp₁).1; have hi₂ := (mem_zipIdx_spec hp₂).1
      have hr₁ : p₁.2 + 1 < R := by simp [R, colR]; omega
      have hr₂ : p₂.2 + 1 < R := by simp [R, colR]; omega
      obtain ⟨hu₁, hv₁, _⟩ := hb p₁.1 (mem_zipIdx_spec hp₁).2.2
      obtain ⟨hu₂, hv₂, _⟩ := hb p₂.1 (mem_zipIdx_spec hp₂).2.2
      simp only [List.disjoint_iff_ne, List.mem_map]
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ heq
      have hr_of : ∀ {eIdx : ℕ} {e : ℕ × ℕ} {t : ℕ × ℕ × ℕ},
          eIdx + 1 < R → e.1 < n → e.2 < n → t ∈ triplesForEdge n R eIdx e →
          (t.1 < 9 * n * R ∧ ((t.1 - 6 * n * R) / 3) % R = eIdx + 1) ∨
          (9 * n * R ≤ t.1 ∧ ((t.1 - 9 * n * R) / 3) % R = eIdx + 1) := by
        intro eIdx e t hre hue hve hte
        simp only [triplesForEdge, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hte
        rcases hte with ⟨w, hw, c, hc, rfl⟩ | ⟨q, hq, rfl⟩
        · left
          have ho := other_lt hc
          split_ifs
          · have hb' := idx_bounds hue hre (by omega : other1 c < 3)
            refine ⟨by simp only [tripleEu]; exact hb'.2.2.2.2.1, ?_⟩
            simp only [tripleEu, idxP]
            rw [show 6 * n * R + 3 * (e.1 * R + (eIdx + 1)) + other1 c - 6 * n * R =
              3 * (e.1 * R + (eIdx + 1)) + other1 c by omega,
              Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
              Nat.add_zero, Nat.mul_add_mod_of_lt hre]
          · have hb' := idx_bounds hve hre (by omega : other1 c < 3)
            refine ⟨by simp only [tripleEv]; exact hb'.2.2.2.2.1, ?_⟩
            simp only [tripleEv, idxP]
            rw [show 6 * n * R + 3 * (e.2 * R + (eIdx + 1)) + other1 c - 6 * n * R =
              3 * (e.2 * R + (eIdx + 1)) + other1 c by omega,
              Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
              Nat.add_zero, Nat.mul_add_mod_of_lt hre]
          · have hb' := idx_bounds hw hre (by omega : other1 c < 3)
            refine ⟨by simp only [tripleW]; exact hb'.2.2.2.2.1, ?_⟩
            simp only [tripleW, idxP]
            rw [show 6 * n * R + 3 * (w * R + (eIdx + 1)) + other1 c - 6 * n * R =
              3 * (w * R + (eIdx + 1)) + other1 c by omega,
              Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
              Nat.add_zero, Nat.mul_add_mod_of_lt hre]
        · right
          have hq' := distinctColorPairs_mem hq
          simp only [tripleE0]
          rcases min_choice (idxD n R e.1 (eIdx + 1) q.1) (idxD n R e.2 (eIdx + 1) q.2) with hm | hm
          · rw [hm]
            refine ⟨by simp only [idxD]; omega, ?_⟩
            simp only [idxD]
            rw [show 9 * n * R + 3 * (e.1 * R + (eIdx + 1)) + q.1 - 9 * n * R =
              3 * (e.1 * R + (eIdx + 1)) + q.1 by omega,
              Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hq'.1,
              Nat.add_zero, Nat.mul_add_mod_of_lt hre]
          · rw [hm]
            refine ⟨by simp only [idxD]; omega, ?_⟩
            simp only [idxD]
            rw [show 9 * n * R + 3 * (e.2 * R + (eIdx + 1)) + q.2 - 9 * n * R =
              3 * (e.2 * R + (eIdx + 1)) + q.2 by omega,
              Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hq'.2.1,
              Nat.add_zero, Nat.mul_add_mod_of_lt hre]
      have h1 := hr_of hr₁ hu₁ hv₁ ht₁
      have h2 := hr_of hr₂ hu₂ hv₂ ht₂
      have ht1 : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
      rw [ht1] at h1
      rcases h1 with ⟨ha, hb1⟩ | ⟨ha, hb1⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> omega
  have hUV : ∀ a ∈ pU, ∀ b ∈ pV, a ≠ b := by
    simp only [pU, pV, triplesU, triplesV, List.mem_map, List.mem_flatMap, List.mem_range]
    rintro _ ⟨_, ⟨w₁, _, r₁, hr₁, c₁, hc₁, rfl⟩, rfl⟩ _ ⟨_, ⟨w₂, _, r₂, hr₂, c₂, hc₂, rfl⟩, rfl⟩ h
    simp only [tripleU, tripleV, Prod.mk.injEq, idxA, idxB] at h
    have ⟨hw, hr, hc⟩ := idx_inj (w₁ := w₁) (w₂ := w₂) hr₁ hc₁ hr₂ hc₂ (by omega)
    subst hw hr hc
    have hrm : (r₁ + 1) % R = r₁ :=
      (idx_inj (w₁ := w₁) (w₂ := w₁) hr₁ hc₁ (Nat.mod_lt _ hR0) hc₁ h.1).2.1.symm
    by_cases hlt : r₁ + 1 < R
    · rw [Nat.mod_eq_of_lt hlt] at hrm; omega
    · have : r₁ + 1 = R := by omega
      rw [this, Nat.mod_self] at hrm; omega
  have hUV_lo : ∀ x ∈ pU ++ pV, x.1 < 3 * n * R := by
    intro x hx
    simp only [List.mem_append, pU, pV, triplesU, triplesV, List.mem_map, List.mem_flatMap,
      List.mem_range] at hx
    rcases hx with ⟨_, ⟨w, hw, r, hr, c, hc, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, r, hr, c, hc, rfl⟩, rfl⟩
    · exact (idx_bounds hw hr hc).1
    · exact (idx_bounds hw (Nat.mod_lt _ hR0) hc).1
  have hW0_hi : ∀ x ∈ pW0, 6 * n * R ≤ x.1 ∧ x.1 < 9 * n * R ∧ ((x.1 - 6 * n * R) / 3) % R = 0 := by
    intro x hx
    simp only [pW0, triplesW0, List.mem_map, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨_, ⟨w, hw, c, hc, rfl⟩, rfl⟩ := hx
    have ho := other_lt hc
    have hb' := idx_bounds hw hR0 (by omega : other1 c < 3)
    refine ⟨by simp only [tripleW]; exact hb'.2.2.2.1,
      by simp only [tripleW]; exact hb'.2.2.2.2.1, ?_⟩
    simp only [tripleW, idxP]
    rw [show 6 * n * R + 3 * (w * R + 0) + other1 c - 6 * n * R = 3 * (w * R) + other1 c by omega,
      Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
      Nat.add_zero, Nat.mul_mod_left]
  have hE_hi : ∀ x ∈ pE, 6 * n * R ≤ x.1 ∧
      (x.1 < 9 * n * R → ((x.1 - 6 * n * R) / 3) % R ≠ 0) := by
    intro x hx
    simp only [pE, List.mem_map, List.mem_flatMap] at hx
    obtain ⟨t, ⟨⟨e, eIdx⟩, hez, hte⟩, rfl⟩ := hx
    obtain ⟨heIdx, _, heMem⟩ := mem_zipIdx_spec hez
    have hr : eIdx + 1 < R := by simp [R, colR]; omega
    obtain ⟨hu, hv, _⟩ := hb e heMem
    simp only [triplesForEdge, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hte
    rcases hte with ⟨w, hw, c, hc, rfl⟩ | ⟨q, hq, rfl⟩
    · have ho := other_lt hc
      split_ifs
      · refine ⟨by simp only [tripleEu, idxP]; omega, fun _ => ?_⟩
        simp only [tripleEu, idxP]
        rw [show 6 * n * R + 3 * (e.1 * R + (eIdx + 1)) + other1 c - 6 * n * R =
          3 * (e.1 * R + (eIdx + 1)) + other1 c by omega,
          Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
          Nat.add_zero, Nat.mul_add_mod_of_lt hr]; omega
      · refine ⟨by simp only [tripleEv, idxP]; omega, fun _ => ?_⟩
        simp only [tripleEv, idxP]
        rw [show 6 * n * R + 3 * (e.2 * R + (eIdx + 1)) + other1 c - 6 * n * R =
          3 * (e.2 * R + (eIdx + 1)) + other1 c by omega,
          Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
          Nat.add_zero, Nat.mul_add_mod_of_lt hr]; omega
      · refine ⟨by simp only [tripleW, idxP]; omega, fun _ => ?_⟩
        simp only [tripleW, idxP]
        rw [show 6 * n * R + 3 * (w * R + (eIdx + 1)) + other1 c - 6 * n * R =
          3 * (w * R + (eIdx + 1)) + other1 c by omega,
          Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega : other1 c < 3),
          Nat.add_zero, Nat.mul_add_mod_of_lt hr]; omega
    · have h69 : 6 * n * R ≤ 9 * n * R := by nlinarith
      refine ⟨by simp only [tripleE0, idxD]; omega, fun hlt => ?_⟩
      simp only [tripleE0, idxD] at hlt; omega
  have h36 : 3 * n * R ≤ 6 * n * R := by nlinarith
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨hU_nd, hV_nd, hUV⟩,
    hW0_nd, fun a ha b hb hab => by
      subst hab; have := hUV_lo a ha; have := (hW0_hi a hb).1; omega⟩,
    hE_nd, fun a ha b hb hab => ?_⟩
  subst hab
  rcases List.mem_append.1 ha with ha | ha
  · have := hUV_lo a ha; have := (hE_hi a hb).1; omega
  · have h1 := hW0_hi a ha; have h2 := hE_hi a hb; exact h2.2 h1.2.1 h1.2.2

-- Soundness of `colTriples`: an exact cover yields a proper 3-coloring.
private theorem colProper_of_exactCover {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hxc : ExactCover (colQ n es) (colTriples n es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  obtain ⟨C, hCS, hcov⟩ := hxc
  have hR2 : 2 ≤ colR es := by simp [colR]; omega
  have hR0 : 0 < colR es := by omega
  have hq : 3 * colQ n es = 12 * n * colR es + 3 * es.length := by simp [colQ]; ring
  have hsucc_mod_inj : ∀ {r r' : ℕ}, r < colR es → r' < colR es →
      (r + 1) % colR es = (r' + 1) % colR es → r = r' := by
    intro r r' hr hr' h
    by_cases h1 : r + 1 < colR es <;> by_cases h2 : r' + 1 < colR es
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have : r' + 1 = colR es := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
    · have : r + 1 = colR es := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  have hsucc_mod_ne : ∀ {r : ℕ}, r < colR es → (r + 1) % colR es ≠ r := by
    intro r hr h
    by_cases h1 : r + 1 < colR es
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : r + 1 = colR es := by omega
      rw [this, Nat.mod_self] at h; omega
  -- Helper: block bounds for any triple in colTriples
  have hT_blk : ∀ {t : ℕ × ℕ × ℕ} {x : ℕ}, t ∈ colTriples n es → inT x t →
      (x < 3 * n * colR es →
        ∃ w < n, ∃ r < colR es, ∃ c < 3,
          (t = tripleU n (colR es) w r c ∧ x = idxA (colR es) w r c) ∨
          (t = tripleV n (colR es) w r c ∧ x = idxA (colR es) w ((r + 1) % colR es) c)) ∧
      (3 * n * colR es ≤ x → x < 6 * n * colR es →
        ∃ w < n, ∃ r < colR es, ∃ c < 3,
          (t = tripleU n (colR es) w r c ∨ t = tripleV n (colR es) w r c) ∧
          x = idxB n (colR es) w r c) ∧
      (6 * n * colR es ≤ x → x < 9 * n * colR es →
        (∃ w < n, ∃ r < colR es, ∃ c < 3,
          t = tripleU n (colR es) w r c ∧ x = idxP n (colR es) w r c) ∨
        (∃ w < n, ∃ c < 3, t = tripleW n (colR es) w 0 c ∧
          (x = idxP n (colR es) w 0 (other1 c) ∨ x = idxP n (colR es) w 0 (other2 c))) ∨
        (∃ eIdx < es.length, ∃ w < n, ∃ c < 3,
          x = idxP n (colR es) w (eIdx + 1) (other1 c) ∨
          x = idxP n (colR es) w (eIdx + 1) (other2 c))) ∧
      (9 * n * colR es ≤ x → x < 12 * n * colR es →
        (∃ w < n, ∃ r < colR es, ∃ c < 3,
          t = tripleV n (colR es) w r c ∧ x = idxD n (colR es) w r c) ∨
        (∃ w < n, ∃ c < 3, t = tripleW n (colR es) w 0 c ∧ x = idxD n (colR es) w 0 c) ∨
        (∃ eIdx < es.length, ∃ w < n, ∃ c < 3, x = idxD n (colR es) w (eIdx + 1) c)) ∧
      (12 * n * colR es ≤ x →
        (∃ eIdx : ℕ, ∃ hi : eIdx < es.length,
          x = idxT1 n (colR es) eIdx ∨ x = idxT2 n (colR es) eIdx) ∨
        (∃ eIdx : ℕ, ∃ hi : eIdx < es.length, ∃ cu < 3, ∃ cv < 3, cu ≠ cv ∧
          t = tripleE0 n (colR es) eIdx es[eIdx].1 es[eIdx].2 cu cv ∧
          x = idxT0 n (colR es) eIdx)) := by
    intro t x ht hin
    rcases colTriples_mem_cases ht with ⟨w, hw, r, hr, c, hc, rfl⟩ | ⟨w, hw, r, hr, c, hc, rfl⟩ |
      ⟨w, hw, c, hc, rfl⟩ | ⟨eIdx, hi, w, hw, c, hc, rfl⟩ |
      ⟨eIdx, hi, cu, hcu, cv, hcv, hne, rfl⟩
    · have hb' := idx_bounds hw hr hc
      simp only [inT, tripleU] at hin
      refine ⟨fun h => ⟨w, hw, r, hr, c, hc, Or.inl ⟨rfl, by omega⟩⟩,
        fun h1 h2 => ⟨w, hw, r, hr, c, hc, Or.inl rfl, by omega⟩,
        fun h1 h2 => Or.inl ⟨w, hw, r, hr, c, hc, rfl, by omega⟩,
        fun h1 h2 => by omega, fun h => by omega⟩
    · have hb1 := idx_bounds hw (Nat.mod_lt (r + 1) hR0) hc; have hb2 := idx_bounds hw hr hc
      simp only [inT, tripleV] at hin
      refine ⟨fun h => ⟨w, hw, r, hr, c, hc, Or.inr ⟨rfl, by omega⟩⟩,
        fun h1 h2 => ⟨w, hw, r, hr, c, hc, Or.inr rfl, by omega⟩,
        fun h1 h2 => by omega,
        fun h1 h2 => Or.inl ⟨w, hw, r, hr, c, hc, rfl, by omega⟩, fun h => by omega⟩
    · have ho := other_lt hc
      have hb1 := idx_bounds hw hR0 (by omega : other1 c < 3)
      have hb2 := idx_bounds hw hR0 (by omega : other2 c < 3)
      have hb3 := idx_bounds hw hR0 hc
      simp only [inT, tripleW] at hin
      refine ⟨fun h => by omega, fun h1 h2 => by omega,
        fun h1 h2 => Or.inr (Or.inl ⟨w, hw, c, hc, rfl, by omega⟩),
        fun h1 h2 => Or.inr (Or.inl ⟨w, hw, c, hc, rfl, by omega⟩), fun h => by omega⟩
    · obtain ⟨hu, hv, _⟩ := hb es[eIdx] (List.getElem_mem hi)
      have hre : eIdx + 1 < colR es := by simp [colR]; omega
      have ho := other_lt hc
      split_ifs at hin
      · have hb1 := idx_bounds hu hre (by omega : other1 c < 3)
        have hb2 := idx_bounds hu hre (by omega : other2 c < 3)
        simp only [inT, tripleEu, idxT1] at hin
        refine ⟨fun h => by omega, fun h1 h2 => by omega,
          fun h1 h2 => Or.inr (Or.inr ⟨eIdx, hi, es[eIdx].1, hu, c, hc, by omega⟩),
          fun h1 h2 => by omega,
          fun h => Or.inl ⟨eIdx, hi, Or.inl (by simp only [idxT1]; omega)⟩⟩
      · have hb1 := idx_bounds hv hre (by omega : other1 c < 3)
        have hb2 := idx_bounds hv hre (by omega : other2 c < 3)
        simp only [inT, tripleEv, idxT2] at hin
        refine ⟨fun h => by omega, fun h1 h2 => by omega,
          fun h1 h2 => Or.inr (Or.inr ⟨eIdx, hi, es[eIdx].2, hv, c, hc, by omega⟩),
          fun h1 h2 => by omega,
          fun h => Or.inl ⟨eIdx, hi, Or.inr (by simp only [idxT2]; omega)⟩⟩
      · have hb1 := idx_bounds hw hre (by omega : other1 c < 3)
        have hb2 := idx_bounds hw hre (by omega : other2 c < 3)
        have hb3 := idx_bounds hw hre hc
        simp only [inT, tripleW] at hin
        refine ⟨fun h => by omega, fun h1 h2 => by omega,
          fun h1 h2 => Or.inr (Or.inr ⟨eIdx, hi, w, hw, c, hc, by omega⟩),
          fun h1 h2 => Or.inr (Or.inr ⟨eIdx, hi, w, hw, c, hc, by omega⟩), fun h => by omega⟩
    · obtain ⟨hu, hv, _⟩ := hb es[eIdx] (List.getElem_mem hi)
      have hre : eIdx + 1 < colR es := by simp [colR]; omega
      have hdu := idx_bounds hu hre hcu; have hdv := idx_bounds hv hre hcv
      simp only [inT, tripleE0] at hin
      have hlo : 9 * n * colR es ≤ min (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
          (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) := by omega
      have hhi : max (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
          (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) < 12 * n * colR es := by omega
      have ht0 : 12 * n * colR es ≤ idxT0 n (colR es) eIdx := by simp [idxT0]
      refine ⟨fun h => by omega, fun h1 h2 => by omega, fun h1 h2 => by omega,
        fun h1 h2 => Or.inr (Or.inr ?_),
        fun h => Or.inr ⟨eIdx, hi, cu, hcu, cv, hcv, hne, rfl, by omega⟩⟩
      rcases hin with h | h | h
      · rcases min_choice (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
          (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) with hm' | hm'
        · exact ⟨eIdx, hi, es[eIdx].1, hu, cu, hcu, hm' ▸ h⟩
        · exact ⟨eIdx, hi, es[eIdx].2, hv, cv, hcv, hm' ▸ h⟩
      · rcases max_choice (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
          (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) with hm' | hm'
        · exact ⟨eIdx, hi, es[eIdx].1, hu, cu, hcu, hm' ▸ h⟩
        · exact ⟨eIdx, hi, es[eIdx].2, hv, cv, hcv, hm' ▸ h⟩
      · omega
  -- Ring propagation
  have hUV_iff : ∀ {w r c : ℕ}, w < n → r < colR es → c < 3 →
      (tripleU n (colR es) w r c ∈ C ↔ tripleV n (colR es) w r c ∉ C) := by
    intro w r c hw hr hc
    have hb' := idx_bounds hw hr hc
    obtain ⟨t, ⟨htC, htIn⟩, huniq⟩ := hcov _ (by omega : idxB n (colR es) w r c < 3 * colQ n es)
    have hne : tripleU n (colR es) w r c ≠ tripleV n (colR es) w r c := by
      intro heq
      have h1 : idxA (colR es) w r c = idxA (colR es) w ((r + 1) % colR es) c :=
        congrArg Prod.fst heq
      simp only [idxA] at h1
      exact hsucc_mod_ne hr (idx_inj (w₁ := w) (w₂ := w) hr hc (Nat.mod_lt _ hR0) hc h1).2.1.symm
    constructor
    · intro hU hV
      exact hne ((huniq _ ⟨hU, Or.inr (Or.inl rfl)⟩).trans (huniq _ ⟨hV, Or.inr (Or.inl rfl)⟩).symm)
    · intro hV
      obtain ⟨w', _, r', hr', c', hc', hcase, heq⟩ :=
        (hT_blk (hCS _ htC) htIn).2.1 hb'.2.1 hb'.2.2.1
      simp only [idxB] at heq
      obtain ⟨rfl, rfl, rfl⟩ := idx_inj (w₁ := w) (w₂ := w') hr hc hr' hc' (by omega)
      rcases hcase with rfl | rfl
      · exact htC
      · exact absurd htC hV
  have hVU_step : ∀ {w r c : ℕ}, w < n → r < colR es → c < 3 →
      (tripleU n (colR es) w ((r + 1) % colR es) c ∈ C ↔ tripleV n (colR es) w r c ∉ C) := by
    intro w r c hw hr hc
    have hrm : (r + 1) % colR es < colR es := Nat.mod_lt _ hR0
    have hb' := idx_bounds hw hrm hc
    obtain ⟨t, ⟨htC, htIn⟩, huniq⟩ :=
      hcov _ (by omega : idxA (colR es) w ((r + 1) % colR es) c < 3 * colQ n es)
    have hne : tripleU n (colR es) w ((r + 1) % colR es) c ≠ tripleV n (colR es) w r c := by
      intro heq
      have h2 : idxB n (colR es) w ((r + 1) % colR es) c = idxB n (colR es) w r c :=
        congrArg (fun p => p.2.1) heq
      simp only [idxB] at h2
      exact hsucc_mod_ne hr (idx_inj (w₁ := w) (w₂ := w) hrm hc hr hc (by omega)).2.1
    constructor
    · intro hU hV
      exact hne ((huniq _ ⟨hU, Or.inl rfl⟩).trans (huniq _ ⟨hV, Or.inl rfl⟩).symm)
    · intro hV
      obtain ⟨w', _, r', hr', c', hc', ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ :=
        (hT_blk (hCS _ htC) htIn).1 hb'.1
      · simp only [idxA] at heq
        obtain ⟨rfl, hr', rfl⟩ := idx_inj (w₁ := w) (w₂ := w') hrm hc hr' hc' heq
        rw [← hr'] at htC; exact htC
      · simp only [idxA] at heq
        obtain ⟨rfl, hrm', rfl⟩ :=
          idx_inj (w₁ := w) (w₂ := w') hrm hc (Nat.mod_lt _ hR0) hc' heq
        have := hsucc_mod_inj hr hr' hrm'
        subst this; exact absurd htC hV
  have hU_const : ∀ {w r c : ℕ}, w < n → r < colR es → c < 3 →
      (tripleU n (colR es) w r c ∈ C ↔ tripleU n (colR es) w 0 c ∈ C) := by
    intro w r c hw hr hc
    induction r with
    | zero => exact Iff.rfl
    | succ r ih =>
      have hr' : r < colR es := by omega
      have hmod : (r + 1) % colR es = r + 1 := Nat.mod_eq_of_lt hr
      rw [← hmod, hVU_step hw hr' hc, ← hUV_iff hw hr' hc, ih hr']
  have hW0_iff : ∀ {w c : ℕ}, w < n → c < 3 →
      (tripleW n (colR es) w 0 c ∈ C ↔ tripleU n (colR es) w 0 c ∈ C) := by
    intro w c hw hc
    rw [hUV_iff hw hR0 hc]
    have hb' := idx_bounds hw hR0 hc
    obtain ⟨t, ⟨htC, htIn⟩, huniq⟩ := hcov _ (by omega : idxD n (colR es) w 0 c < 3 * colQ n es)
    have hne : tripleW n (colR es) w 0 c ≠ tripleV n (colR es) w 0 c := by
      intro heq
      have h1 : idxP n (colR es) w 0 (other1 c) = idxA (colR es) w (1 % colR es) c :=
        congrArg Prod.fst heq
      have ho := other_lt hc
      have := idx_bounds hw hR0 (by omega : other1 c < 3)
      have := idx_bounds hw (Nat.mod_lt 1 hR0) hc; omega
    constructor
    · intro hW hV
      exact hne ((huniq _ ⟨hW, Or.inr (Or.inr rfl)⟩).trans (huniq _ ⟨hV, Or.inr (Or.inr rfl)⟩).symm)
    · intro hV
      rcases (hT_blk (hCS _ htC) htIn).2.2.2.1 hb'.2.2.2.2.2.1 hb'.2.2.2.2.2.2 with
        ⟨w', _, r', hr', c', hc', rfl, heq⟩ | ⟨w', _, c', hc', rfl, heq⟩ |
        ⟨eIdx, hi, w', _, c', hc', heq⟩
      · simp only [idxD] at heq
        obtain ⟨rfl, rfl, rfl⟩ := idx_inj (w₁ := w) (w₂ := w') hR0 hc hr' hc' (by omega)
        exact absurd htC hV
      · simp only [idxD] at heq
        obtain ⟨rfl, _, rfl⟩ := idx_inj (w₁ := w) (w₂ := w') hR0 hc hR0 hc' (by omega)
        exact htC
      · simp only [idxD] at heq
        have hre : eIdx + 1 < colR es := by simp [colR]; omega
        have := (idx_inj (w₁ := w) (w₂ := w') hR0 hc hre hc' (by omega)).2.1; omega
  have huniq_col : ∀ w < n, ∃ c : Fin 3, ∀ c' < 3, tripleU n (colR es) w 0 c' ∈ C ↔ c' = c.val := by
    intro w hw
    have hex : ∃ c < 3, tripleU n (colR es) w 0 c ∈ C := by
      have hb0 := idx_bounds hw hR0 (by omega : 0 < 3)
      obtain ⟨t, ⟨htC, htIn⟩, _⟩ := hcov _ (by omega : idxP n (colR es) w 0 0 < 3 * colQ n es)
      rcases (hT_blk (hCS _ htC) htIn).2.2.1 hb0.2.2.2.1 hb0.2.2.2.2.1 with
        ⟨w', _, r', hr', c', hc', rfl, heq⟩ | ⟨w', _, c', hc', rfl, heq | heq⟩ |
        ⟨eIdx, hi, w', _, c', hc', heq | heq⟩
      · simp only [idxP] at heq
        obtain ⟨rfl, hr0, hc0⟩ :=
          idx_inj (w₁ := w) (w₂ := w') (r₁ := 0) (r₂ := r') (c₁ := 0) (c₂ := c')
            hR0 (by omega) hr' hc' (by omega)
        rw [← hr0, ← hc0] at htC
        exact ⟨0, by omega, htC⟩
      · have ho := other_lt hc'; simp only [idxP] at heq
        obtain ⟨rfl, _, _⟩ := idx_inj (w₁ := w) (w₂ := w') hR0 (by omega) hR0 (by omega) (by omega)
        exact ⟨c', hc', (hW0_iff hw hc').1 htC⟩
      · have ho := other_lt hc'; simp only [idxP] at heq
        obtain ⟨rfl, _, _⟩ := idx_inj (w₁ := w) (w₂ := w') hR0 (by omega) hR0 (by omega) (by omega)
        exact ⟨c', hc', (hW0_iff hw hc').1 htC⟩
      · have ho := other_lt hc'; simp only [idxP] at heq
        have hre : eIdx + 1 < colR es := by simp [colR]; omega
        have := (idx_inj (w₁ := w) (w₂ := w') hR0 (by omega) hre (by omega) (by omega)).2.1; omega
      · have ho := other_lt hc'; simp only [idxP] at heq
        have hre : eIdx + 1 < colR es := by simp [colR]; omega
        have := (idx_inj (w₁ := w) (w₂ := w') hR0 (by omega) hre (by omega) (by omega)).2.1; omega
    obtain ⟨c₀, hc₀, hUc₀⟩ := hex
    refine ⟨⟨c₀, hc₀⟩, fun c' hc' => ⟨fun hUc' => ?_, fun h => by subst h; exact hUc₀⟩⟩
    by_contra hne
    have hne' : c' ≠ c₀ := hne
    let c₃ := 3 - c₀ - c'
    have hc₃ : c₃ < 3 ∧ c₃ ≠ c₀ ∧ c₃ ≠ c' := by dsimp only [c₃]; omega
    have hW1 := (hW0_iff hw hc₀).2 hUc₀
    have hW2 := (hW0_iff hw hc').2 hUc'
    have h1in : inT (idxP n (colR es) w 0 c₃) (tripleW n (colR es) w 0 c₀) := by
      rcases (other_mem hc₀ hc₃.1).2 hc₃.2.1 with h | h
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (by rw [h]; rfl))
    have h2in : inT (idxP n (colR es) w 0 c₃) (tripleW n (colR es) w 0 c') := by
      rcases (other_mem hc' hc₃.1).2 hc₃.2.2 with h | h
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (by rw [h]; rfl))
    have hb3 := idx_bounds hw hR0 hc₃.1
    obtain ⟨_, _, huniq⟩ := hcov _ (by omega : idxP n (colR es) w 0 c₃ < 3 * colQ n es)
    have heq : tripleW n (colR es) w 0 c₀ = tripleW n (colR es) w 0 c' :=
      (huniq _ ⟨hW1, h1in⟩).trans (huniq _ ⟨hW2, h2in⟩).symm
    have hd : idxD n (colR es) w 0 c₀ = idxD n (colR es) w 0 c' := congrArg (fun p => p.2.2) heq
    simp only [idxD] at hd
    exact hne' (by omega)
  let col : ℕ → Fin 3 := fun w => if hw : w < n then (huniq_col w hw).choose else 0
  have hcol_iff : ∀ {w r c : ℕ}, w < n → r < colR es → c < 3 →
      (tripleU n (colR es) w r c ∈ C ↔ c = (col w).val) := by
    intro w r c hw hr hc
    rw [hU_const hw hr hc]
    simp only [col, dite_eq_left hw]
    exact (huniq_col w hw).choose_spec c hc
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨eIdx, heIdx, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨hu, hv, _⟩ := hb es[eIdx] he
  have hre : eIdx + 1 < colR es := by simp [colR]; omega
  obtain ⟨t, ⟨htC, htIn⟩, _⟩ :=
    hcov _ (by simp [idxT0, hq]; omega : idxT0 n (colR es) eIdx < 3 * colQ n es)
  have hT0 : ∃ cu < 3, ∃ cv < 3, cu ≠ cv ∧
      t = tripleE0 n (colR es) eIdx es[eIdx].1 es[eIdx].2 cu cv := by
    rcases (hT_blk (hCS _ htC) htIn).2.2.2.2 (by simp [idxT0]) with
      ⟨eIdx', _, h1 | h2⟩ | ⟨eIdx', hi', cu, hcu, cv, hcv, hne, rfl, h0⟩
    · simp only [idxT0, idxT1] at h1; omega
    · simp only [idxT0, idxT2] at h2; omega
    · simp only [idxT0] at h0
      have : eIdx' = eIdx := by omega
      subst this; exact ⟨cu, hcu, cv, hcv, hne, rfl⟩
  obtain ⟨cu, hcu, cv, hcv, hne, rfl⟩ := hT0
  have hV_not : ∀ {w cw : ℕ}, w < n → cw < 3 →
      inT (idxD n (colR es) w (eIdx + 1) cw)
        (tripleE0 n (colR es) eIdx es[eIdx].1 es[eIdx].2 cu cv) →
      tripleV n (colR es) w (eIdx + 1) cw ∉ C := by
    intro w cw hw hcw hin hV
    have hbd := idx_bounds hw hre hcw
    obtain ⟨_, _, huniq⟩ := hcov _ (by omega : idxD n (colR es) w (eIdx + 1) cw < 3 * colQ n es)
    have heq := (huniq _ ⟨htC, hin⟩).trans (huniq _ ⟨hV, Or.inr (Or.inr rfl)⟩).symm
    have h3 : idxT0 n (colR es) eIdx = idxD n (colR es) w (eIdx + 1) cw :=
      congrArg (fun p => p.2.2) heq
    simp only [idxT0] at h3; omega
  have hVu_not : tripleV n (colR es) es[eIdx].1 (eIdx + 1) cu ∉ C :=
    hV_not hu hcu (by
      simp only [inT, tripleE0]
      rcases le_total (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
        (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) with h | h
      · exact Or.inl (min_eq_left h).symm
      · exact Or.inr (Or.inl (max_eq_left h).symm))
  have hVv_not : tripleV n (colR es) es[eIdx].2 (eIdx + 1) cv ∉ C :=
    hV_not hv hcv (by
      simp only [inT, tripleE0]
      rcases le_total (idxD n (colR es) es[eIdx].1 (eIdx + 1) cu)
        (idxD n (colR es) es[eIdx].2 (eIdx + 1) cv) with h | h
      · exact Or.inr (Or.inl (max_eq_right h).symm)
      · exact Or.inl (min_eq_right h).symm)
  have hcu_eq := (hcol_iff hu hre hcu).1 ((hUV_iff hu hre hcu).2 hVu_not)
  have hcv_eq := (hcol_iff hv hre hcv).1 ((hUV_iff hv hre hcv).2 hVv_not)
  intro heq
  exact hne (by rw [hcu_eq, hcv_eq, heq])

-- Completeness of `colTriples`: a proper 3-coloring yields an exact cover via an owner map.
private theorem exactCover_of_colProper {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hcol : ∃ c : ℕ → Fin 3, ColProper c es) :
    ExactCover (colQ n es) (colTriples n es) := by
  classical
  obtain ⟨c, hc⟩ := hcol
  have hR0 : 0 < colR es := Nat.succ_pos _
  have hR2 : 2 ≤ colR es := by simp [colR]; omega
  let R := colR es
  let cU := (List.range n).flatMap fun w => (List.range R).map fun r => tripleU n R w r (c w).val
  let cV := (List.range n).flatMap fun w => (List.range R).flatMap fun r =>
    ((List.range 3).filter (· ≠ (c w).val)).map fun k => tripleV n R w r k
  let cW0 := (List.range n).map fun w => tripleW n R w 0 (c w).val
  let cE := es.zipIdx.flatMap fun p =>
    ((List.range n).map fun w =>
      if w = p.1.1 then tripleEu n R p.2 p.1.1 (c p.1.1).val
      else if w = p.1.2 then tripleEv n R p.2 p.1.2 (c p.1.2).val
      else tripleW n R w (p.2 + 1) (c w).val) ++
    [tripleE0 n R p.2 p.1.1 p.1.2 (c p.1.1).val (c p.1.2).val]
  let C : Finset (ℕ × ℕ × ℕ) := (cU ++ cV ++ cW0 ++ cE).toFinset
  have hCS : ∀ t ∈ C, t ∈ colTriples n es := by
    intro t ht
    simp only [C, List.mem_toFinset, List.mem_append, cU, cV, cW0, cE, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton] at ht
    simp only [colTriples, colTriplesAux, triplesU, triplesV, triplesW0, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_range]
    rcases ht with ((⟨w, hw, r, hr, rfl⟩ | ⟨w, hw, r, hr, k, ⟨hk, _⟩, rfl⟩) | ⟨w, hw, rfl⟩) |
      ⟨⟨e, eIdx⟩, hez, hte⟩
    · exact Or.inl (Or.inl (Or.inl ⟨w, hw, r, hr, (c w).val, (c w).isLt, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨w, hw, r, hr, k, hk, rfl⟩))
    · exact Or.inl (Or.inr ⟨w, hw, (c w).val, (c w).isLt, rfl⟩)
    · right
      refine ⟨(e, eIdx), hez, ?_⟩
      simp only [triplesForEdge, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      rcases hte with ⟨w, hw, rfl⟩ | rfl
      · left; refine ⟨w, hw, (c w).val, (c w).isLt, ?_⟩
        split_ifs <;> subst_vars <;> rfl
      · right
        have hne : (c e.1).val ≠ (c e.2).val :=
          fun he => hc e (mem_zipIdx_spec hez).2.2 (Fin.ext he)
        refine ⟨((c e.1).val, (c e.2).val), ?_, rfl⟩
        have h1 := (c e.1).isLt; have h2 := (c e.2).isLt
        simp only [distinctColorPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega
  -- Direct owner function assigning each x < 3 * q its unique triple in C
  let owner (x : ℕ) : ℕ × ℕ × ℕ :=
    if x < 3 * n * R then
      if x % 3 = (c ((x / 3) / R)).val then tripleU n R ((x / 3) / R) ((x / 3) % R) (x % 3)
      else tripleV n R ((x / 3) / R) (if (x / 3) % R = 0 then R - 1 else (x / 3) % R - 1) (x % 3)
    else if x < 6 * n * R then
      if (x - 3 * n * R) % 3 = (c (((x - 3 * n * R) / 3) / R)).val then
        tripleU n R (((x - 3 * n * R) / 3) / R) (((x - 3 * n * R) / 3) % R) ((x - 3 * n * R) % 3)
      else
        tripleV n R (((x - 3 * n * R) / 3) / R) (((x - 3 * n * R) / 3) % R) ((x - 3 * n * R) % 3)
    else if x < 9 * n * R then
      if (x - 6 * n * R) % 3 = (c (((x - 6 * n * R) / 3) / R)).val then
        tripleU n R (((x - 6 * n * R) / 3) / R) (((x - 6 * n * R) / 3) % R) ((x - 6 * n * R) % 3)
      else if ((x - 6 * n * R) / 3) % R = 0 then
        tripleW n R (((x - 6 * n * R) / 3) / R) 0 (c (((x - 6 * n * R) / 3) / R)).val
      else if (((x - 6 * n * R) / 3) / R) =
          (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).1 then
        tripleEu n R ((((x - 6 * n * R) / 3) % R) - 1)
          (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).1
          (c (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).1).val
      else if (((x - 6 * n * R) / 3) / R) =
          (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).2 then
        tripleEv n R ((((x - 6 * n * R) / 3) % R) - 1)
          (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).2
          (c (es.getD ((((x - 6 * n * R) / 3) % R) - 1) (0, 0)).2).val
      else
        tripleW n R (((x - 6 * n * R) / 3) / R) (((x - 6 * n * R) / 3) % R)
          (c (((x - 6 * n * R) / 3) / R)).val
    else if x < 12 * n * R then
      if (x - 9 * n * R) % 3 ≠ (c (((x - 9 * n * R) / 3) / R)).val then
        tripleV n R (((x - 9 * n * R) / 3) / R) (((x - 9 * n * R) / 3) % R) ((x - 9 * n * R) % 3)
      else if ((x - 9 * n * R) / 3) % R = 0 then
        tripleW n R (((x - 9 * n * R) / 3) / R) 0 (c (((x - 9 * n * R) / 3) / R)).val
      else if (((x - 9 * n * R) / 3) / R) = (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).1 ∨
          (((x - 9 * n * R) / 3) / R) = (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).2 then
        tripleE0 n R ((((x - 9 * n * R) / 3) % R) - 1)
          (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).1
          (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).2
          (c (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).1).val
          (c (es.getD ((((x - 9 * n * R) / 3) % R) - 1) (0, 0)).2).val
      else
        tripleW n R (((x - 9 * n * R) / 3) / R) (((x - 9 * n * R) / 3) % R)
          (c (((x - 9 * n * R) / 3) / R)).val
    else
      if (x - 12 * n * R) % 3 = 0 then
        tripleE0 n R ((x - 12 * n * R) / 3)
          (es.getD ((x - 12 * n * R) / 3) (0, 0)).1 (es.getD ((x - 12 * n * R) / 3) (0, 0)).2
          (c (es.getD ((x - 12 * n * R) / 3) (0, 0)).1).val
          (c (es.getD ((x - 12 * n * R) / 3) (0, 0)).2).val
      else if (x - 12 * n * R) % 3 = 1 then
        tripleEu n R ((x - 12 * n * R) / 3) (es.getD ((x - 12 * n * R) / 3) (0, 0)).1
          (c (es.getD ((x - 12 * n * R) / 3) (0, 0)).1).val
      else
        tripleEv n R ((x - 12 * n * R) / 3) (es.getD ((x - 12 * n * R) / 3) (0, 0)).2
          (c (es.getD ((x - 12 * n * R) / 3) (0, 0)).2).val
  have hdiv : ∀ (w : ℕ) {r k : ℕ}, r < R → k < 3 →
      (3 * (w * R + r) + k) / 3 = w * R + r ∧ (3 * (w * R + r) + k) % 3 = k ∧
      (w * R + r) / R = w ∧ (w * R + r) % R = r := by
    intro w r k hr hk
    refine ⟨?_, ?_, ?_, Nat.mul_add_mod_of_lt hr⟩
    · rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hk, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    · rw [Nat.mul_comm w R, Nat.mul_add_div hR0, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hown_A : ∀ {w r k : ℕ}, w < n → r < R → k < 3 →
      owner (idxA R w r k) =
        if k = (c w).val then tripleU n R w r k
        else tripleV n R w (if r = 0 then R - 1 else r - 1) k := by
    intro w r k hw hr hk
    have hb' := idx_bounds hw hr hk
    obtain ⟨h1, h2, h3, h4⟩ := hdiv w hr hk
    dsimp only [owner]
    simp only [hb'.1, ite_true]
    simp only [idxA, h1, h2, h3, h4]
  have hown_B : ∀ {w r k : ℕ}, w < n → r < R → k < 3 →
      owner (idxB n R w r k) =
        if k = (c w).val then tripleU n R w r k else tripleV n R w r k := by
    intro w r k hw hr hk
    have hb' := idx_bounds hw hr hk
    obtain ⟨h1, h2, h3, h4⟩ := hdiv w hr hk
    have hsub : idxB n R w r k - 3 * n * R = 3 * (w * R + r) + k := by simp [idxB]; omega
    dsimp only [owner]
    simp only [not_lt.2 hb'.2.1, hb'.2.2.1, ite_false, ite_true]
    simp only [hsub, h1, h2, h3, h4]
  have hown_P : ∀ {w r k : ℕ}, w < n → r < R → k < 3 →
      owner (idxP n R w r k) =
        if k = (c w).val then tripleU n R w r k
        else if r = 0 then tripleW n R w 0 (c w).val
        else if w = (es.getD (r - 1) (0, 0)).1 then
          tripleEu n R (r - 1) (es.getD (r - 1) (0, 0)).1 (c (es.getD (r - 1) (0, 0)).1).val
        else if w = (es.getD (r - 1) (0, 0)).2 then
          tripleEv n R (r - 1) (es.getD (r - 1) (0, 0)).2 (c (es.getD (r - 1) (0, 0)).2).val
        else tripleW n R w r (c w).val := by
    intro w r k hw hr hk
    have hb' := idx_bounds hw hr hk
    obtain ⟨h1, h2, h3, h4⟩ := hdiv w hr hk
    have h36 : 3 * n * R ≤ 6 * n * R := by nlinarith
    have hsub : idxP n R w r k - 6 * n * R = 3 * (w * R + r) + k := by simp [idxP]; omega
    dsimp only [owner]
    simp only [show ¬ idxP n R w r k < 3 * n * R by omega,
      show ¬ idxP n R w r k < 6 * n * R by omega, hb'.2.2.2.2.1, ite_false, ite_true]
    simp only [hsub, h1, h2, h3, h4]
  have hown_D : ∀ {w r k : ℕ}, w < n → r < R → k < 3 →
      owner (idxD n R w r k) =
        if k ≠ (c w).val then tripleV n R w r k
        else if r = 0 then tripleW n R w 0 (c w).val
        else if w = (es.getD (r - 1) (0, 0)).1 ∨ w = (es.getD (r - 1) (0, 0)).2 then
          tripleE0 n R (r - 1) (es.getD (r - 1) (0, 0)).1 (es.getD (r - 1) (0, 0)).2
            (c (es.getD (r - 1) (0, 0)).1).val (c (es.getD (r - 1) (0, 0)).2).val
        else tripleW n R w r (c w).val := by
    intro w r k hw hr hk
    have hb' := idx_bounds hw hr hk
    obtain ⟨h1, h2, h3, h4⟩ := hdiv w hr hk
    have h39 : 3 * n * R ≤ 9 * n * R := by nlinarith
    have h69 : 6 * n * R ≤ 9 * n * R := by nlinarith
    have hsub : idxD n R w r k - 9 * n * R = 3 * (w * R + r) + k := by simp [idxD]; omega
    dsimp only [owner]
    simp only [show ¬ idxD n R w r k < 3 * n * R by omega,
      show ¬ idxD n R w r k < 6 * n * R by omega, show ¬ idxD n R w r k < 9 * n * R by omega,
      hb'.2.2.2.2.2.2, ite_false, ite_true]
    simp only [hsub, h1, h2, h3, h4]
  have hown_T : ∀ {eIdx rem : ℕ}, eIdx < es.length → rem < 3 →
      owner (12 * n * R + 3 * eIdx + rem) =
        if rem = 0 then
          tripleE0 n R eIdx (es.getD eIdx (0, 0)).1 (es.getD eIdx (0, 0)).2
            (c (es.getD eIdx (0, 0)).1).val (c (es.getD eIdx (0, 0)).2).val
        else if rem = 1 then
          tripleEu n R eIdx (es.getD eIdx (0, 0)).1 (c (es.getD eIdx (0, 0)).1).val
        else
          tripleEv n R eIdx (es.getD eIdx (0, 0)).2 (c (es.getD eIdx (0, 0)).2).val := by
    intro eIdx rem hi hrem
    have h312 : 3 * n * R ≤ 12 * n * R := by nlinarith
    have h612 : 6 * n * R ≤ 12 * n * R := by nlinarith
    have h912 : 9 * n * R ≤ 12 * n * R := by nlinarith
    have hsub : 12 * n * R + 3 * eIdx + rem - 12 * n * R = 3 * eIdx + rem := by omega
    have hq1 : (3 * eIdx + rem) / 3 = eIdx := by
      rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hq2 : (3 * eIdx + rem) % 3 = rem := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    dsimp only [owner]
    simp only [show ¬ 12 * n * R + 3 * eIdx + rem < 3 * n * R by omega,
      show ¬ 12 * n * R + 3 * eIdx + rem < 6 * n * R by omega,
      show ¬ 12 * n * R + 3 * eIdx + rem < 9 * n * R by omega,
      show ¬ 12 * n * R + 3 * eIdx + rem < 12 * n * R by omega,
      ite_false, hsub, hq1, hq2]
  -- 1. Every t ∈ C owns all three of its elements!
  have hown_eq : ∀ t ∈ C, ∀ x, inT x t → owner x = t := by
    intro t ht x hin
    simp only [C, List.mem_toFinset, List.mem_append, cU, cV, cW0, cE, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton, decide_eq_true_eq] at ht
    rcases ht with ((⟨w, hw, r, hr, rfl⟩ | ⟨w, hw, r, hr, k, ⟨hk, hne⟩, rfl⟩) | ⟨w, hw, rfl⟩) |
      ⟨⟨e, eIdx⟩, hez, hte⟩
    · simp only [inT, tripleU] at hin
      rcases hin with rfl | rfl | rfl
      · rw [hown_A hw hr (c w).isLt]; simp
      · rw [hown_B hw hr (c w).isLt]; simp
      · rw [hown_P hw hr (c w).isLt]; simp
    · simp only [inT, tripleV] at hin
      rcases hin with rfl | rfl | rfl
      · rw [hown_A hw (Nat.mod_lt (r + 1) hR0) hk]
        have hprev : (if (r + 1) % R = 0 then R - 1 else (r + 1) % R - 1) = r := by
          by_cases hlt : r + 1 < R
          · rw [Nat.mod_eq_of_lt hlt]; simp
          · have : r + 1 = R := by omega
            rw [this, Nat.mod_self]; simp [show R - 1 = r by omega]
        simp [hne, hprev]
      · rw [hown_B hw hr hk]; simp [hne]
      · rw [hown_D hw hr hk]; simp [hne]
    · have ho := other_lt (c w).isLt
      simp only [inT, tripleW] at hin
      rcases hin with rfl | rfl | rfl
      · rw [hown_P hw hR0 (by omega : other1 (c w).val < 3)]; simp [ho.2.2.1.symm]
      · rw [hown_P hw hR0 (by omega : other2 (c w).val < 3)]; simp [ho.2.2.2.symm]
      · rw [hown_D hw hR0 (c w).isLt]; simp
    · obtain ⟨hi, hget, heMem⟩ := mem_zipIdx_spec hez
      obtain ⟨hu, hv, huv⟩ := hb e heMem
      have hre : eIdx + 1 < R := by simp [R, colR]; omega
      have hgd : es.getD eIdx (0, 0) = e := by simp [List.getD_eq_getElem?_getD, hi, hget]
      rcases hte with ⟨w, hw, rfl⟩ | rfl
      · dsimp only at hin ⊢
        split_ifs at hin ⊢ with hwu hwv
        · subst hwu; have ho := other_lt (c e.1).isLt
          simp only [inT, tripleEu] at hin
          rcases hin with rfl | rfl | rfl
          · rw [hown_P hu hre (by omega : other1 (c e.1).val < 3)]
            simp only [ho.2.2.1.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, ite_false, ite_true]
          · rw [hown_P hu hre (by omega : other2 (c e.1).val < 3)]
            simp only [ho.2.2.2.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, ite_false, ite_true]
          · have := hown_T hi (by omega : 1 < 3)
            simpa only [idxT1, hgd, Nat.one_ne_zero, ite_false, ite_true] using this
        · subst hwv; have ho := other_lt (c e.2).isLt
          simp only [inT, tripleEv] at hin
          rcases hin with rfl | rfl | rfl
          · rw [hown_P hv hre (by omega : other1 (c e.2).val < 3)]
            simp only [ho.2.2.1.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, hwu, ite_false, ite_true]
          · rw [hown_P hv hre (by omega : other2 (c e.2).val < 3)]
            simp only [ho.2.2.2.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, hwu, ite_false, ite_true]
          · have := hown_T hi (by omega : 2 < 3)
            simpa only [idxT2, hgd, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              ite_false] using this
        · have ho := other_lt (c w).isLt
          simp only [inT, tripleW] at hin
          rcases hin with rfl | rfl | rfl
          · rw [hown_P hw hre (by omega : other1 (c w).val < 3)]
            simp only [ho.2.2.1.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, hwu, hwv, ite_false]
          · rw [hown_P hw hre (by omega : other2 (c w).val < 3)]
            simp only [ho.2.2.2.symm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, hwu, hwv, ite_false]
          · rw [hown_D hw hre (c w).isLt]
            simp only [ne_eq, not_true_eq_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, hwu, hwv, or_self, ite_false]
      · dsimp only at hin ⊢
        simp only [inT, tripleE0] at hin
        rcases hin with rfl | rfl | rfl
        · rcases min_choice (idxD n R e.1 (eIdx + 1) (c e.1).val)
            (idxD n R e.2 (eIdx + 1) (c e.2).val) with hm' | hm'
          · rw [hm', hown_D hu hre (c e.1).isLt]
            simp only [ne_eq, not_true_eq_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, true_or, ite_false, ite_true]
          · rw [hm', hown_D hv hre (c e.2).isLt]
            simp only [ne_eq, not_true_eq_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, or_true, ite_false, ite_true]
        · rcases max_choice (idxD n R e.1 (eIdx + 1) (c e.1).val)
            (idxD n R e.2 (eIdx + 1) (c e.2).val) with hm' | hm'
          · rw [hm', hown_D hu hre (c e.1).isLt]
            simp only [ne_eq, not_true_eq_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, true_or, ite_false, ite_true]
          · rw [hm', hown_D hv hre (c e.2).isLt]
            simp only [ne_eq, not_true_eq_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hgd, or_true, ite_false, ite_true]
        · have := hown_T hi (by omega : 0 < 3)
          simpa only [idxT0, hgd, Nat.add_zero, ite_true] using this
  -- 2. For every x < 3 * q, owner x ∈ C and inT x (owner x)!
  have decomp : ∀ y < 3 * n * R, ∃ w < n, ∃ r < R, ∃ k < 3, y = 3 * (w * R + r) + k := by
    intro y hy
    let q1 := y / 3; let k := y % 3; let w := q1 / R; let r := q1 % R
    have hk : k < 3 := Nat.mod_lt _ (by omega)
    have hr : r < R := Nat.mod_lt _ hR0
    have hq1 : q1 < n * R := by
      have : 3 * n * R = 3 * (n * R) := by ring
      dsimp only [q1]; omega
    have hw : w < n := (Nat.div_lt_iff_lt_mul hR0).2 hq1
    have h1 : w * R + r = q1 := by
      have := Nat.div_add_mod q1 R; rw [Nat.mul_comm] at this; exact this
    exact ⟨w, hw, r, hr, k, hk, by rw [h1]; exact (Nat.div_add_mod y 3).symm⟩
  have hmemU : ∀ {w r : ℕ}, w < n → r < R → tripleU n R w r (c w).val ∈ C := by
    intro w r hw hr
    simp only [C, List.mem_toFinset, List.mem_append, cU, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨w, hw, r, hr, rfl⟩))
  have hmemV : ∀ {w r k : ℕ}, w < n → r < R → k < 3 → k ≠ (c w).val → tripleV n R w r k ∈ C := by
    intro w r k hw hr hk hne
    simp only [C, List.mem_toFinset, List.mem_append, cV, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inr ⟨w, hw, r, hr, k, ⟨hk, hne⟩, rfl⟩))
  have hmemW0 : ∀ {w : ℕ}, w < n → tripleW n R w 0 (c w).val ∈ C := by
    intro w hw
    simp only [C, List.mem_toFinset, List.mem_append, cW0, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
  have hmemEw : ∀ {eIdx : ℕ} (hi : eIdx < es.length) {w : ℕ}, w < n →
      (if w = es[eIdx].1 then tripleEu n R eIdx es[eIdx].1 (c es[eIdx].1).val
       else if w = es[eIdx].2 then tripleEv n R eIdx es[eIdx].2 (c es[eIdx].2).val
       else tripleW n R w (eIdx + 1) (c w).val) ∈ C := by
    intro eIdx hi w hw
    simp only [C, List.mem_toFinset, List.mem_append, cE, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_singleton]
    exact Or.inr ⟨(es[eIdx], eIdx), getElem_mem_zipIdx es eIdx hi, Or.inl ⟨w, hw, rfl⟩⟩
  have hmemE0 : ∀ {eIdx : ℕ} (hi : eIdx < es.length),
      tripleE0 n R eIdx es[eIdx].1 es[eIdx].2 (c es[eIdx].1).val (c es[eIdx].2).val ∈ C := by
    intro eIdx hi
    simp only [C, List.mem_toFinset, List.mem_append, cE, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_singleton]
    exact Or.inr ⟨(es[eIdx], eIdx), getElem_mem_zipIdx es eIdx hi, Or.inr rfl⟩
  have hown_in : ∀ x < 3 * colQ n es, owner x ∈ C ∧ inT x (owner x) := by
    intro x hx
    have hq : 3 * colQ n es = 12 * n * R + 3 * es.length := by simp [colQ, R]; ring
    by_cases h1 : x < 3 * n * R
    · obtain ⟨w, hw, r, hr, k, hk, rfl⟩ := decomp x h1
      change owner (idxA R w r k) ∈ C ∧ inT (idxA R w r k) (owner (idxA R w r k))
      rw [hown_A hw hr hk]
      by_cases hkc : k = (c w).val
      · subst hkc; simp only [ite_true]; exact ⟨hmemU hw hr, Or.inl rfl⟩
      · simp only [hkc, ite_false]
        let rp := if r = 0 then R - 1 else r - 1
        have hrp : rp < R := by dsimp only [rp]; split_ifs <;> omega
        have hrm : (rp + 1) % R = r := by
          dsimp only [rp]; split_ifs with h0
          · subst h0; rw [show R - 1 + 1 = R by omega, Nat.mod_self]
          · rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
        exact ⟨hmemV hw hrp hk hkc, Or.inl (by simp only [tripleV, rp, hrm])⟩
    by_cases h2 : x < 6 * n * R
    · have h6 : 6 * n * R = 3 * n * R + 3 * n * R := by ring
      obtain ⟨w, hw, r, hr, k, hk, hxy⟩ := decomp (x - 3 * n * R) (by omega)
      have hxe : x = idxB n R w r k := by simp [idxB]; omega
      rw [hxe, hown_B hw hr hk]
      by_cases hkc : k = (c w).val
      · subst hkc; simp only [ite_true]; exact ⟨hmemU hw hr, Or.inr (Or.inl rfl)⟩
      · simp only [hkc, ite_false]; exact ⟨hmemV hw hr hk hkc, Or.inr (Or.inl rfl)⟩
    by_cases h3 : x < 9 * n * R
    · have h9 : 9 * n * R = 6 * n * R + 3 * n * R := by ring
      obtain ⟨w, hw, r, hr, k, hk, hxy⟩ := decomp (x - 6 * n * R) (by omega)
      have hxe : x = idxP n R w r k := by simp [idxP]; omega
      rw [hxe, hown_P hw hr hk]
      by_cases hkc : k = (c w).val
      · subst hkc; simp only [ite_true]; exact ⟨hmemU hw hr, Or.inr (Or.inr rfl)⟩
      · simp only [hkc, ite_false]
        by_cases hr0 : r = 0
        · subst hr0; simp only [ite_true]
          refine ⟨hmemW0 hw, ?_⟩
          rcases (other_mem (c w).isLt hk).2 hkc with h | h
          · exact Or.inl (by rw [h]; rfl)
          · exact Or.inr (Or.inl (by rw [h]; rfl))
        · simp only [hr0, ite_false]
          have hi : r - 1 < es.length := by simp [R, colR] at hr; omega
          have hgd : es.getD (r - 1) (0, 0) = es[r - 1] := by simp [List.getD_eq_getElem?_getD, hi]
          have hr1 : r - 1 + 1 = r := by omega
          rw [hgd]
          refine ⟨by simpa only [hr1] using hmemEw hi hw, ?_⟩
          split_ifs with hwu hwv
          · subst hwu
            rcases (other_mem (c es[r - 1].1).isLt hk).2 hkc with h | h
            · exact Or.inl (by simp [tripleEu, hr1, h])
            · exact Or.inr (Or.inl (by simp [tripleEu, hr1, h]))
          · subst hwv
            rcases (other_mem (c es[r - 1].2).isLt hk).2 hkc with h | h
            · exact Or.inl (by simp [tripleEv, hr1, h])
            · exact Or.inr (Or.inl (by simp [tripleEv, hr1, h]))
          · rcases (other_mem (c w).isLt hk).2 hkc with h | h
            · exact Or.inl (by rw [h]; rfl)
            · exact Or.inr (Or.inl (by rw [h]; rfl))
    by_cases h4 : x < 12 * n * R
    · have h12 : 12 * n * R = 9 * n * R + 3 * n * R := by ring
      obtain ⟨w, hw, r, hr, k, hk, hxy⟩ := decomp (x - 9 * n * R) (by omega)
      have hxe : x = idxD n R w r k := by simp [idxD]; omega
      rw [hxe, hown_D hw hr hk]
      by_cases hkc : k = (c w).val
      · subst hkc; simp only [ne_eq, not_true_eq_false, ite_false]
        by_cases hr0 : r = 0
        · subst hr0; simp only [ite_true]; exact ⟨hmemW0 hw, Or.inr (Or.inr rfl)⟩
        · simp only [hr0, ite_false]
          have hi : r - 1 < es.length := by simp [R, colR] at hr; omega
          have hgd : es.getD (r - 1) (0, 0) = es[r - 1] := by simp [List.getD_eq_getElem?_getD, hi]
          have hr1 : r - 1 + 1 = r := by omega
          rw [hgd]
          by_cases hwe : w = es[r - 1].1 ∨ w = es[r - 1].2
          · simp only [hwe, ite_true]
            refine ⟨hmemE0 hi, ?_⟩
            simp only [inT, tripleE0, hr1]
            rcases hwe with rfl | rfl
            · rcases le_total (idxD n R es[r - 1].1 r (c es[r - 1].1).val)
                (idxD n R es[r - 1].2 r (c es[r - 1].2).val) with h | h
              · exact Or.inl (min_eq_left h).symm
              · exact Or.inr (Or.inl (max_eq_left h).symm)
            · rcases le_total (idxD n R es[r - 1].1 r (c es[r - 1].1).val)
                (idxD n R es[r - 1].2 r (c es[r - 1].2).val) with h | h
              · exact Or.inr (Or.inl (max_eq_right h).symm)
              · exact Or.inl (min_eq_right h).symm
          · simp only [hwe, ite_false]
            push Not at hwe
            refine ⟨by simpa only [hwe.1, hwe.2, ite_false, hr1] using hmemEw hi hw,
              Or.inr (Or.inr rfl)⟩
      · simp only [hkc, ne_eq, not_false_eq_true, ite_true]
        exact ⟨hmemV hw hr hk hkc, Or.inr (Or.inr rfl)⟩
    · let off := x - 12 * n * R; let eIdx := off / 3; let rem := off % 3
      have hi : eIdx < es.length := by omega
      have hrem : rem < 3 := Nat.mod_lt _ (by omega)
      have hxe : x = 12 * n * R + 3 * eIdx + rem := by
        have := Nat.div_add_mod off 3; omega
      have hgd : es.getD eIdx (0, 0) = es[eIdx] := by simp [List.getD_eq_getElem?_getD, hi]
      obtain ⟨hu, hv, huv⟩ := hb es[eIdx] (List.getElem_mem hi)
      rw [hxe, hown_T hi hrem, hgd]
      match rem, hrem with
      | 0, _ =>
        simp only [ite_true]
        exact ⟨hmemE0 hi, Or.inr (Or.inr (by simp [tripleE0, idxT0]))⟩
      | 1, _ =>
        simp only [Nat.one_ne_zero, ite_false, ite_true]
        exact ⟨by simpa only [ite_true] using hmemEw hi hu,
          Or.inr (Or.inr (by simp [tripleEu, idxT1]))⟩
      | 2, _ =>
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
        exact ⟨by simpa only [huv.symm, ite_false, ite_true] using hmemEw hi hv,
          Or.inr (Or.inr (by simp [tripleEv, idxT2]))⟩
  exact ⟨C, hCS, fun x hx =>
    ⟨owner x, hown_in x hx, fun t ⟨htC, htIn⟩ => (hown_eq t htC x htIn).symm⟩⟩

theorem colProper_iff_exactCover {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ c : ℕ → Fin 3, ColProper c es) ↔ ExactCover (colQ n es) (colTriples n es) :=
  ⟨exactCover_of_colProper hm hb, colProper_of_exactCover hm hb⟩

/-! ### Part 2: Exact Cover by 3-Sets (X3C) to ADDITION CHAIN FOR A SEQUENCE -/

def x3cD (q : ℕ) : ℕ := q + 2
def x3cStride (q : ℕ) : ℕ := 2 * x3cD q
def x3cP0 (q : ℕ) : ℕ := x3cStride q * (3 * q - 1)

def x3cPowList (q : ℕ) : List ℕ :=
  (List.range (x3cP0 q + 1)).map (2 ^ ·)

def x3cRList (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : List ℕ :=
  S.map fun t => 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1)

def x3cSList (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : List ℕ :=
  S.map fun t =>
    2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2)

def x3cOnes (q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (3 * q), 2 ^ (x3cStride q * i)

def x3cSeq (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : List ℕ :=
  x3cPowList q ++ x3cRList q S ++ x3cSList q S ++ [x3cOnes q]

def x3cBound (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : ℕ :=
  x3cP0 q + 2 * S.length + (q - 1)

def x3cToACS (q : ℕ) (S : List (ℕ × ℕ × ℕ)) : AdditionChainSequenceInstance :=
  (x3cSeq q S, x3cBound q S)

private theorem finset_sum_two_pow_inj {A B : Finset ℕ}
    (h : (∑ i ∈ A, 2 ^ i) = (∑ i ∈ B, 2 ^ i)) : A = B :=
  Finset.geomSum_injective le_rfl h

private theorem two_pow_pair_inj {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (heq : 2 ^ a₁ + 2 ^ b₁ = 2 ^ a₂ + 2 ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hfs : ({a₁, b₁} : Finset ℕ) = {a₂, b₂} := finset_sum_two_pow_inj (by
    rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)]; exact heq)
  have m1 : a₁ ∈ ({a₂, b₂} : Finset ℕ) := hfs ▸ Finset.mem_insert_self _ _
  have m2 : b₁ ∈ ({a₂, b₂} : Finset ℕ) :=
    hfs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  omega

private theorem two_pow_triple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1 : a₁ < b₁ ∧ b₁ < c₁) (h2 : a₂ < b₂ ∧ b₂ < c₂)
    (heq : 2 ^ a₁ + 2 ^ b₁ + 2 ^ c₁ = 2 ^ a₂ + 2 ^ b₂ + 2 ^ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfs : ({a₁, b₁, c₁} : Finset ℕ) = {a₂, b₂, c₂} := finset_sum_two_pow_inj (by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega)
  have m1 : a₁ ∈ ({a₂, b₂, c₂} : Finset ℕ) := hfs ▸ Finset.mem_insert_self _ _
  have m2 : b₁ ∈ ({a₂, b₂, c₂} : Finset ℕ) :=
    hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : c₁ ∈ ({a₂, b₂, c₂} : Finset ℕ) :=
    hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
  omega

private theorem two_pow_ne_pair {e a b : ℕ} (hab : a < b) : 2 ^ e ≠ 2 ^ a + 2 ^ b := by
  intro heq
  have hfs : ({e} : Finset ℕ) = {a, b} := finset_sum_two_pow_inj (by
    rw [Finset.sum_singleton, Finset.sum_pair (by omega)]; exact heq)
  have hc := congrArg Finset.card hfs
  rw [Finset.card_singleton, Finset.card_pair (by omega)] at hc; omega

private theorem two_pow_ne_triple {e a b c : ℕ} (h : a < b ∧ b < c) :
    2 ^ e ≠ 2 ^ a + 2 ^ b + 2 ^ c := by
  intro heq
  have hfs : ({e} : Finset ℕ) = {a, b, c} := finset_sum_two_pow_inj (by
    rw [Finset.sum_singleton, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega)
  have hc := congrArg Finset.card hfs
  rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)] at hc; omega

private theorem two_pow_pair_ne_triple {a₁ b₁ a₂ b₂ c₂ : ℕ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂ ∧ b₂ < c₂) :
    2 ^ a₁ + 2 ^ b₁ ≠ 2 ^ a₂ + 2 ^ b₂ + 2 ^ c₂ := by
  intro heq
  have hfs : ({a₁, b₁} : Finset ℕ) = {a₂, b₂, c₂} := finset_sum_two_pow_inj (by
    rw [Finset.sum_pair (by omega), Finset.sum_insert (by simp; omega),
      Finset.sum_pair (by omega)]
    omega)
  have hc := congrArg Finset.card hfs
  rw [Finset.card_pair (by omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)] at hc; omega

theorem x3cToACS_wellFormed {q : ℕ} (hq : 2 ≤ q) (S : List (ℕ × ℕ × ℕ)) :
    WellFormed (x3cToACS q S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [x3cToACS, x3cSeq]
  · intro x hx
    simp only [x3cToACS, x3cSeq, x3cPowList, x3cRList, x3cSList, List.mem_append, List.mem_map,
      List.mem_range, List.mem_singleton] at hx
    rcases hx with ((⟨e, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩) | rfl
    · exact Nat.two_pow_pos e
    · exact Nat.add_pos_left (Nat.two_pow_pos _) _
    · exact Nat.add_pos_left (Nat.add_pos_left (Nat.two_pow_pos _) _) _
    · exact Finset.sum_pos (fun i _ => Nat.two_pow_pos _)
        (Finset.nonempty_range_iff.2 (by omega))
  · simp only [x3cToACS, x3cBound]; omega

-- Any finite set `A ⊆ ℕ` containing `1` in which every `x ∈ A` with `x ≠ 1` is `y + z` for some
-- `y, z ∈ A` with `y < x` and `z < x` yields a strictly increasing addition chain with
-- `A.card` entries.
private theorem isAdditionChain_of_closed_finset {A : Finset ℕ} (h1 : 1 ∈ A)
    (hpos : ∀ x ∈ A, 1 ≤ x)
    (hstep : ∀ x ∈ A, x ≠ 1 → ∃ y ∈ A, ∃ z ∈ A, y < x ∧ z < x ∧ x = y + z) :
    ∃ a : List ℕ, IsAdditionChain a ∧ a.length = A.card ∧ ∀ x, x ∈ a ↔ x ∈ A := by
  let a := A.sort (· ≤ ·)
  have hmem : ∀ x, x ∈ a ↔ x ∈ A := fun x => Finset.mem_sort _
  have hlen : a.length = A.card := Finset.length_sort _
  have hnd : a.Nodup := Finset.sort_nodup _ _
  have hpw_le : a.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hpw : a.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : a[i] ≠ a[j] := fun he => by
      have hinj := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) he
      exact Nat.ne_of_lt hij (congrArg Fin.val hinj)
    omega
  have hne : a ≠ [] := by
    intro he
    have := (hmem 1).2 h1
    rw [he] at this; simp at this
  have hhead : a.head? = some 1 := by
    cases ha : a with
    | nil => exact absurd ha hne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq]
      have hxA : x ∈ A := (hmem x).1 (by rw [ha]; simp)
      have hx1 : 1 ≤ x := hpos x hxA
      have h1mem : 1 ∈ x :: xs := ha ▸ (hmem 1).2 h1
      rcases List.mem_cons.1 h1mem with rfl | h1xs
      · rfl
      · have hlt : x < 1 := (List.pairwise_cons.1 (ha ▸ hpw)).1 1 h1xs
        omega
  refine ⟨a, ⟨hhead, hpw, ?_⟩, hlen, hmem⟩
  intro i hi
  have haiA : a[i.val] ∈ A := (hmem _).1 (List.getElem_mem i.isLt)
  have h0lt : 0 < a.length := Nat.lt_trans hi i.isLt
  have ha0 : a[0]'h0lt = 1 := by
    have hopt : a[0]? = some 1 := by rw [← List.head?_eq_getElem?, hhead]
    rw [List.getElem?_eq_getElem h0lt] at hopt
    exact Option.some.inj hopt
  have hne1 : a[i.val] ≠ 1 := by
    have hlt := (List.pairwise_iff_getElem.1 hpw) 0 i.val h0lt i.isLt hi
    omega
  obtain ⟨y, hyA, z, hzA, hyx, hzx, hsum⟩ := hstep _ haiA hne1
  obtain ⟨jy, hjy, hy_eq⟩ := List.mem_iff_getElem.1 ((hmem y).2 hyA)
  obtain ⟨jz, hjz, hz_eq⟩ := List.mem_iff_getElem.1 ((hmem z).2 hzA)
  have hjy_lt : jy < i.val := by
    by_contra hge
    have hle : i.val ≤ jy := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.1 hpw) i.val jy i.isLt hjy hlt; omega
  have hjz_lt : jz < i.val := by
    by_contra hge
    have hle : i.val ≤ jz := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.1 hpw) i.val jz i.isLt hjz hlt; omega
  exact ⟨⟨jy, hjy⟩, ⟨jz, hjz⟩, hjy_lt, hjz_lt, by simpa [hy_eq, hz_eq] using hsum⟩

private theorem list_take_sum_pos {α : Type} {l : List α} {f : α → ℕ} {k : ℕ}
    (hk : 0 < k) (hl : 0 < l.length) (hpos : ∀ x ∈ l, 0 < f x) :
    0 < ((l.take k).map f).sum := by
  cases l with
  | nil => simp at hl
  | cons x xs =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      exact Nat.add_pos_left (hpos x (by simp)) _

private theorem acsFeasible_of_exactCover {q : ℕ} (hq : 2 ≤ q) {S : List (ℕ × ℕ × ℕ)}
    (hS_lt : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q)
    (hxc : ExactCover q S) :
    AdditionChainSequenceFeasible (x3cToACS q S) := by
  classical
  obtain ⟨C, hCS, hcov⟩ := hxc
  let Tset (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}
  have hdisj : (C : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint Tset := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (Tset t₁) (Tset t₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    have hxlt : x < 3 * q := by
      obtain ⟨h1, h2, h3⟩ := hS_lt t₁ (hCS t₁ ht₁)
      rcases hx₁ with rfl | rfl | rfl <;> omega
    obtain ⟨_, _, huniq⟩ := hcov x hxlt
    exact hne ((huniq t₁ ⟨ht₁, hx₁⟩).trans (huniq t₂ ⟨ht₂, hx₂⟩).symm)
  have hbiU : C.biUnion Tset = Finset.range (3 * q) := by
    ext x
    simp only [Finset.mem_biUnion, Tset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨h1, h2, h3⟩ := hS_lt t (hCS t ht)
      rcases h with rfl | rfl | rfl <;> omega
    · intro hx
      obtain ⟨t, ⟨htC, htIn⟩, _⟩ := hcov x hx
      exact ⟨t, htC, htIn⟩
  have hC_card : C.card = q := by
    have hTcard : ∀ t ∈ C, (Tset t).card = 3 := by
      intro t ht
      obtain ⟨h1, h2, _⟩ := hS_lt t (hCS t ht)
      simp [Tset, show t.1 ≠ t.2.1 by omega, show t.1 ≠ t.2.2 by omega, show t.2.1 ≠ t.2.2 by omega]
    have hc := congrArg Finset.card hbiU
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul,
      Finset.card_range] at hc
    omega
  let cl := C.toList
  have hcl_len : cl.length = q := by simp [cl, hC_card]
  have hcl_nd : cl.Nodup := Finset.nodup_toList C
  have hcl_mem : ∀ t, t ∈ cl ↔ t ∈ C := fun t => Finset.mem_toList
  let val (t : ℕ × ℕ × ℕ) : ℕ :=
    2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2)
  have hval_pos : ∀ t, 0 < val t := fun t =>
    Nat.add_pos_left (Nat.add_pos_left (Nat.two_pow_pos _) _) _
  let psum (m : ℕ) : ℕ := ((cl.take (m + 1)).map val).sum
  have hpsum_last : psum (q - 1) = x3cOnes q := by
    have htake : cl.take (q - 1 + 1) = cl := List.take_of_length_le (by omega)
    simp only [psum, htake]
    have hsumC : (cl.map val).sum = ∑ t ∈ C, val t := by
      have h1 : ∑ t ∈ cl.toFinset, val t = (cl.map val).sum := List.sum_toFinset val hcl_nd
      rw [← h1]; congr 1; ext t; simp [hcl_mem]
    rw [hsumC]
    have hval_eq : ∀ t ∈ C, val t = ∑ i ∈ Tset t, 2 ^ (x3cStride q * i) := by
      intro t ht
      obtain ⟨h1, h2, _⟩ := hS_lt t (hCS t ht)
      simp only [val, Tset,
        Finset.sum_insert (show t.1 ∉ ({t.2.1, t.2.2} : Finset ℕ) by simp; omega),
        Finset.sum_pair (show t.2.1 ≠ t.2.2 by omega)]
      ring
    rw [Finset.sum_congr rfl hval_eq, ← Finset.sum_biUnion hdisj, hbiU]
    rfl
  let ps := (List.range (q - 1)).map (fun m => psum (m + 1))
  let A : Finset ℕ := (x3cPowList q ++ x3cRList q S ++ x3cSList q S ++ ps).toFinset
  have hones_mem : x3cOnes q ∈ A := by
    have hmem_ps : x3cOnes q ∈ ps := by
      simp only [ps, List.mem_map, List.mem_range]
      exact ⟨q - 2, by omega, by rw [show q - 2 + 1 = q - 1 by omega, hpsum_last]⟩
    simp only [A, List.mem_toFinset, List.mem_append]
    exact Or.inr hmem_ps
  have hA_card : A.card ≤ x3cBound q S + 1 := by
    have h1 : A.card ≤ (x3cPowList q ++ x3cRList q S ++ x3cSList q S ++ ps).length :=
      List.toFinset_card_le _
    have h2 : (x3cPowList q ++ x3cRList q S ++ x3cSList q S ++ ps).length =
        (x3cP0 q + 1) + S.length + S.length + (q - 1) := by
      simp [x3cPowList, x3cRList, x3cSList, ps]; omega
    simp only [x3cBound]; omega
  have h1A : 1 ∈ A := by
    simp only [A, List.mem_toFinset, List.mem_append, x3cPowList, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨0, Nat.succ_pos _, rfl⟩))
  have hposA : ∀ x ∈ A, 1 ≤ x := by
    intro x hx
    simp only [A, List.mem_toFinset, List.mem_append, x3cPowList, x3cRList, x3cSList, ps,
      List.mem_map, List.mem_range] at hx
    rcases hx with ((⟨e, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨m, _, rfl⟩
    · exact Nat.two_pow_pos e
    · exact Nat.add_pos_left (Nat.two_pow_pos _) _
    · exact hval_pos t
    · exact list_take_sum_pos (Nat.succ_pos _) (by omega) (fun t _ => hval_pos t)
  have hstepA : ∀ x ∈ A, x ≠ 1 → ∃ y ∈ A, ∃ z ∈ A, y < x ∧ z < x ∧ x = y + z := by
    intro x hx hne1
    simp only [A, List.mem_toFinset, List.mem_append, x3cPowList, x3cRList, x3cSList, ps,
      List.mem_map, List.mem_range] at hx
    have hpow_in : ∀ e ≤ x3cP0 q, 2 ^ e ∈ A := fun e he => by
      simp only [A, List.mem_toFinset, List.mem_append, x3cPowList, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl ⟨e, by omega, rfl⟩))
    have hS_in : ∀ t ∈ S, val t ∈ A := fun t ht => by
      simp only [A, List.mem_toFinset, List.mem_append, x3cSList, List.mem_map]
      exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    rcases hx with ((⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨m, hm, rfl⟩
    · cases e with
      | zero => exact absurd rfl hne1
      | succ e' =>
        have hlt : 2 ^ e' < 2 ^ (e' + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        exact ⟨2 ^ e', hpow_in e' (by omega), 2 ^ e', hpow_in e' (by omega), hlt, hlt, by ring⟩
    · obtain ⟨h1, h2, h3⟩ := hS_lt t ht
      have he1 : x3cStride q * t.1 ≤ x3cP0 q := Nat.mul_le_mul_left _ (by omega)
      have he2 : x3cStride q * t.2.1 ≤ x3cP0 q := Nat.mul_le_mul_left _ (by omega)
      have hp1 : 0 < 2 ^ (x3cStride q * t.1) := Nat.two_pow_pos _
      have hp2 : 0 < 2 ^ (x3cStride q * t.2.1) := Nat.two_pow_pos _
      exact ⟨2 ^ (x3cStride q * t.1), hpow_in _ he1, 2 ^ (x3cStride q * t.2.1), hpow_in _ he2,
        by omega, by omega, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hS_lt t ht
      have he3 : x3cStride q * t.2.2 ≤ x3cP0 q := Nat.mul_le_mul_left _ (by omega)
      have hR_in : 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) ∈ A := by
        simp only [A, List.mem_toFinset, List.mem_append, x3cRList, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
      have hp1 : 0 < 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) :=
        Nat.add_pos_left (Nat.two_pow_pos _) _
      have hp3 : 0 < 2 ^ (x3cStride q * t.2.2) := Nat.two_pow_pos _
      exact ⟨2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1), hR_in,
        2 ^ (x3cStride q * t.2.2), hpow_in _ he3, by omega, by omega, rfl⟩
    · have hmlt : m + 1 < cl.length := by omega
      have htake_succ : cl.take (m + 1 + 1) = cl.take (m + 1) ++ [cl[m + 1]] := by
        rw [List.take_succ_eq_append_getElem hmlt]
      have hsum_eq : psum (m + 1) = psum m + val cl[m + 1] := by
        simp only [psum, htake_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
      have hzm : val cl[m + 1] ∈ A := hS_in _ (hCS _ ((hcl_mem _).1 (List.getElem_mem hmlt)))
      have hym : psum m ∈ A := by
        cases m with
        | zero =>
          have h0 : 0 < cl.length := by omega
          have ht1 : cl.take (0 + 1) = [cl[0]] := by
            rw [List.take_succ_eq_append_getElem h0]; simp
          have h0eq : psum 0 = val cl[0] := by
            simp only [psum, ht1, List.map_singleton, List.sum_singleton]
          rw [h0eq]
          exact hS_in _ (hCS _ ((hcl_mem _).1 (List.getElem_mem h0)))
        | succ m' =>
          simp only [A, List.mem_toFinset, List.mem_append, ps, List.mem_map, List.mem_range]
          exact Or.inr ⟨m', by omega, rfl⟩
      have hypos : 0 < psum m :=
        list_take_sum_pos (Nat.succ_pos _) (by omega) (fun t _ => hval_pos t)
      have hzpos : 0 < val cl[m + 1] := hval_pos _
      exact ⟨psum m, hym, val cl[m + 1], hzm, by omega, by omega, hsum_eq⟩
  obtain ⟨a, ha_chain, ha_len, ha_mem⟩ := isAdditionChain_of_closed_finset h1A hposA hstepA
  refine ⟨a, ha_chain, by rw [ha_len]; exact hA_card, fun x hx => (ha_mem x).2 ?_⟩
  simp only [x3cToACS, x3cSeq, List.mem_append, List.mem_singleton] at hx
  rcases hx with ((hx | hx) | hx) | rfl
  · simp only [A, List.mem_toFinset, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))
  · simp only [A, List.mem_toFinset, List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))
  · simp only [A, List.mem_toFinset, List.mem_append]; exact Or.inl (Or.inr hx)
  · exact hones_mem

private def dagReach (U : Finset ℕ) (lc rc : ℕ → ℕ)
    (hdec : ∀ u ∈ U, lc u < u ∧ rc u < u) (x : ℕ) : Finset ℕ :=
  if hx : x ∈ U then
    have _ : lc x < x := (hdec x hx).1
    have _ : rc x < x := (hdec x hx).2
    insert x (dagReach U lc rc hdec (lc x) ∪ dagReach U lc rc hdec (rc x))
  else ∅
termination_by x

private def dagMult (U : Finset ℕ) (lc rc : ℕ → ℕ)
    (hdec : ∀ u ∈ U, lc u < u ∧ rc u < u) (x z : ℕ) : ℕ :=
  if hx : x ∈ U then
    have _ : lc x < x := (hdec x hx).1
    have _ : rc x < x := (hdec x hx).2
    dagMult U lc rc hdec (lc x) z + dagMult U lc rc hdec (rc x) z
  else if z = x then 1 else 0
termination_by x

private theorem dagReach_sub {U : Finset ℕ} {lc rc : ℕ → ℕ}
    {hdec : ∀ u ∈ U, lc u < u ∧ rc u < u} (x : ℕ) :
    dagReach U lc rc hdec x ⊆ U := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    unfold dagReach
    split_ifs with hx
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hy | hy
      · exact hx
      · exact ih _ (hdec x hx).1 hy
      · exact ih _ (hdec x hx).2 hy
    · exact Finset.empty_subset _

private theorem dagReach_self {U : Finset ℕ} {lc rc : ℕ → ℕ}
    {hdec : ∀ u ∈ U, lc u < u ∧ rc u < u} {x : ℕ} (hx : x ∈ U) :
    x ∈ dagReach U lc rc hdec x := by
  unfold dagReach; simp [hx]

private theorem dagReach_closed {U : Finset ℕ} {lc rc : ℕ → ℕ}
    {hdec : ∀ u ∈ U, lc u < u ∧ rc u < u} (x u : ℕ) (hu : u ∈ dagReach U lc rc hdec x) :
    (lc u ∈ U → lc u ∈ dagReach U lc rc hdec x) ∧
    (rc u ∈ U → rc u ∈ dagReach U lc rc hdec x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    unfold dagReach at hu ⊢
    split_ifs at hu ⊢ with hx
    · simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢
      rcases hu with rfl | hu | hu
      · exact ⟨fun h => Or.inr (Or.inl (dagReach_self h)),
          fun h => Or.inr (Or.inr (dagReach_self h))⟩
      · obtain ⟨h1, h2⟩ := ih _ (hdec x hx).1 hu
        exact ⟨fun h => Or.inr (Or.inl (h1 h)), fun h => Or.inr (Or.inl (h2 h))⟩
      · obtain ⟨h1, h2⟩ := ih _ (hdec x hx).2 hu
        exact ⟨fun h => Or.inr (Or.inr (h1 h)), fun h => Or.inr (Or.inr (h2 h))⟩
    · simp at hu

private theorem dagReach_parent {U : Finset ℕ} {lc rc : ℕ → ℕ}
    {hdec : ∀ u ∈ U, lc u < u ∧ rc u < u} (x v : ℕ)
    (hv : v ∈ dagReach U lc rc hdec x) (hne : v ≠ x) :
    ∃ u ∈ dagReach U lc rc hdec x, lc u = v ∨ rc u = v := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    unfold dagReach at hv ⊢
    split_ifs at hv ⊢ with hx
    · simp only [Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hv | hv
      · exact absurd rfl hne
      · by_cases hvl : v = lc x
        · exact ⟨x, Finset.mem_insert_self _ _, Or.inl hvl.symm⟩
        · obtain ⟨u, hu, hlr⟩ := ih _ (hdec x hx).1 hv hvl
          exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_left _ hu), hlr⟩
      · by_cases hvr : v = rc x
        · exact ⟨x, Finset.mem_insert_self _ _, Or.inr hvr.symm⟩
        · obtain ⟨u, hu, hlr⟩ := ih _ (hdec x hx).2 hv hvr
          exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ hu), hlr⟩
    · simp at hv

private theorem dag_leaf_decomp {A L : Finset ℕ} {lc rc : ℕ → ℕ} {root : ℕ}
    (hdec : ∀ u ∈ A \ L, lc u < u ∧ rc u < u)
    (hsum : ∀ u ∈ A \ L, lc u ∈ A ∧ rc u ∈ A ∧ u = lc u + rc u)
    (hroot : root ∈ A \ L) :
    let U := A \ L
    let Ustar := dagReach U lc rc hdec root
    let childOf : ℕ × Bool → ℕ := fun p => if p.2 then rc p.1 else lc p.1
    let Lstar := ((Ustar ×ˢ ({false, true} : Finset Bool)).filter (fun p => childOf p ∉ U)).image
      childOf
    Lstar ⊆ L ∧ Lstar.card ≤ Ustar.card + 1 ∧
    (∑ z ∈ Lstar, dagMult U lc rc hdec root z * z) = root ∧
    (∑ z ∈ Lstar, dagMult U lc rc hdec root z) ≤ 2 ^ Ustar.card := by
  classical
  let U := A \ L
  let Ustar := dagReach U lc rc hdec root
  let childOf : ℕ × Bool → ℕ := fun p => if p.2 then rc p.1 else lc p.1
  let allEdges : Finset (ℕ × Bool) := Ustar ×ˢ ({false, true} : Finset Bool)
  let Eint : Finset (ℕ × Bool) := allEdges.filter fun p => childOf p ∈ U
  let Elv : Finset (ℕ × Bool) := allEdges.filter fun p => childOf p ∉ U
  let Lstar : Finset ℕ := Elv.image childOf
  have hUstar_sub : Ustar ⊆ U := dagReach_sub root
  have hroot_Ustar : root ∈ Ustar := dagReach_self hroot
  have hLstar_sub : Lstar ⊆ L := by
    intro z hz
    obtain ⟨⟨u, b⟩, hmem, rfl⟩ := Finset.mem_image.1 hz
    simp only [Elv, allEdges, Finset.mem_filter, Finset.mem_product] at hmem
    have huU : u ∈ U := hUstar_sub hmem.1.1
    have hs := hsum u huU
    have hzA : childOf (u, b) ∈ A := by cases b <;> simp [childOf, hs.1, hs.2.1]
    have hzNotU : childOf (u, b) ∉ U := hmem.2
    by_contra hzNotL
    exact hzNotU (Finset.mem_sdiff.2 ⟨hzA, hzNotL⟩)
  have hLstar_card : Lstar.card ≤ Ustar.card + 1 := by
    have htot : Eint.card + Elv.card = allEdges.card := by
      simpa [Eint, Elv] using Finset.card_filter_add_card_filter_not
        (s := allEdges) (p := fun p => childOf p ∈ U)
    have hall : allEdges.card = 2 * Ustar.card := by
      simp [allEdges, Finset.card_product, mul_comm]
    have hsurj : Set.SurjOn childOf (Eint : Set (ℕ × Bool))
        ((Ustar.erase root) : Set ℕ) := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_erase] at hv
      obtain ⟨u, hu, hlr⟩ := dagReach_parent root v hv.2 hv.1
      rcases hlr with hl | hr
      · refine ⟨(u, false), ?_, hl⟩
        simp only [Finset.mem_coe, Eint, allEdges, Finset.mem_filter, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, childOf, Bool.false_eq_true, ite_false]
        exact ⟨⟨hu, Or.inl trivial⟩, hl ▸ hUstar_sub hv.2⟩
      · refine ⟨(u, true), ?_, hr⟩
        simp only [Finset.mem_coe, Eint, allEdges, Finset.mem_filter, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, childOf, ite_true]
        exact ⟨⟨hu, Or.inr trivial⟩, hr ▸ hUstar_sub hv.2⟩
    have hint_ge : Ustar.card - 1 ≤ Eint.card := by
      have h1 : (Ustar.erase root).card ≤ Eint.card :=
        Finset.card_le_card_of_surjOn childOf hsurj
      rwa [Finset.card_erase_of_mem hroot_Ustar] at h1
    have hlv_ge : Lstar.card ≤ Elv.card := Finset.card_image_le
    omega
  have hmult_val : ∀ x, (x ∈ Ustar ∨ x ∈ Lstar) →
      (∑ z ∈ Lstar, dagMult U lc rc hdec x z * z) = x ∧
      (∑ z ∈ Lstar, dagMult U lc rc hdec x z) ≤ 2 ^ (Ustar.filter (· ≤ x)).card := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hxUL
      by_cases hxU : x ∈ U
      · have hxUstar : x ∈ Ustar := by
          rcases hxUL with h | h
          · exact h
          · exact absurd (hLstar_sub h) (Finset.mem_sdiff.1 hxU).2
        have hd := hdec x hxU
        have hs := hsum x hxU
        have hcl := dagReach_closed root x hxUstar
        have hlUL : lc x ∈ Ustar ∨ lc x ∈ Lstar := by
          by_cases hlU : lc x ∈ U
          · exact Or.inl (hcl.1 hlU)
          · right
            refine Finset.mem_image.2 ⟨(x, false), ?_, rfl⟩
            simp [Elv, allEdges, childOf, hxUstar, hlU]
        have hrUL : rc x ∈ Ustar ∨ rc x ∈ Lstar := by
          by_cases hrU : rc x ∈ U
          · exact Or.inl (hcl.2 hrU)
          · right
            refine Finset.mem_image.2 ⟨(x, true), ?_, rfl⟩
            simp [Elv, allEdges, childOf, hxUstar, hrU]
        obtain ⟨hlv, hlc⟩ := ih _ hd.1 hlUL
        obtain ⟨hrv, hrc⟩ := ih _ hd.2 hrUL
        have hmeq : ∀ z, dagMult U lc rc hdec x z =
            dagMult U lc rc hdec (lc x) z + dagMult U lc rc hdec (rc x) z := fun z => by
          conv_lhs => unfold dagMult
          simp only [hxU, dite_true]
        constructor
        · calc ∑ z ∈ Lstar, dagMult U lc rc hdec x z * z
              = ∑ z ∈ Lstar, (dagMult U lc rc hdec (lc x) z * z +
                  dagMult U lc rc hdec (rc x) z * z) :=
                Finset.sum_congr rfl fun z _ => by rw [hmeq z, add_mul]
            _ = (∑ z ∈ Lstar, dagMult U lc rc hdec (lc x) z * z) +
                (∑ z ∈ Lstar, dagMult U lc rc hdec (rc x) z * z) := Finset.sum_add_distrib
            _ = lc x + rc x := by rw [hlv, hrv]
            _ = x := hs.2.2.symm
        · have hxF : x ∈ Ustar.filter (· ≤ x) := Finset.mem_filter.2 ⟨hxUstar, le_rfl⟩
          have hlsub : Ustar.filter (· ≤ lc x) ⊆ (Ustar.filter (· ≤ x)).erase x := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
            exact ⟨by omega, hy.1, by omega⟩
          have hrsub : Ustar.filter (· ≤ rc x) ⊆ (Ustar.filter (· ≤ x)).erase x := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
            exact ⟨by omega, hy.1, by omega⟩
          have hcl' : (Ustar.filter (· ≤ lc x)).card ≤ (Ustar.filter (· ≤ x)).card - 1 := by
            have := Finset.card_le_card hlsub
            rwa [Finset.card_erase_of_mem hxF] at this
          have hcr' : (Ustar.filter (· ≤ rc x)).card ≤ (Ustar.filter (· ≤ x)).card - 1 := by
            have := Finset.card_le_card hrsub
            rwa [Finset.card_erase_of_mem hxF] at this
          have hposF : 1 ≤ (Ustar.filter (· ≤ x)).card := Finset.card_pos.2 ⟨x, hxF⟩
          calc ∑ z ∈ Lstar, dagMult U lc rc hdec x z
              = (∑ z ∈ Lstar, dagMult U lc rc hdec (lc x) z) +
                (∑ z ∈ Lstar, dagMult U lc rc hdec (rc x) z) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z _ => hmeq z
            _ ≤ 2 ^ (Ustar.filter (· ≤ lc x)).card + 2 ^ (Ustar.filter (· ≤ rc x)).card :=
                Nat.add_le_add hlc hrc
            _ ≤ 2 ^ ((Ustar.filter (· ≤ x)).card - 1) + 2 ^ ((Ustar.filter (· ≤ x)).card - 1) :=
                Nat.add_le_add (Nat.pow_le_pow_right (by omega) hcl')
                  (Nat.pow_le_pow_right (by omega) hcr')
            _ = 2 ^ (Ustar.filter (· ≤ x)).card := by
                rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hposF]
      · have hxLstar : x ∈ Lstar := by
          rcases hxUL with h | h
          · exact absurd (hUstar_sub h) hxU
          · exact h
        have hmeq : ∀ z, dagMult U lc rc hdec x z = if z = x then 1 else 0 := fun z => by
          unfold dagMult; simp [hxU]
        constructor
        · rw [Finset.sum_congr rfl (fun z _ => by rw [hmeq z])]
          simp [hxLstar]
        · rw [Finset.sum_congr rfl (fun z _ => hmeq z)]
          simp only [Finset.sum_ite_eq', hxLstar, ite_true]
          exact Nat.one_le_two_pow
  obtain ⟨hval, hle⟩ := hmult_val root (Or.inl hroot_Ustar)
  exact ⟨hLstar_sub, hLstar_card, hval,
    hle.trans (Nat.pow_le_pow_right (by omega) (Finset.card_le_card (Finset.filter_subset _ _)))⟩

private noncomputable def x3cTouch (q : ℕ) (S : List (ℕ × ℕ × ℕ)) (z : ℕ) : Finset ℕ := by
  classical
  exact if h1 : ∃ e, z = 2 ^ e then {(h1.choose / x3cD q + 1) / 2}
    else if h2 : ∃ t ∈ S, z = 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) then
      {h2.choose.1, h2.choose.2.1}
    else if h3 : ∃ t ∈ S,
        z = 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2) then
      {h3.choose.1, h3.choose.2.1, h3.choose.2.2}
    else ∅

private theorem x3c_split_avoiding {q : ℕ} {S : List (ℕ × ℕ × ℕ)}
    (hS_lt : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q)
    {i z : ℕ}
    (hzL : z ∈ (x3cPowList q).toFinset ∪ (x3cRList q S).toFinset ∪ (x3cSList q S).toFinset)
    (hni : i ∉ x3cTouch q S z) :
    let B := 2 ^ x3cD q
    ∃ lo hi : ℕ, z = lo + hi ∧ (if i = 0 then lo = 0 else lo < B ^ (2 * i - 1)) ∧
      B ^ (2 * i + 1) ∣ hi := by
  classical
  let B : ℕ := 2 ^ x3cD q
  have hB_pos : 0 < B := Nat.two_pow_pos _
  have hd_pos : 0 < x3cD q := by simp [x3cD]
  have hs_pos : 0 < x3cStride q := by simp [x3cStride, x3cD]
  have hB_ge4 : 4 ≤ B := by
    have h4 : 4 = 2 ^ 2 := by norm_num
    rw [h4]; exact Nat.pow_le_pow_right (by omega) (by simp [x3cD])
  have hB_sq : ∀ j : ℕ, 2 ^ (x3cStride q * j) = B ^ (2 * j) := fun j => by
    simp only [B, x3cStride, ← pow_mul]; congr 1; ring
  simp only [Finset.mem_union, List.mem_toFinset, x3cPowList, x3cRList, x3cSList,
    List.mem_map, List.mem_range] at hzL
  rcases hzL with (⟨e, _, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · have h1 : ∃ e', 2 ^ e = 2 ^ e' := ⟨e, rfl⟩
    have he_eq : h1.choose = e :=
      (Nat.pow_right_injective (by omega : 2 ≤ 2) h1.choose_spec).symm
    have hne_i : (e / x3cD q + 1) / 2 ≠ i := by
      intro heq
      apply hni
      simp only [x3cTouch, h1, dite_true, he_eq, heq, Finset.mem_singleton]
    set m := e / x3cD q
    by_cases hm : m + 1 < 2 * i
    · have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hm
      have hmle : m + 1 ≤ 2 * i - 1 := by omega
      refine ⟨2 ^ e, 0, by omega, ?_, dvd_zero _⟩
      simp only [hi0, ite_false]
      have he_lt : e < x3cD q * (m + 1) := by
        have hdm := Nat.div_add_mod e (x3cD q)
        have hmod := Nat.mod_lt e hd_pos
        change e < x3cD q * (e / x3cD q + 1)
        nlinarith
      calc 2 ^ e < 2 ^ (x3cD q * (m + 1)) := Nat.pow_lt_pow_right (by omega) he_lt
        _ = B ^ (m + 1) := by simp [B, pow_mul]
        _ ≤ B ^ (2 * i - 1) := Nat.pow_le_pow_right hB_pos hmle
    · have hge : 2 * i + 1 ≤ m := by
        have hdm := Nat.div_add_mod (m + 1) 2
        have hmod := Nat.mod_lt (m + 1) (by omega : 0 < 2)
        omega
      refine ⟨0, 2 ^ e, by omega, by split_ifs <;> simp, ?_⟩
      have hle_e : x3cD q * (2 * i + 1) ≤ e := by
        have hdm := Nat.div_mul_le_self e (x3cD q)
        have hge' : 2 * i + 1 ≤ e / x3cD q := hge
        nlinarith
      rw [show B ^ (2 * i + 1) = 2 ^ (x3cD q * (2 * i + 1)) by simp [B, pow_mul]]
      exact Nat.pow_dvd_pow 2 hle_e
  · have hnot1 : ¬ ∃ e, 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) = 2 ^ e :=
      fun ⟨e, heq⟩ => two_pow_ne_pair (Nat.mul_lt_mul_of_pos_left (hS_lt t ht).1 hs_pos) heq.symm
    have h2 : ∃ t' ∈ S, 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) =
        2 ^ (x3cStride q * t'.1) + 2 ^ (x3cStride q * t'.2.1) := ⟨t, ht, rfl⟩
    have hpair_eq : h2.choose.1 = t.1 ∧ h2.choose.2.1 = t.2.1 := by
      obtain ⟨h1, h2'⟩ := two_pow_pair_inj
        (Nat.mul_lt_mul_of_pos_left (hS_lt h2.choose h2.choose_spec.1).1 hs_pos)
        (Nat.mul_lt_mul_of_pos_left (hS_lt t ht).1 hs_pos) h2.choose_spec.2.symm
      exact ⟨Nat.eq_of_mul_eq_mul_left hs_pos h1, Nat.eq_of_mul_eq_mul_left hs_pos h2'⟩
    have hne1 : i ≠ t.1 ∧ i ≠ t.2.1 := by
      constructor <;> intro heq <;> apply hni <;>
        simp [x3cTouch, hnot1, h2, hpair_eq.1, hpair_eq.2, heq]
    rw [hB_sq t.1, hB_sq t.2.1]
    let lo := (if t.1 < i then B ^ (2 * t.1) else 0) + (if t.2.1 < i then B ^ (2 * t.2.1) else 0)
    let hi' := (if t.1 < i then 0 else B ^ (2 * t.1)) + (if t.2.1 < i then 0 else B ^ (2 * t.2.1))
    refine ⟨lo, hi', ?_, ?_, ?_⟩
    · dsimp only [lo, hi']; split_ifs <;> omega
    · dsimp only [lo]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ite_false]
        have hle_term : ∀ u : ℕ, (if u < i then B ^ (2 * u) else 0) ≤ B ^ (2 * i - 2) := by
          intro u; split_ifs with hu
          · exact Nat.pow_le_pow_right hB_pos (by omega)
          · exact Nat.zero_le _
        have h2B : 2 * B ^ (2 * i - 2) < B ^ (2 * i - 1) := by
          rw [show 2 * i - 1 = (2 * i - 2) + 1 by omega, pow_succ]
          have : 0 < B ^ (2 * i - 2) := pow_pos hB_pos _
          nlinarith
        have ht1 := hle_term t.1; have ht2 := hle_term t.2.1
        change _ < B ^ (2 * i - 1); omega
    · dsimp only [hi']
      refine dvd_add ?_ ?_
      · split_ifs
        · exact dvd_zero _
        · exact pow_dvd_pow B (by omega)
      · split_ifs
        · exact dvd_zero _
        · exact pow_dvd_pow B (by omega)
  · have hnot1 : ¬ ∃ e, 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) +
        2 ^ (x3cStride q * t.2.2) = 2 ^ e := fun ⟨e, heq⟩ => by
      have ht' := hS_lt t ht
      exact two_pow_ne_triple
        ⟨Nat.mul_lt_mul_of_pos_left ht'.1 hs_pos, Nat.mul_lt_mul_of_pos_left ht'.2.1 hs_pos⟩
        heq.symm
    have hnot2 : ¬ ∃ t' ∈ S, 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) +
        2 ^ (x3cStride q * t.2.2) = 2 ^ (x3cStride q * t'.1) + 2 ^ (x3cStride q * t'.2.1) :=
      fun ⟨t', ht', heq⟩ => by
        have ht1 := hS_lt t ht; have ht2 := hS_lt t' ht'
        exact two_pow_pair_ne_triple (Nat.mul_lt_mul_of_pos_left ht2.1 hs_pos)
          ⟨Nat.mul_lt_mul_of_pos_left ht1.1 hs_pos, Nat.mul_lt_mul_of_pos_left ht1.2.1 hs_pos⟩
          heq.symm
    have h3 : ∃ t' ∈ S, 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) +
        2 ^ (x3cStride q * t.2.2) = 2 ^ (x3cStride q * t'.1) + 2 ^ (x3cStride q * t'.2.1) +
        2 ^ (x3cStride q * t'.2.2) := ⟨t, ht, rfl⟩
    have htriple_eq : h3.choose = t := by
      have h1 := hS_lt h3.choose h3.choose_spec.1; have h2 := hS_lt t ht
      obtain ⟨e1, e2, e3⟩ := two_pow_triple_inj
        ⟨Nat.mul_lt_mul_of_pos_left h1.1 hs_pos, Nat.mul_lt_mul_of_pos_left h1.2.1 hs_pos⟩
        ⟨Nat.mul_lt_mul_of_pos_left h2.1 hs_pos, Nat.mul_lt_mul_of_pos_left h2.2.1 hs_pos⟩
        h3.choose_spec.2.symm
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs_pos e1)
        (Prod.ext (Nat.eq_of_mul_eq_mul_left hs_pos e2) (Nat.eq_of_mul_eq_mul_left hs_pos e3))
    have hne1 : i ≠ t.1 ∧ i ≠ t.2.1 ∧ i ≠ t.2.2 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> apply hni <;>
        simp [x3cTouch, hnot1, hnot2, h3, htriple_eq, heq]
    rw [hB_sq t.1, hB_sq t.2.1, hB_sq t.2.2]
    let lo := (if t.1 < i then B ^ (2 * t.1) else 0) +
      (if t.2.1 < i then B ^ (2 * t.2.1) else 0) + (if t.2.2 < i then B ^ (2 * t.2.2) else 0)
    let hi' := (if t.1 < i then 0 else B ^ (2 * t.1)) +
      (if t.2.1 < i then 0 else B ^ (2 * t.2.1)) + (if t.2.2 < i then 0 else B ^ (2 * t.2.2))
    refine ⟨lo, hi', ?_, ?_, ?_⟩
    · dsimp only [lo, hi']; split_ifs <;> omega
    · dsimp only [lo]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ite_false]
        have hle_term : ∀ u : ℕ, (if u < i then B ^ (2 * u) else 0) ≤ B ^ (2 * i - 2) := by
          intro u; split_ifs with hu
          · exact Nat.pow_le_pow_right hB_pos (by omega)
          · exact Nat.zero_le _
        have h3B : 3 * B ^ (2 * i - 2) < B ^ (2 * i - 1) := by
          rw [show 2 * i - 1 = (2 * i - 2) + 1 by omega, pow_succ]
          have : 0 < B ^ (2 * i - 2) := pow_pos hB_pos _
          nlinarith
        have ht1 := hle_term t.1; have ht2 := hle_term t.2.1; have ht3 := hle_term t.2.2
        change _ < B ^ (2 * i - 1); omega
    · dsimp only [hi']
      refine dvd_add (dvd_add ?_ ?_) ?_
      · split_ifs
        · exact dvd_zero _
        · exact pow_dvd_pow B (by omega)
      · split_ifs
        · exact dvd_zero _
        · exact pow_dvd_pow B (by omega)
      · split_ifs
        · exact dvd_zero _
        · exact pow_dvd_pow B (by omega)

private theorem exactCover_of_acsFeasible {q : ℕ} (hq : 2 ≤ q) {S : List (ℕ × ℕ × ℕ)}
    (hS_lt : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q)
    (hS_nd : (S.map fun t => (t.1, t.2.1)).Nodup)
    (hacs : AdditionChainSequenceFeasible (x3cToACS q S)) :
    ExactCover q S := by
  classical
  obtain ⟨a, ⟨hhead, hpw, hstep⟩, hlen, hsub⟩ := hacs
  let A : Finset ℕ := a.toFinset
  have hA_card : A.card ≤ x3cBound q S + 1 := (List.toFinset_card_le a).trans hlen
  let Lpow : Finset ℕ := (x3cPowList q).toFinset
  let Lr : Finset ℕ := (x3cRList q S).toFinset
  let Ls : Finset ℕ := (x3cSList q S).toFinset
  let L : Finset ℕ := Lpow ∪ Lr ∪ Ls
  have hs_pos : 0 < x3cStride q := by simp [x3cStride, x3cD]
  have hpow_card : Lpow.card = x3cP0 q + 1 := by
    have hnd : (x3cPowList q).Nodup :=
      List.Nodup.map (fun e₁ e₂ h => Nat.pow_right_injective (by omega : 2 ≤ 2) h) List.nodup_range
    rw [List.toFinset_card_of_nodup hnd]; simp [x3cPowList]
  have hLr_card : Lr.card = S.length := by
    have hnd : (x3cRList q S).Nodup := by
      rw [x3cRList]
      have hmap : S.map (fun t => 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1)) =
          (S.map fun t => (t.1, t.2.1)).map
            (fun p => 2 ^ (x3cStride q * p.1) + 2 ^ (x3cStride q * p.2)) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_) hS_nd
      simp only [List.mem_map] at hp₁ hp₂
      obtain ⟨t₁, ht₁, rfl⟩ := hp₁; obtain ⟨t₂, ht₂, rfl⟩ := hp₂
      have ht1 := hS_lt t₁ ht₁; have ht2 := hS_lt t₂ ht₂
      obtain ⟨h1, h2⟩ := two_pow_pair_inj (Nat.mul_lt_mul_of_pos_left ht1.1 hs_pos)
        (Nat.mul_lt_mul_of_pos_left ht2.1 hs_pos) heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs_pos h1) (Nat.eq_of_mul_eq_mul_left hs_pos h2)
    rw [List.toFinset_card_of_nodup hnd]; simp [x3cRList]
  have hLs_card : Ls.card = S.length := by
    have hS_nodup : S.Nodup := List.Nodup.of_map _ hS_nd
    have hnd : (x3cSList q S).Nodup := by
      rw [x3cSList]
      refine List.Nodup.map_on (fun t₁ ht₁ t₂ ht₂ heq => ?_) hS_nodup
      have ht1 := hS_lt t₁ ht₁; have ht2 := hS_lt t₂ ht₂
      obtain ⟨h1, h2, h3⟩ := two_pow_triple_inj
        ⟨Nat.mul_lt_mul_of_pos_left ht1.1 hs_pos, Nat.mul_lt_mul_of_pos_left ht1.2.1 hs_pos⟩
        ⟨Nat.mul_lt_mul_of_pos_left ht2.1 hs_pos, Nat.mul_lt_mul_of_pos_left ht2.2.1 hs_pos⟩ heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs_pos h1)
        (Prod.ext (Nat.eq_of_mul_eq_mul_left hs_pos h2) (Nat.eq_of_mul_eq_mul_left hs_pos h3))
    rw [List.toFinset_card_of_nodup hnd]; simp [x3cSList]
  have hdisj_pr : Disjoint Lpow Lr := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Lpow, Lr, x3cPowList, x3cRList, List.mem_toFinset, List.mem_map] at h1 h2
    obtain ⟨e, _, rfl⟩ := h1; obtain ⟨t, ht, heq⟩ := h2
    exact two_pow_ne_pair (Nat.mul_lt_mul_of_pos_left (hS_lt t ht).1 hs_pos) heq.symm
  have hdisj_ps : Disjoint Lpow Ls := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Lpow, Ls, x3cPowList, x3cSList, List.mem_toFinset, List.mem_map] at h1 h2
    obtain ⟨e, _, rfl⟩ := h1; obtain ⟨t, ht, heq⟩ := h2
    have ht' := hS_lt t ht
    exact two_pow_ne_triple
      ⟨Nat.mul_lt_mul_of_pos_left ht'.1 hs_pos, Nat.mul_lt_mul_of_pos_left ht'.2.1 hs_pos⟩ heq.symm
  have hdisj_rs : Disjoint Lr Ls := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Lr, Ls, x3cRList, x3cSList, List.mem_toFinset, List.mem_map] at h1 h2
    obtain ⟨t₁, ht₁, rfl⟩ := h1; obtain ⟨t₂, ht₂, heq⟩ := h2
    have h1' := hS_lt t₁ ht₁; have h2' := hS_lt t₂ ht₂
    exact two_pow_pair_ne_triple (Nat.mul_lt_mul_of_pos_left h1'.1 hs_pos)
      ⟨Nat.mul_lt_mul_of_pos_left h2'.1 hs_pos, Nat.mul_lt_mul_of_pos_left h2'.2.1 hs_pos⟩ heq.symm
  have hones_notL : x3cOnes q ∉ L := by
    have hones_sum : x3cOnes q = ∑ y ∈ (Finset.range (3 * q)).image (x3cStride q * ·), 2 ^ y := by
      rw [x3cOnes, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hs_pos h)]
    have hones_card : ((Finset.range (3 * q)).image (x3cStride q * ·)).card = 3 * q := by
      rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hs_pos h),
        Finset.card_range]
    intro hmem
    simp only [L, Lpow, Lr, Ls, Finset.mem_union, List.mem_toFinset, x3cPowList, x3cRList, x3cSList,
      List.mem_map] at hmem
    rcases hmem with (⟨e, _, heq⟩ | ⟨t, ht, heq⟩) | ⟨t, ht, heq⟩
    · have hfs : ({e} : Finset ℕ) = (Finset.range (3 * q)).image (x3cStride q * ·) :=
        finset_sum_two_pow_inj (by rw [Finset.sum_singleton, heq, hones_sum])
      have hc := congrArg Finset.card hfs; rw [Finset.card_singleton, hones_card] at hc; omega
    · have hlt := hS_lt t ht
      have h12 : x3cStride q * t.1 < x3cStride q * t.2.1 := Nat.mul_lt_mul_of_pos_left hlt.1 hs_pos
      have hfs : ({x3cStride q * t.1, x3cStride q * t.2.1} : Finset ℕ) =
          (Finset.range (3 * q)).image (x3cStride q * ·) :=
        finset_sum_two_pow_inj (by rw [Finset.sum_pair (by omega), heq, hones_sum])
      have hc := congrArg Finset.card hfs
      rw [Finset.card_pair (by omega), hones_card] at hc; omega
    · have hlt := hS_lt t ht
      have h12 : x3cStride q * t.1 < x3cStride q * t.2.1 := Nat.mul_lt_mul_of_pos_left hlt.1 hs_pos
      have h23 : x3cStride q * t.2.1 < x3cStride q * t.2.2 :=
        Nat.mul_lt_mul_of_pos_left hlt.2.1 hs_pos
      have hfs : ({x3cStride q * t.1, x3cStride q * t.2.1, x3cStride q * t.2.2} : Finset ℕ) =
          (Finset.range (3 * q)).image (x3cStride q * ·) :=
        finset_sum_two_pow_inj (by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
            ← add_assoc, heq, hones_sum])
      have hc := congrArg Finset.card hfs
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega),
        hones_card] at hc; omega
  have hL_sub : L ⊆ A := by
    intro x hx
    simp only [A, List.mem_toFinset]
    apply hsub x
    simp only [L, Lpow, Lr, Ls, Finset.mem_union, List.mem_toFinset] at hx
    simp only [x3cToACS, x3cSeq, List.mem_append]
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
  have hL_card : L.card = x3cP0 q + 1 + 2 * S.length := by
    rw [show L = (Lpow ∪ Lr) ∪ Ls from rfl,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_ps, hdisj_rs⟩),
      Finset.card_union_of_disjoint hdisj_pr, hpow_card, hLr_card, hLs_card]
    omega
  have hU_card : (A \ L).card ≤ q - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hL_sub
    simp only [x3cBound] at hA_card
    omega
  have hones_U : x3cOnes q ∈ A \ L := by
    refine Finset.mem_sdiff.2 ⟨?_, hones_notL⟩
    simp only [A, List.mem_toFinset]
    exact hsub (x3cOnes q) (by simp [x3cToACS, x3cSeq])
  have hU_sum : ∀ u ∈ A \ L, ∃ y ∈ A, ∃ z ∈ A, y < u ∧ z < u ∧ u = y + z := by
    intro u hu
    have huA : u ∈ a := List.mem_toFinset.1 (Finset.mem_sdiff.1 hu).1
    have huNotL : u ∉ L := (Finset.mem_sdiff.1 hu).2
    have h1L : 1 ∈ L := by
      simp only [L, Lpow, Finset.mem_union, List.mem_toFinset, x3cPowList, List.mem_map,
        List.mem_range]
      exact Or.inl (Or.inl ⟨0, Nat.succ_pos _, rfl⟩)
    have hne1 : u ≠ 1 := fun h => huNotL (h ▸ h1L)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 huA
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have hopt : a[0]? = some 1 := by rw [← List.head?_eq_getElem?, hhead]
      rw [List.getElem?_eq_getElem hi] at hopt
      exact hne1 (Option.some.inj hopt)
    obtain ⟨j, k, hj, hk, hjk⟩ := hstep ⟨i, hi⟩ hi_pos
    have hltj : a[j.val] < a[i] := (List.pairwise_iff_getElem.1 hpw) j.val i j.isLt hi hj
    have hltk : a[k.val] < a[i] := (List.pairwise_iff_getElem.1 hpw) k.val i k.isLt hi hk
    exact ⟨a[j.val], List.mem_toFinset.2 (List.getElem_mem j.isLt),
      a[k.val], List.mem_toFinset.2 (List.getElem_mem k.isLt), hltj, hltk, hjk⟩
  let lchild (u : ℕ) : ℕ := if hu : u ∈ A \ L then (hU_sum u hu).choose else 0
  let rchild (u : ℕ) : ℕ := if hu : u ∈ A \ L then (hU_sum u hu).choose_spec.2.choose else 0
  have hdec : ∀ u ∈ A \ L, lchild u < u ∧ rchild u < u := fun u hu => by
    simp only [lchild, rchild, hu, dite_true]
    obtain ⟨_, hz⟩ := (hU_sum u hu).choose_spec
    exact ⟨hz.choose_spec.2.1, hz.choose_spec.2.2.1⟩
  have hsumU : ∀ u ∈ A \ L, lchild u ∈ A ∧ rchild u ∈ A ∧ u = lchild u + rchild u := fun u hu => by
    simp only [lchild, rchild, hu, dite_true]
    obtain ⟨hyA, hz⟩ := (hU_sum u hu).choose_spec
    exact ⟨hyA, hz.choose_spec.1, hz.choose_spec.2.2.2⟩
  obtain ⟨hLstar_sub, hLstar_card_u, hones_eq, hones_sum_le⟩ :=
    dag_leaf_decomp hdec hsumU hones_U
  set Ustar := dagReach (A \ L) lchild rchild hdec (x3cOnes q)
  set childOf : ℕ × Bool → ℕ := fun p => if p.2 then rchild p.1 else lchild p.1
  set Lstar := ((Ustar ×ˢ ({false, true} : Finset Bool)).filter
    (fun p => childOf p ∉ A \ L)).image childOf
  have hUstar_card : Ustar.card ≤ q - 1 :=
    (Finset.card_le_card (dagReach_sub (x3cOnes q))).trans hU_card
  have hLstar_card : Lstar.card ≤ q := by omega
  let mult (z : ℕ) : ℕ := dagMult (A \ L) lchild rchild hdec (x3cOnes q) z
  have hsum_c : ∑ z ∈ Lstar, mult z ≤ 2 ^ (q - 1) :=
    hones_sum_le.trans (Nat.pow_le_pow_right (by omega) hUstar_card)
  let B : ℕ := 2 ^ x3cD q
  have hB_pos : 0 < B := Nat.two_pow_pos _
  have hB_sq : ∀ i : ℕ, 2 ^ (x3cStride q * i) = B ^ (2 * i) := fun i => by
    simp only [B, x3cStride, ← pow_mul]; congr 1; ring
  let touch := x3cTouch q S
  have hcover : ∀ i < 3 * q, i ∈ Lstar.biUnion touch := by
    intro i hi
    by_contra hni
    simp only [Finset.mem_biUnion, not_exists, not_and] at hni
    have hlo_hi : ∀ z ∈ Lstar, ∃ lo hi, z = lo + hi ∧
        (if i = 0 then lo = 0 else lo < B ^ (2 * i - 1)) ∧ B ^ (2 * i + 1) ∣ hi :=
      fun z hz => x3c_split_avoiding hS_lt (hLstar_sub hz) (hni z hz)
    let loOf (z : ℕ) : ℕ := if hz : z ∈ Lstar then (hlo_hi z hz).choose else 0
    let hiOf (z : ℕ) : ℕ := if hz : z ∈ Lstar then (hlo_hi z hz).choose_spec.choose else 0
    have hsum_split : x3cOnes q =
        (∑ z ∈ Lstar, mult z * loOf z) +
        (∑ z ∈ Lstar, mult z * hiOf z) := by
      rw [← hones_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← mul_add]
      simp only [loOf, hiOf, hz, dite_true]
      exact congrArg (mult z * ·) (hlo_hi z hz).choose_spec.choose_spec.1
    have hlo_lt : ∑ z ∈ Lstar, mult z * loOf z < B ^ (2 * i) := by
      by_cases hi0 : i = 0
      · subst hi0
        have hzero : ∑ z ∈ Lstar, mult z * loOf z = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have h0 := (hlo_hi z hz).choose_spec.choose_spec.2.1
            simp only [ite_true] at h0
            simp only [loOf, hz, dite_true, h0, mul_zero]
        rw [hzero]; exact Nat.one_pos
      · have hle : ∑ z ∈ Lstar, mult z * loOf z ≤
            (∑ z ∈ Lstar, mult z) * B ^ (2 * i - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun z hz => Nat.mul_le_mul_left _ ?_
          have := (hlo_hi z hz).choose_spec.choose_spec.2.1
          simp only [loOf, hz, dite_true, hi0, ite_false] at this ⊢
          exact this.le
        calc ∑ z ∈ Lstar, mult z * loOf z
            ≤ (∑ z ∈ Lstar, mult z) * B ^ (2 * i - 1) := hle
          _ ≤ 2 ^ (q - 1) * B ^ (2 * i - 1) := Nat.mul_le_mul_right _ hsum_c
          _ < B * B ^ (2 * i - 1) := by
              have hltB : 2 ^ (q - 1) < B := Nat.pow_lt_pow_right (by omega) (by simp [x3cD]; omega)
              exact Nat.mul_lt_mul_of_pos_right hltB (pow_pos hB_pos _)
          _ = B ^ (2 * i) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hhi_dvd : B ^ (2 * i + 1) ∣ ∑ z ∈ Lstar, mult z * hiOf z := by
      refine Finset.dvd_sum fun z hz => dvd_mul_of_dvd_right ?_ _
      simp only [hiOf, hz, dite_true]
      exact (hlo_hi z hz).choose_spec.choose_spec.2.2
    -- Mod B ^ (2 * i + 1) contradiction!
    have hmod_lhs : x3cOnes q % B ^ (2 * i + 1) < B ^ (2 * i) := by
      obtain ⟨k, hk⟩ := hhi_dvd
      rw [hsum_split, hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      · exact hlo_lt
      · exact lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right hB_pos (by omega))
    -- On the other hand, x3cOnes q = (∑ j < i+1, B^(2j)) + (multiple of B^(2i+1))
    have hones_mod : B ^ (2 * i) ≤ x3cOnes q % B ^ (2 * i + 1) := by
      have hdecomp : x3cOnes q =
          (∑ j ∈ Finset.range (i + 1), B ^ (2 * j)) +
          (∑ j ∈ (Finset.range (3 * q)).filter (fun j => i + 1 ≤ j), B ^ (2 * j)) := by
        rw [x3cOnes]
        have heq1 : ∑ j ∈ Finset.range (3 * q), 2 ^ (x3cStride q * j) =
            ∑ j ∈ Finset.range (3 * q), B ^ (2 * j) :=
          Finset.sum_congr rfl fun j _ => hB_sq j
        rw [heq1, ← Finset.sum_filter_add_sum_filter_not (Finset.range (3 * q))
          (fun j => j < i + 1)]
        congr 1
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, not_lt]
      have hdvd2 : B ^ (2 * i + 1) ∣
          ∑ j ∈ (Finset.range (3 * q)).filter (fun j => i + 1 ≤ j), B ^ (2 * j) := by
        refine Finset.dvd_sum fun j hj => ?_
        have hj' : i + 1 ≤ j := (Finset.mem_filter.1 hj).2
        exact pow_dvd_pow B (by omega)
      have hsmall : ∑ j ∈ Finset.range (i + 1), B ^ (2 * j) < B ^ (2 * i + 1) := by
        have hB2 : 2 ≤ B := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ B := Nat.pow_le_pow_right (by omega) (by simp [x3cD])
        have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), B ^ (2 * j) < 2 * B ^ (2 * m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hstep' : 2 * B ^ (2 * m) ≤ B ^ (2 * (m + 1)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, mul_comm (B ^ (2 * m))]
              exact Nat.mul_le_mul_right _ (by nlinarith [pow_two B])
            omega
        calc ∑ j ∈ Finset.range (i + 1), B ^ (2 * j)
            < 2 * B ^ (2 * i) := hgeom i
          _ ≤ B * B ^ (2 * i) := Nat.mul_le_mul_right _ hB2
          _ = B ^ (2 * i + 1) := (pow_succ' B (2 * i)).symm
      obtain ⟨k, hk⟩ := hdvd2
      rw [hdecomp, hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
      exact Finset.single_le_sum (f := fun j => B ^ (2 * j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_self i))
    omega
  -- Union bound: each z ∈ Lstar has (touch z).card ≤ 3, Lstar.card ≤ q, and 3*q ≤ |⋃ touch|
  have htouch_card : ∀ z ∈ Lstar, (touch z).card ≤ 3 ∧
      ((touch z).card = 3 → ∃ t ∈ S,
        z = 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2) ∧
        touch z = {t.1, t.2.1, t.2.2}) := by
    intro z hz
    simp only [touch, x3cTouch]
    split_ifs with h1 h2 h3
    · exact ⟨by simp, fun h => by simp at h⟩
    · refine ⟨by exact (Finset.card_insert_le _ _).trans (by simp), fun h => ?_⟩
      have : ({h2.choose.1, h2.choose.2.1} : Finset ℕ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    · refine ⟨?_, fun _ => ⟨h3.choose, h3.choose_spec.1, h3.choose_spec.2, rfl⟩⟩
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    · exact ⟨by simp, fun h => by simp at h⟩
  have h3q_le : 3 * q ≤ (Lstar.biUnion touch).card := by
    calc 3 * q = (Finset.range (3 * q)).card := (Finset.card_range _).symm
      _ ≤ (Lstar.biUnion touch).card :=
        Finset.card_le_card fun i hi => hcover i (Finset.mem_range.1 hi)
  have hsum_le : ∑ z ∈ Lstar, (touch z).card ≤ 3 * q := by
    calc ∑ z ∈ Lstar, (touch z).card
        ≤ ∑ _z ∈ Lstar, 3 := Finset.sum_le_sum fun z hz => (htouch_card z hz).1
      _ = 3 * Lstar.card := by simp [mul_comm]
      _ ≤ 3 * q := Nat.mul_le_mul_left 3 hLstar_card
  have hbiU_le : (Lstar.biUnion touch).card ≤ ∑ z ∈ Lstar, (touch z).card :=
    Finset.card_biUnion_le
  have hall_three : ∀ z ∈ Lstar, (touch z).card = 3 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z₀, hz₀, hne3⟩ := hnot
    have hlt3 : (touch z₀).card < 3 := lt_of_le_of_ne (htouch_card z₀ hz₀).1 hne3
    have hlt_sum : ∑ z ∈ Lstar, (touch z).card < ∑ _z ∈ Lstar, 3 :=
      Finset.sum_lt_sum (fun z hz => (htouch_card z hz).1) ⟨z₀, hz₀, hlt3⟩
    have h3L : ∑ _z ∈ Lstar, 3 ≤ 3 * q := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 3 hLstar_card
    omega
  have hbiU_eq_sum : (Lstar.biUnion touch).card = ∑ z ∈ Lstar, (touch z).card := by omega
  -- Pairwise disjointness of `touch` on `Lstar` from equality in `card_biUnion_le`
  have hdisj_touch : (Lstar : Set ℕ).PairwiseDisjoint touch := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (touch z₁) (touch z₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hsub_u : Lstar.biUnion touch ⊆
        (touch z₁ ∪ touch z₂) ∪ ((Lstar.erase z₁).erase z₂).biUnion touch := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hy
      by_cases h1 : z = z₁
      · subst h1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hyz)
      by_cases h2 : z = z₂
      · subst h2; exact Finset.mem_union_left _ (Finset.mem_union_right _ hyz)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z,
        Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hz⟩⟩, hyz⟩)
    have hcard_u : (touch z₁ ∪ touch z₂).card < (touch z₁).card + (touch z₂).card := by
      have h1 := Finset.card_union_add_card_inter (touch z₁) (touch z₂)
      have h2 : 0 < (touch z₁ ∩ touch z₂).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hx₁, hx₂⟩⟩
      omega
    have hsum_er : ∑ z ∈ Lstar, (touch z).card =
        (touch z₁).card + (touch z₂).card + ∑ z ∈ (Lstar.erase z₁).erase z₂, (touch z).card := by
      rw [← Finset.add_sum_erase Lstar (fun z => (touch z).card) hz₁,
        ← Finset.add_sum_erase (Lstar.erase z₁) (fun z => (touch z).card)
          (Finset.mem_erase.2 ⟨hne.symm, hz₂⟩)]
      ring
    have hlt_biU : (Lstar.biUnion touch).card < ∑ z ∈ Lstar, (touch z).card := by
      calc (Lstar.biUnion touch).card
          ≤ ((touch z₁ ∪ touch z₂) ∪ ((Lstar.erase z₁).erase z₂).biUnion touch).card :=
            Finset.card_le_card hsub_u
        _ ≤ (touch z₁ ∪ touch z₂).card + (((Lstar.erase z₁).erase z₂).biUnion touch).card :=
            Finset.card_union_le _ _
        _ ≤ (touch z₁ ∪ touch z₂).card + ∑ z ∈ (Lstar.erase z₁).erase z₂, (touch z).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ < (touch z₁).card + (touch z₂).card + ∑ z ∈ (Lstar.erase z₁).erase z₂, (touch z).card :=
            Nat.add_lt_add_right hcard_u _
        _ = ∑ z ∈ Lstar, (touch z).card := hsum_er.symm
    omega
  -- Build the exact cover C ⊆ S from Lstar!
  have hrec : ∀ z ∈ Lstar, ∃ t ∈ S,
      z = 2 ^ (x3cStride q * t.1) + 2 ^ (x3cStride q * t.2.1) + 2 ^ (x3cStride q * t.2.2) ∧
      touch z = {t.1, t.2.1, t.2.2} :=
    fun z hz => (htouch_card z hz).2 (hall_three z hz)
  let pickT (z : ℕ) : ℕ × ℕ × ℕ := if hz : z ∈ Lstar then (hrec z hz).choose else (0, 0, 0)
  let C : Finset (ℕ × ℕ × ℕ) := Lstar.image pickT
  refine ⟨C, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    simp only [pickT, hz, dite_true]
    exact (hrec z hz).choose_spec.1
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 (hcover x hx)
    refine ⟨pickT z, ⟨Finset.mem_image_of_mem _ hz, ?_⟩, ?_⟩
    · have hspec := (hrec z hz).choose_spec
      simp only [pickT, hz, dite_true]
      rw [hspec.2.2] at hxz
      simpa [inT] using hxz
    · rintro t ⟨htC, htIn⟩
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 htC
      have hspec' := (hrec z' hz').choose_spec
      have hxz' : x ∈ touch z' := by
        simp only [pickT, hz', dite_true] at htIn
        rw [hspec'.2.2]; simpa [inT] using htIn
      have heq : z' = z := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj_touch hz' hz hne) hxz' hxz
      rw [heq]

theorem exactCover_iff_acsFeasible {q : ℕ} (hq : 2 ≤ q) {S : List (ℕ × ℕ × ℕ)}
    (hS_lt : ∀ t ∈ S, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 3 * q)
    (hS_nd : (S.map fun t => (t.1, t.2.1)).Nodup) :
    ExactCover q S ↔ AdditionChainSequenceFeasible (x3cToACS q S) :=
  ⟨acsFeasible_of_exactCover hq hS_lt, exactCover_of_acsFeasible hq hS_lt hS_nd⟩


end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Internal
