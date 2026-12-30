/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Distinct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Edges of a tour

An ordering of the board gives a directed cycle with one arc entering and leaving
each point, and an arc crossing every proper nonempty cut in each direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

abbrev Arc := Pt × Pt

structure Circuit (n m : ℕ) (g : Grid) where
  edges : Finset Arc
  points : ∀ e ∈ edges, e.1 ∈ board n m g ∧ e.2 ∈ board n m g
  out : ∀ p ∈ board n m g, ∃! q, (p, q) ∈ edges
  inn : ∀ p ∈ board n m g, ∃! q, (q, p) ∈ edges
  exits : ∀ P : Pt → Prop, ∀ p ∈ board n m g, P p → ∀ q ∈ board n m g, ¬P q →
    ∃ e ∈ edges, P e.1 ∧ ¬P e.2
  size : edges.card = (board n m g).length
  bound : (∑ e ∈ edges, price e) ≤ 6 * (board n m g).length + 2 * ((2 * n + 3) * m)

private theorem propagate (P : Pt → Prop) (p q : Pt) (l : List Pt)
    (h : ∀ e ∈ (p :: l).zip (l ++ [q]), P e.1 → P e.2) :
    (P p → ∀ x ∈ p :: l, P x) ∧ (∀ x ∈ p :: l, P x → P q) := by
  induction l generalizing p with
  | nil =>
    have h' : P p → P q := h (p, q) (by simp)
    simpa using h'
  | cons u t ih =>
    have h' : P p → P u := h (p, u) (by simp)
    obtain ⟨a, b⟩ := ih u (fun e he => h _ (List.mem_cons_of_mem _ he))
    constructor
    · rintro hp x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact a (h' hp) _ hx
    · intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact b u (by simp) (h' hx')
      · exact b x hx hx'

private theorem directed_exit (l : List Pt) (P : Pt → Prop) {p q : Pt}
    (hp : p ∈ l) (hp' : P p) (hq : q ∈ l) (hq' : ¬ P q) : ∃ e ∈ arcs l, P e.1 ∧ ¬P e.2 := by
  cases l with
  | nil => simp at hp
  | cons a l =>
    by_contra! h
    obtain ⟨x, y⟩ := propagate P a a l h
    exact hq' (x (y p hp hp') q hq)

private theorem unique_arc {l : List Arc} {f : Arc → Pt} {ps : List Pt}
    (hp : (l.map f).Perm ps) (hn : ps.Nodup) (p : Pt) (h : p ∈ ps) :
    ∃! e, e ∈ l ∧ f e = p := by
  obtain ⟨e, he, hf⟩ := List.mem_map.mp (hp.mem_iff.mpr h)
  exact ⟨e, ⟨he, hf⟩, fun u hu => List.inj_on_of_nodup_map (hp.nodup_iff.mpr hn) hu.1 he
    (hu.2.trans hf.symm)⟩

theorem circuit_of_feasible {n m : ℕ} {g : Grid}
    (hf : GeometricTravelingSalesmanFeasible (instanceOf n m g)) : Nonempty (Circuit n m g) := by
  obtain ⟨t, ht, hc⟩ := hf
  let ps := board n m g
  let l := decodeTour ps t
  have ht' : t.Perm (List.range ps.length) := by simpa [instanceOf, ps] using ht
  have hl : l.Perm ps := decode_perm ht'
  have hn : ps.Nodup := board_nodup _ _ _
  have h₁ : ((arcs l).map Prod.fst).Perm ps := by rw [arcs_src]; exact hl
  have h₂ := (arcs_dst l).trans hl
  have hd := List.Nodup.of_map Prod.fst (h₁.nodup_iff.mpr hn)
  refine ⟨⟨(arcs l).toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    have he' := List.mem_toFinset.mp he
    exact ⟨h₁.mem_iff.mp (List.mem_map_of_mem he'), h₂.mem_iff.mp (List.mem_map_of_mem he')⟩
  · intro p hp
    obtain ⟨⟨x, y⟩, ⟨he, rfl⟩, hu⟩ := unique_arc h₁ hn p hp
    exact ⟨y, List.mem_toFinset.mpr he, fun z hz =>
      congrArg Prod.snd (hu (_, z) ⟨List.mem_toFinset.mp hz, rfl⟩)⟩
  · intro p hp
    obtain ⟨⟨x, y⟩, ⟨he, rfl⟩, hu⟩ := unique_arc h₂ hn p hp
    exact ⟨x, List.mem_toFinset.mpr he, fun z hz =>
      congrArg Prod.fst (hu (z, _) ⟨List.mem_toFinset.mp hz, rfl⟩)⟩
  · intro P p hp hp' q hq hq'
    simpa using directed_exit l P (hl.mem_iff.mpr hp) hp' (hl.mem_iff.mpr hq) hq'
  · rw [List.toFinset_card_of_nodup hd, arcs_length]; exact hl.length_eq
  · rw [List.sum_toFinset price hd, ← tour_cost _ _ ht']; exact hc

namespace Circuit

variable {n m : ℕ} {g : Grid} (C : Circuit n m g)

def Adj (p q : Pt) : Prop := (p, q) ∈ C.edges ∨ (q, p) ∈ C.edges

theorem symm {p q : Pt} (h : C.Adj p q) : C.Adj q p := h.symm

theorem mem {p q : Pt} (h : C.Adj p q) : p ∈ board n m g ∧ q ∈ board n m g := by
  rcases h with h | h
  · exact C.points _ h
  · exact (C.points _ h).symm

theorem no_pair {p q : Pt} (hp : (p, q) ∈ C.edges) (hq : (q, p) ∈ C.edges) : False := by
  have hout {u v w : Pt} (hu : (u, v) ∈ C.edges) (hw : (u, w) ∈ C.edges) : v = w :=
    (C.out u (C.points _ hu).1).unique hu hw
  have hw : ∃ z ∈ board n m g, z ≠ p ∧ z ≠ q := by
    have a : (18, 35) ∈ board n m g := by simp [board, frame, closure]
    have b : (12, 35) ∈ board n m g := by simp [board, frame, closure]
    have c : (6, 35) ∈ board n m g := by simp [board, frame, closure]
    by_cases h : (18, 35) = p ∨ (18, 35) = q
    · by_cases h' : (12, 35) = p ∨ (12, 35) = q
      · refine ⟨_, c, ?_⟩
        rcases h with rfl | rfl <;> rcases h' with e | e
        · contradiction
        · rw [← e]; decide
        · rw [← e]; decide
        · contradiction
      · exact ⟨_, b, not_or.mp h'⟩
    · exact ⟨_, a, not_or.mp h⟩
  obtain ⟨z, hz, hne⟩ := hw
  obtain ⟨⟨u,v⟩, he, hh, hh'⟩ := C.exits (fun x => x = p ∨ x = q) p (C.points _ hp).1
    (Or.inl rfl) z hz (not_or.mpr hne)
  change u = p ∨ u = q at hh
  rcases hh with rfl | rfl
  · exact hh' (Or.inr (hout he hp))
  · exact hh' (Or.inl (hout he hq))

theorem ne {p q : Pt} (h : C.Adj p q) : p ≠ q := by
  rintro rfl
  exact C.no_pair (h.elim id id) (h.elim id id)

theorem degree (p : Pt) (hp : p ∈ board n m g) :
    ∃ u v, u ≠ v ∧ ∀ x, C.Adj p x ↔ x = u ∨ x = v := by
  obtain ⟨u, hu, hu'⟩ := C.out p hp
  obtain ⟨v, hv, hv'⟩ := C.inn p hp
  refine ⟨u, v, by rintro rfl; exact C.no_pair hu hv, fun x => ⟨Or.imp (hu' x) (hv' x), ?_⟩⟩
  rintro (rfl | rfl)
  · exact Or.inl hu
  · exact Or.inr hv

end Circuit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
