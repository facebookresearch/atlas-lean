/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Tests
import Mathlib.Data.List.Nodup

/-!
# Bridges with labeled edges

A slot is an edge name even if another slot reaches the same neighbor. After deleting an edge,
reachability gives a cut if it was a bridge. Otherwise a simple return path gives a witness for
the union bound, even in the cases of a loop and two parallel edges.
-/

@[expose] public section

namespace MathlibExt.Dynamics.BernoulliFactor

open Finset

variable {G : Type} [Group G] {l : ℕ}

/-- A slot and a direction of traversal. -/
abbrev Arc (l : ℕ) := Bool × (Fin l → Fin 2)

/-- Translate an edge by translating its origin. -/
def move (g : G) (e : Edge G l) : Edge G l := (g * e.1, e.2)

variable (w : (Fin l → Fin 2) → G)

/-- The displacement of a traversal. -/
def step (a : Arc l) : G := if a.1 then w a.2 else (w a.2)⁻¹

/-- A step backwards uses the label at the vertex it reaches. -/
def label (g : G) (a : Arc l) : Edge G l := (if a.1 then g else g * step w a, a.2)

/-- Successive vertices, including both endpoints. -/
def visits (g : G) : List (Arc l) → List G
  | [] => [g]
  | a :: p => g :: visits (g * step w a) p

/-- Successive edge names in a walk. -/
def labels (g : G) : List (Arc l) → List (Edge G l)
  | [] => []
  | a :: p => label w g a :: labels (g * step w a) p

/-- Reachability by a simple path of available traversals. -/
def joins (E : Set (Edge G l)) (g h : G) : Prop :=
  ∃ p : List (Arc l), g * (p.map (step w)).prod = h ∧ (visits w g p).Nodup ∧
    ∀ e ∈ labels w g p, e ∈ E

/-- Keep precisely those available labels whose deletion separates their endpoints. -/
def bridge (E : Set (Edge G l)) (e : Edge G l) : Prop :=
  e ∈ E ∧ ¬ joins w (E \ {e}) (e.1 * w e.2) e.1

private lemma first_visit (g : G) (p : List (Arc l)) : g ∈ visits w g p := by
  cases p <;> simp [visits]

private lemma suffix {E : Set (Edge G l)} {x g h : G} {p : List (Arc l)}
    (hp : g * (p.map (step w)).prod = h) (hn : (visits w g p).Nodup)
    (he : ∀ e ∈ labels w g p, e ∈ E) (hx : x ∈ visits w g p) : joins w E x h := by
  induction p generalizing g with
  | nil =>
    have : x = g := by simpa [visits] using hx
    exact this.symm ▸ (show joins w E g h from ⟨[], hp, hn, he⟩)
  | cons a p ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a :: p, hp, hn, he⟩
    · exact ih (g := g * step w a) (by simpa [mul_assoc] using hp)
        (List.nodup_cons.mp hn).2 (fun e h => he e (List.mem_cons_of_mem _ h)) hx

private lemma extend_path {E : Set (Edge G l)} (g h : G) (a : Arc l)
    (ha : label w g a ∈ E) (hp : joins w E (g * step w a) h) : joins w E g h := by
  obtain ⟨p, he, hn, hf⟩ := hp
  by_cases hm : g ∈ visits w (g * step w a) p
  · exact suffix w he hn hf hm
  refine ⟨a :: p, by simpa [mul_assoc] using he, List.nodup_cons.mpr ⟨hm, hn⟩, fun e he' => ?_⟩
  exact (List.mem_cons.mp he').elim (fun h => h.symm ▸ ha) (hf e)

open Classical in
lemma bridge_cut {E : Set (Edge G l)} {e : Edge G l} (he : bridge w E e) :
    ∃ f : G → Fin 2, ∀ a ∈ E, f a.1 + f (a.1 * w a.2) = if a = e then 1 else 0 := by
  classical
  let P (g : G) := joins w (E \ {e}) g e.1
  refine ⟨fun g => if P g then 1 else 0, fun a ha => ?_⟩
  by_cases h : a = e
  · subst a
    have hp : P e.1 := ⟨[], by simp, by simp [visits], by simp [labels]⟩
    simp [hp, show ¬ P (e.1 * w e.2) from he.2]
  have h' : a ∈ E \ {e} := ⟨ha, h⟩
  have hiff : P a.1 ↔ P (a.1 * w a.2) := by
    constructor
    · intro hp
      apply extend_path w _ _ (false, a.2) (by simpa [label, step] using h')
      simpa [step] using hp
    · exact extend_path w _ _ (true, a.2) (by simpa [label] using h')
  simp only [hiff, bit_twice, h, ↓reduceIte]

private lemma visits_move (g h : G) (p : List (Arc l)) :
    visits w (g * h) p = (visits w h p).map (g * ·) := by
  induction p generalizing h with
  | nil => rfl
  | cons a p ih => simp [visits, mul_assoc, ih]

private lemma labels_move (g h : G) (p : List (Arc l)) :
    labels w (g * h) p = (labels w h p).map (move g) := by
  induction p generalizing h with
  | nil => rfl
  | cons a p ih =>
    simp only [labels, List.map_cons, mul_assoc, ih]
    congr 1
    simp [label, move, mul_ite, mul_assoc]

lemma bridge_move (g : G) {E F : Set (Edge G l)} (he : ∀ a, a ∈ E ↔ move g a ∈ F)
    (a : Edge G l) : bridge w E a ↔ bridge w F (move g a) := by
  have hinj : Function.Injective (move (l := l) g) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simpa [move] using h
  simp only [bridge, move, mul_assoc]
  apply and_congr (he a)
  apply not_congr
  unfold joins
  apply exists_congr
  intro p
  rw [visits_move w g, labels_move w g, List.nodup_map_iff (mul_right_injective g),
    List.forall_mem_map]
  have hd (e : Edge G l) : e ∈ E \ {a} ↔ move g e ∈ F \ {move g a} := by
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, he, hinj.eq_iff]
  change _ ↔ _ ∧ _ ∧ ∀ e ∈ labels w (a.1 * w a.2) p, move g e ∈ F \ {move g a}
  simp only [← hd, mul_assoc, mul_right_inj]

private lemma endpoints {e : Edge G l} {g : G} {p : List (Arc l)} (h : e ∈ labels w g p) :
    e.1 ∈ visits w g p ∧ e.1 * w e.2 ∈ visits w g p := by
  induction p generalizing g with
  | nil => simp [labels] at h
  | cons a p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · cases a with
      | mk b i => cases b <;> simp [label, step, visits, first_visit]
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private lemma labels_nodup {g : G} {p : List (Arc l)} (h : (visits w g p).Nodup) :
    (labels w g p).Nodup := by
  induction p generalizing g with
  | nil => exact .nil
  | cons a p ih =>
    obtain ⟨hg, hn⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => hg ?_, ih hn⟩
    have he := endpoints w hm
    cases a with
    | mk b i => cases b <;> simp [label, step] at he ⊢ <;> tauto

private lemma len (g : G) (p : List (Arc l)) : (labels w g p).length = p.length := by
  induction p generalizing g <;> simp_all [labels]

open Classical in
private lemma incidence (a g : G) (p : List (Arc l)) :
    ((labels w g p).map (fun e => if e.1 = a then 1 else 0)).sum +
        (if g = a then 1 else 0) + (if g * (p.map (step w)).prod = a then 1 else 0) ≤
      2 * (visits w g p).count a := by
  induction p generalizing g with
  | nil => by_cases hg : g = a <;> simp [labels, visits, hg, eq_comm]
  | cons b p ih =>
    have hh := ih (g * step w b)
    have hs : (label w g b).1 = g ∨ (label w g b).1 = g * step w b := by
      simp only [label]; split <;> simp
    simp only [labels, List.map_cons, List.sum_cons, List.prod_cons, ← mul_assoc, visits,
      List.count_cons, beq_iff_eq]
    rcases hs with h | h <;> rw [h] <;> split_ifs at * <;> omega

omit [Group G] in
open Classical in
private lemma two_of_count (F : Finset (Edge G l))
    (h : ∀ g, (∑ e ∈ F, if e.1 = g then 1 else 0 : ℕ) ≤ 2) : TwoPerSite F := by
  intro e he a ha b hb hae hbe hag hbg
  by_contra hne
  have hsub : ({a, b, e} : Finset (Edge G l)) ⊆ F := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun c => if c.1 = e.1 then (1 : ℕ) else 0) (fun _ _ _ => Nat.zero_le _)).trans (h e.1)
  rw [sum_insert (by simp [hne, hae]), sum_insert (by simp [hbe]), sum_singleton] at hle
  simp [hag, hbg] at hle

open Classical in
/-- A discarded edge at the origin is charged to a signed return word, starting with that edge.
The support still consists of edge names, so a pair of parallel edges costs two tests. -/
lemma lost_word {E : Set (Edge G l)} {i : Fin l → Fin 2} (hi : (1, i) ∈ E)
    (hlost : ¬ bridge w E (1, i)) :
    ∃ n : ℕ, ∃ p : Fin (n + 1) → Arc l,
      (p 0).2 = i ∧ (List.ofFn fun j => step w (p j)).prod = 1 ∧
      let F := (labels w 1 (List.ofFn p)).toFinset
      F.card = n + 1 ∧ TwoPerSite F ∧ ∀ e ∈ F, e ∈ E := by
  have hj : joins w (E \ {(1, i)}) (w i) 1 := by
    by_contra h
    exact hlost ⟨hi, by simpa using h⟩
  obtain ⟨q, hq, hn, hv⟩ := hj
  let p := (true, i) :: q
  refine ⟨q.length, p.get, rfl, ?_, ?_⟩
  · change (List.ofFn (step w ∘ p.get)).prod = 1
    rw [← List.map_ofFn, List.ofFn_get]
    simpa [p, step] using hq
  have hn' : (labels w 1 p).Nodup := by
    have he : (1, i) ∉ labels w (w i) q := fun h => (hv _ h).2 rfl
    simpa [p, labels, label, step] using (List.nodup_cons.mpr ⟨he, labels_nodup w hn⟩)
  simp only [List.ofFn_get]
  refine ⟨by rw [List.toFinset_card_of_nodup hn', len]; rfl, two_of_count _ ?_, ?_⟩
  · intro g
    rw [List.sum_toFinset _ hn']
    have hb := incidence w g (w i) q
    rw [hq] at hb
    have hc := List.nodup_iff_count_le_one.mp hn g
    simp only [p, labels, label, step, one_mul, List.map_cons, List.sum_cons, ↓reduceIte]
    omega
  · intro e he
    have hm := List.mem_toFinset.mp he
    simp only [p, labels, label, step, one_mul, List.mem_cons, ↓reduceIte] at hm
    exact hm.elim (fun h => h.symm ▸ hi) (fun h => (hv e h).1)

lemma measurable_bridge {Ω : Type} [MeasurableSpace Ω] [Countable G]
    {E : Ω → Set (Edge G l)} (hm : ∀ e, MeasurableSet {x | e ∈ E x}) (e : Edge G l) :
    MeasurableSet {x | bridge w (E x) e} := by
  classical
  change MeasurableSet ({x | e ∈ E x} ∩ {x | joins w (E x \ {e}) (e.1 * w e.2) e.1}ᶜ)
  refine (hm e).inter (MeasurableSet.compl ?_)
  simp only [joins, ← Set.iUnion_ofPred]
  refine MeasurableSet.iUnion fun p => ?_
  by_cases hp : e.1 * w e.2 * (p.map (step w)).prod = e.1 ∧ (visits w (e.1 * w e.2) p).Nodup
  · simp only [hp.1, hp.2, true_and, ← Set.iInter_ofPred]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => ?_
    by_cases ha : a = e
    · simp [ha]
    · simpa [ha] using hm a
  · simp only [← and_assoc, hp, false_and, Set.ofPred_false, MeasurableSet.empty]

end MathlibExt.Dynamics.BernoulliFactor
