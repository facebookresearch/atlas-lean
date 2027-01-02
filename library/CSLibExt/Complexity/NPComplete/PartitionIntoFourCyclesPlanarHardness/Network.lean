/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Counter
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.NormNum

/-!
# Contributions of a family of suppliers

A profile gives each destination the number of selected ports arriving there. Profiles add
when the supplier lists are concatenated. In a counting array each destination receives
only the contribution of the site itself, its western neighbor and its northern neighbor.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Network

open Finset

@[expose] public section

variable {α X : Type}

/-- The possible aggregate contributions from an ordered list of independent suppliers. -/
def Gives (p : α → (X → ℕ) → Prop) (l : List α) (t : X → ℕ) : Prop :=
  ∃ g : Fin l.length → X → ℕ, (∀ i, p (l.get i) (g i)) ∧ t = ∑ i, g i

theorem gives_nil (p : α → (X → ℕ) → Prop) (t) : Gives p [] t ↔ t = 0 := by
  constructor
  · rintro ⟨g, _, rfl⟩; simp
  · rintro rfl; exact ⟨0, fun i => Fin.elim0 i, by simp⟩

theorem gives_cons (p : α → (X → ℕ) → Prop) (a : α) (l : List α) (t) :
    Gives p (a :: l) t ↔ ∃ u v, p a u ∧ Gives p l v ∧ t = u + v := by
  constructor
  · rintro ⟨g, h, rfl⟩
    refine ⟨g 0, _, h 0, ⟨fun i : Fin l.length => g i.succ, fun i => h i.succ, rfl⟩, ?_⟩
    exact Fin.sum_univ_succ g
  · rintro ⟨u, v, hu, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cases u g, ?_, ?_⟩
    · intro i; cases i using Fin.cases
      · exact hu
      · simpa using hg _
    · change u + ∑ i, g i = ∑ i : Fin (l.length + 1), Fin.cases u g i
      rw [Fin.sum_univ_succ]; simp

theorem gives_append (p : α → (X → ℕ) → Prop) (l r : List α) (t) :
    Gives p (l ++ r) t ↔ ∃ u v, Gives p l u ∧ Gives p r v ∧ t = u + v := by
  induction l generalizing t with
  | nil => simp [gives_nil]
  | cons a l ih =>
    rw [List.cons_append, gives_cons]
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := (ih v).mp hv
      exact ⟨_, y, (gives_cons _ _ _ _).mpr ⟨u, x, hu, hx, rfl⟩, hy, (add_assoc _ _ _).symm⟩
    · rintro ⟨u, v, hu, hv, rfl⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := (gives_cons _ _ _ _).mp hu
      exact ⟨x, _, hx, (ih _).mpr ⟨y, v, hy, hv, rfl⟩, add_assoc _ _ _⟩

/-- A rectangular list of blocks can be treated one block at a time. -/
theorem gives_range (p : α → (X → ℕ) → Prop) (n : ℕ) (l : ℕ → List α) (t) :
    Gives p ((List.range n).flatMap l) t ↔
      ∃ g : ℕ → X → ℕ, (∀ i < n, Gives p (l i) (g i)) ∧ t = ∑ i ∈ range n, g i := by
  induction n generalizing t with
  | zero => simp [gives_nil]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, gives_append]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih x).mp hx
      refine ⟨Function.update g n y, ?_, ?_⟩
      · intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact hg i h
        · simp [hy]
      · rw [sum_range_succ, Function.update_self]
        congr 1
        exact sum_congr rfl fun i hi => (Function.update_of_ne (mem_range.mp hi).ne _ _).symm
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, g n, (ih _).mpr ⟨g, fun i hi => hg i (by omega), rfl⟩,
        hg _ (by omega), sum_range_succ _ _⟩

/-- A single unit at the specified point. -/
def pulse [DecidableEq X] (p x : X) : ℕ := if p = x then 1 else 0

/-- Destinations in the counter use column first, then row. The output demands are at
column 20. The last row cannot send south. -/
def AtSite [DecidableEq X] (q : ℕ → ℕ → X) (j r : ℕ) (g : X → ℕ) : Prop :=
  g = pulse (q j r) ∨ g = pulse (q (j + 1) r) ∨ r < 7 ∧ g = pulse (q j (r + 1))

variable [DecidableEq X]

/-- A rectangular array chooses one target for each of its 160 units. -/
def ArrayFlow (q : ℕ → ℕ → X) (g : X → ℕ) : Prop :=
  ∃ s : ℕ → ℕ → X → ℕ, (∀ j < 20, ∀ r < 8, AtSite q j r (s j r)) ∧
    g = ∑ j ∈ range 20, ∑ r ∈ range 8, s j r

theorem arrayFlow_iff (p : α → (X → ℕ) → Prop) (q : ℕ → ℕ → X) (s : ℕ → ℕ → α)
    (h : ∀ j < 20, ∀ r < 8, ∀ g, p (s j r) g ↔ AtSite q j r g) (t : X → ℕ) :
    Gives p ((List.range 20).flatMap fun j => (List.range 8).map (s j)) t ↔ ArrayFlow q t := by
  rw [gives_range]
  have row (j) (hj : j < 20) (v) : Gives p ((List.range 8).map (s j)) v ↔
      ∃ w : ℕ → X → ℕ, (∀ r < 8, AtSite q j r (w r)) ∧ v = ∑ r ∈ range 8, w r := by
    rw [List.map_eq_flatMap, gives_range]
    refine exists_congr fun g => and_congr_left (fun _ => forall_congr' fun i =>
      forall_congr' fun hi => ?_)
    rw [gives_cons, ← h j hj i hi]
    constructor
    · rintro ⟨u, v, hu, hv, he⟩
      rw [he, (gives_nil _ _).mp hv, add_zero]; exact hu
    · exact fun hu => ⟨_, 0, hu, (gives_nil _ _).mpr rfl, (add_zero _).symm⟩
  constructor
  · rintro ⟨g, hg, rfl⟩
    have aux j : ∃ w : ℕ → X → ℕ, j < 20 →
        (∀ r < 8, AtSite q j r (w r)) ∧ g j = ∑ r ∈ range 8, w r := by
      by_cases hj : j < 20
      · obtain ⟨w, hw⟩ := (row j hj _).mp (hg j hj)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨0, fun hl => (hj hl).elim⟩
    choose w hw using aux
    exact ⟨w, fun j hj => (hw j hj).1, sum_congr rfl fun j hj => (hw j (mem_range.mp hj)).2⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j => ∑ r ∈ range 8, w j r,
      fun j hj => (row j hj _).mpr ⟨w j, hw j hj, rfl⟩, rfl⟩

variable (q : ℕ → ℕ → X)

/-- The coordinates of the twenty columns and the eight exit sites. -/
def Region (p : X) := ∃ j < 21, ∃ r < 8, q j r = p

private def release (e d : ℕ → ℕ → Bool) (j r : ℕ) (p : X) :=
  (if q j r = p then 1 - (e r j).toNat - (d r j).toNat else 0) +
    (if q (j + 1) r = p then (e r j).toNat else 0) +
    (if q j (r + 1) = p then (d r j).toNat else 0)

private def Valid (e d : ℕ → ℕ → Bool) : Prop :=
  (∀ j < 20, d 7 j = false) ∧ ∀ r < 8, ∀ j < 20, (e r j).toNat + (d r j).toNat ≤ 1

private def load (e d : ℕ → ℕ → Bool) :=
  ∑ j ∈ range 20, ∑ r ∈ range 8, release q e d j r

private theorem array_iff (g : X → ℕ) : ArrayFlow q g ↔
    ∃ e d, Valid e d ∧ g = load q e d := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    have aux (r j : ℕ) : ∃ a b : Bool, r < 8 → j < 20 →
        (r = 7 → b = false) ∧ a.toNat + b.toNat ≤ 1 ∧
          s j r = release q (fun _ _ => a) (fun _ _ => b) j r := by
      by_cases h : r < 8 ∧ j < 20
      · rcases hs j h.2 r h.1 with he | he | ⟨h₇, he⟩
        · refine ⟨false, false, fun _ _ => ⟨fun _ => rfl, by decide, ?_⟩⟩
          funext p; simp [he, pulse, release]
        · refine ⟨true, false, fun _ _ => ⟨fun _ => rfl, by decide, ?_⟩⟩
          funext p; simp [he, pulse, release]
        · refine ⟨false, true, fun _ _ => ⟨fun eq => by omega, by decide, ?_⟩⟩
          funext p; simp [he, pulse, release]
      exact ⟨false, false, fun hr hj => (h ⟨hr, hj⟩).elim⟩
    choose e d he using aux
    refine ⟨e, d, ⟨fun j hj => (he 7 j (by decide) hj).1 rfl,
      fun r hr j hj => (he r j hr hj).2.1⟩, ?_⟩
    refine sum_congr rfl fun j hj => sum_congr rfl fun r hr => ?_
    exact (he r j (mem_range.mp hr) (mem_range.mp hj)).2.2
  · rintro ⟨e, d, ⟨h₇, hb⟩, rfl⟩
    refine ⟨release q e d, ?_, rfl⟩
    intro j hj r hr
    have h := hb r hr j hj
    cases he : e r j <;> cases hd : d r j
    · left; funext p; simp [release, he, hd, pulse]
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · by_contra! h'
        rw [show r = 7 by omega, h₇ _ hj] at hd; contradiction
      · funext p; simp [release, he, hd, pulse]
    · right; left; funext p; simp [release, he, hd, pulse]
    · simp [he, hd] at h

/-- Outside the array every supplier contributes zero. -/
theorem off_array {g : X → ℕ} (h : ArrayFlow q g) {x : X} (hx : ¬Region q x) : g x = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Finset.sum_apply]
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro r hr
  rw [mem_range] at hj hr
  have no (a b) (ha : a < 21) (hb : b < 8) : q a b ≠ x := fun he => hx ⟨a, ha, b, hb, he⟩
  rcases hs j hj r hr with h | h | ⟨h₇, h⟩
  · simp [h, pulse, no j r (by omega) hr]
  · simp [h, pulse, no (j + 1) r (by omega) hr]
  · simp [h, pulse, no j (r + 1) (by omega) (by omega)]

private theorem select_sum (w : ℕ → ℕ → ℕ) (u v : ℕ) :
    (∑ j ∈ range 20, ∑ r ∈ range 8, if j = u ∧ r = v then w j r else 0) =
      if u < 20 ∧ v < 8 then w u v else 0 := by
  by_cases hu : u < 20
  · rw [sum_eq_single_of_mem u (mem_range.mpr hu)]
    · by_cases hv : v < 8
      · rw [sum_eq_single_of_mem v (mem_range.mpr hv)]
        · simp [hu, hv]
        · intro b _ h; simp [h]
      · simp only [hu, hv, and_false, ↓reduceIte]
        exact sum_eq_zero fun r hr => by simp [show r ≠ v by have := mem_range.mp hr; omega]
    · intro j _ h; simp [h]
  · simp only [hu, false_and, ↓reduceIte]
    exact sum_eq_zero fun j hj => by simp [show j ≠ u by have := mem_range.mp hj; omega]

private theorem load_at (hi : ∀ j < 21, ∀ r < 8, ∀ k < 21, ∀ i < 8, q j r = q k i → j = k ∧ r = i)
    {e d : ℕ → ℕ → Bool} (h : Valid e d) (k i : ℕ) (hk : k < 21) (hi' : i < 8) :
    load q e d (q k i) =
      (if k < 20 then 1 - (e i k).toNat - (d i k).toNat else 0) +
      (if k = 0 then 0 else (e i (k - 1)).toNat) +
      (if i = 0 ∨ k = 20 then 0 else (d (i - 1) k).toNat) := by
  have key (j r) (hj : j < 21) (hr : r < 8) : q j r = q k i ↔ j = k ∧ r = i :=
    ⟨hi _ hj _ hr _ hk _ hi', fun ⟨e, f⟩ => by rw [e, f]⟩
  let hold := fun j r => 1 - (e r j).toNat - (d r j).toNat
  let row := fun j r => (e r j).toNat
  let col := fun j r => (d r j).toNat
  have step (j : ℕ) (hj : j < 20) (r : ℕ) (hr : r < 8) :
      release q e d j r (q k i) =
        (if j = k ∧ r = i then hold j r else 0) +
        (if j = (if k = 0 then 20 else k - 1) ∧ r = i then row j r else 0) +
        (if j = k ∧ r = (if i = 0 then 8 else i - 1) then col j r else 0) := by
    unfold release
    simp only [key j r (by omega) hr, key (j + 1) r (by omega) hr]
    have he : j + 1 = k ↔ j = (if k = 0 then 20 else k - 1) := by split <;> omega
    simp only [he]
    by_cases h₇ : r = 7
    · subst r
      have hne : 7 ≠ (if i = 0 then 8 else i - 1) := by split <;> omega
      simp [hne, h.1 _ hj, hold, row]
    have hd : r + 1 = i ↔ r = (if i = 0 then 8 else i - 1) := by split <;> omega
    simp only [key j (r + 1) (by omega) (by omega), hd]
    rfl
  unfold load
  simp only [Finset.sum_apply]
  rw [sum_congr rfl (fun j hj => sum_congr rfl (fun r hr =>
    step j (mem_range.mp hj) r (mem_range.mp hr)))]
  simp only [sum_add_distrib, select_sum]
  unfold hold row col
  split_ifs <;> omega

/-- Input terminals lie above the first row. The extra column receives no input. -/
def incoming (a : Fin 20 → Bool) (k i : ℕ) :=
  if hk : k < 20 then if i = 0 then (a ⟨k, hk⟩).toNat else 0 else 0

/-- For 168 distinct destinations in the 21 by 8 rectangle, a choice covering each exactly
once, including the external contribution, exists iff exactly eight inputs are active. -/
theorem array_cover (hi : ∀ j < 21, ∀ r < 8, ∀ k < 21, ∀ i < 8, q j r = q k i → j = k ∧ r = i)
    (a : Fin 20 → Bool) :
    (∃ g, ArrayFlow q g ∧ ∀ j < 21, ∀ r < 8, g (q j r) + incoming a j r = 1) ↔
      ∑ j, (a j).toNat = 8 := by
  have eq {e d : ℕ → ℕ → Bool} (h : Valid e d) (r : ℕ) (hr : r < 8) (j : Fin 20) :
      load q e d (q j.val r) + incoming a j.val r = 1 ↔
      (if r = 0 then a j else d (r - 1) j).toNat +
        (if j.val = 0 then 0 else (e r (j.val - 1)).toNat) =
          (e r j).toNat + (d r j).toNat := by
    rw [load_at q hi h _ _ (by omega) hr]
    have hb := h.2 r hr _ j.isLt
    simp only [incoming, j.isLt, ↓reduceDIte, show j.val ≠ 20 by omega, or_false, Fin.eta]
    split_ifs <;> omega
  have right {e d : ℕ → ℕ → Bool} (h : Valid e d) (r : ℕ) (hr : r < 8) :
      load q e d (q 20 r) + incoming a 20 r = 1 ↔ e r 19 = true := by
    rw [load_at q hi h _ _ (by decide) hr]
    norm_num [incoming]
  rw [← PartitionIntoFourCyclesPlanar.Array.routes_iff]
  constructor
  · rintro ⟨g, hg, hs⟩
    obtain ⟨e, d, hv, rfl⟩ := (array_iff q g).mp hg
    exact ⟨e, d, fun r hr => (right hv r hr).mp (hs _ (by decide) _ hr), hv.1,
      fun r hr j => ⟨(eq hv r hr j).mp (hs _ (by omega) _ hr), hv.2 r hr _ j.isLt⟩⟩
  · rintro ⟨e, d, hr, hd, he⟩
    have hv : Valid e d := ⟨hd, fun i hi j hj => (he i hi ⟨j, hj⟩).2⟩
    refine ⟨_, (array_iff q _).mpr ⟨e, d, hv, rfl⟩, ?_⟩
    intro j hj i hi
    by_cases h : j = 20
    · subst j; exact (right hv i hi).mpr (hr i hi)
    · exact (eq hv i hi ⟨j, by omega⟩).mpr (he _ hi _).1

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Network
