/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Routing triples through a rectangular array of switches

Each triple has three consecutive input columns. A column has one destination row. A crossing
passes the column and row signals through, whereas at its destination a column feeds its signal
into the row. Each row must produce one output and each column must end empty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing

open ExactCoverBy3Sets

/-- The input: an instance of EXACT COVER BY 3-SETS. -/
abbrev Input := ExactCoverBy3SetsInstance

/-- The number of rows, one for each element of the universe. -/
def rows (x : Input) := 3 * x.1

/-- The number of columns, three for each listed triple. -/
def cols (x : Input) := 3 * x.2.length

/-- The destination row of column `j`: entry `j % 3` of triple `j / 3`, or `0` if missing. -/
def dest (x : Input) (j : ℕ) := (x.2.getD (j / 3) []).getD (j % 3) 0

private def Selects (x : Input) (sel : ℕ → Prop) : Prop :=
  ∀ i < rows x, ∃! j, j < cols x ∧ sel (j / 3) ∧ dest x j = i

/-- The rule of a switch on bits: a turn gives `e = w + s`, `n = 0`; otherwise `e = w`, `n = s`. -/
def Tile (turn : Prop) (w s e n : ℕ) : Prop :=
  w ≤ 1 ∧ s ≤ 1 ∧ e ≤ 1 ∧ n ≤ 1 ∧
    (turn → n = 0 ∧ e = w + s) ∧ (¬turn → n = s ∧ e = w)

open Classical in
/-- Some choice of triples can be routed so that every row outputs one and all columns end empty. -/
def Routed (x : Input) : Prop :=
  ∃ (sel : ℕ → Prop) (h v : ℕ → ℕ → ℕ),
    (∀ j < cols x, v 0 j = (if sel (j / 3) then 1 else 0) ∧ v (rows x) j = 0) ∧
    (∀ i < rows x, h i 0 = 0 ∧ h i (cols x) = 1) ∧
    ∀ i < rows x, ∀ j < cols x,
      Tile (dest x j = i) (h i j) (v i j) (h i (j+1)) (v (i+1) j)

variable {x : Input}

/-- The triple number `j / 3` of a column `j` is less than the number of triples. -/
theorem index_lt {j : ℕ} (hj : j < cols x) : j / 3 < x.2.length := by
  unfold cols at hj
  omega

private theorem dest_get (wf : WellFormed x) {j : ℕ} (hj : j < cols x) :
    dest x j = (x.2[j / 3]'(index_lt hj))[j % 3]'(by
      rw [(wf _ (List.getElem_mem (index_lt hj))).1]; omega) := by
  unfold dest
  rw [List.getD_eq_getElem _ _ (index_lt hj), List.getD_eq_getElem _ _ (by
    rw [(wf _ (List.getElem_mem (index_lt hj))).1]; omega)]

private theorem dest_mem (wf : WellFormed x) {j : ℕ} (hj : j < cols x) :
    dest x j ∈ x.2[j / 3]'(index_lt hj) := by
  rw [dest_get wf hj]
  exact List.getElem_mem _

private theorem dest_lt (wf : WellFormed x) {j : ℕ} (hj : j < cols x) : dest x j < rows x :=
  (wf _ (List.getElem_mem (index_lt hj))).2.2 _ (dest_mem wf hj)

private theorem dest_exists (wf : WellFormed x) {g i : ℕ} (hg : g < x.2.length)
    (hi : i ∈ x.2[g]) : ∃ j < cols x, j / 3 = g ∧ dest x j = i := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hi
  have h := (wf _ (List.getElem_mem hg)).1
  have hj : 3 * g + r < cols x := by unfold cols; omega
  have hq : (3 * g + r) / 3 = g := by omega
  have hm : (3 * g + r) % 3 = r := by omega
  refine ⟨_, hj, hq, ?_⟩
  simp only [dest, hq, hm, List.getD_eq_getElem _ _ hg, List.getD_eq_getElem _ _ hr]

private theorem dest_injective (wf : WellFormed x) {j k : ℕ} (hj : j < cols x)
    (hk : k < cols x) (hq : j / 3 = k / 3) (he : dest x j = dest x k) : j = k := by
  rw [dest_get wf hj, dest_get wf hk] at he
  simp only [hq] at he
  have := (wf _ (List.getElem_mem (index_lt hk))).2.1.getElem_inj_iff.mp he
  omega

private theorem selected_iff (wf : WellFormed x) :
    (∃ sel, Selects x sel) ↔ ExactCoverBy3SetsFeasible x := by
  classical
  constructor
  · rintro ⟨sel, hs⟩
    let c := x.2.filter fun s => decide (∃ g, ∃ hg : g < x.2.length, sel g ∧ x.2[g] = s)
    have mem (s : List ℕ) : s ∈ c ↔ ∃ g, ∃ hg : g < x.2.length, sel g ∧ x.2[g] = s := by
      simp only [c, List.mem_filter, decide_eq_true_eq]
      exact and_iff_right_of_imp (by rintro ⟨_, hg, _, rfl⟩; exact List.getElem_mem hg)
    refine ⟨c, List.filter_sublist, ?_⟩
    intro i hi
    obtain ⟨j, ⟨hj, hj', hji⟩, hu⟩ := hs i hi
    refine ⟨x.2[j / 3]'(index_lt hj), ⟨(mem _).mpr ⟨_, index_lt hj, hj', rfl⟩,
      hji ▸ dest_mem wf hj⟩, ?_⟩
    rintro s ⟨hc, his⟩
    obtain ⟨g, hg, hg', rfl⟩ := (mem s).mp hc
    obtain ⟨k, hk, hk', hki⟩ := dest_exists wf hg his
    have := hu k ⟨hk, hk'.symm ▸ hg', hki⟩
    have hgj : g = j / 3 := by omega
    simp only [hgj]
  · rintro ⟨sub, hsub, huniq⟩
    let sel (g : ℕ) := ∃ s ∈ sub, x.2.idxOf s = g
    have get {g : ℕ} (hg : g < x.2.length) (h : sel g) :
        x.2[g] ∈ sub ∧ x.2.idxOf x.2[g] = g := by
      obtain ⟨s, hs, rfl⟩ := h
      rw [List.getElem_idxOf]
      exact ⟨hs, rfl⟩
    refine ⟨sel, ?_⟩
    intro i hi
    obtain ⟨s, ⟨hs, his⟩, hu⟩ := huniq i hi
    have hg := List.idxOf_lt_length_iff.mpr (hsub.subset hs)
    obtain ⟨j, hj, hq, he⟩ := dest_exists wf hg (i := i) (by rwa [List.getElem_idxOf])
    refine ⟨j, ⟨hj, ⟨s, hs, hq.symm⟩, he⟩, ?_⟩
    rintro k ⟨hk, hs', he'⟩
    obtain ⟨hm, hd⟩ := get (index_lt hk) hs'
    have hks := hu _ ⟨hm, he' ▸ dest_mem wf hk⟩
    rw [hks] at hd
    exact dest_injective wf hk hj (hd.symm.trans hq.symm) (he'.trans he.symm)

open Classical in
private noncomputable def prefixCount (x : Input) (sel : ℕ → Prop) (i k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => sel (j / 3) ∧ dest x j = i)).card

open Classical in
private theorem prefixCount_succ (sel : ℕ → Prop) (i j : ℕ) :
    prefixCount x sel i (j+1) = prefixCount x sel i j +
      if sel (j / 3) ∧ dest x j = i then 1 else 0 := by
  unfold prefixCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp

private theorem selects_count {sel : ℕ → Prop} :
    Selects x sel ↔ ∀ i < rows x, prefixCount x sel i (cols x) = 1 := by
  classical
  simp only [Selects, prefixCount, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,
    Finset.mem_range]

private theorem routed_iff_selects (wf : WellFormed x) :
    Routed x ↔ ∃ sel, Selects x sel := by
  classical
  constructor
  · rintro ⟨sel, h, v, hv, hh, ht⟩
    refine ⟨sel, selects_count.mpr ?_⟩
    intro i hi
    have col (j : ℕ) (hj : j < cols x) (k : ℕ) (hk : k ≤ dest x j) :
        v k j = if sel (j / 3) then 1 else 0 := by
      induction k with
      | zero => exact (hv j hj).1
      | succ k ih =>
        have him : k < rows x := by have := dest_lt wf hj; omega
        exact ((ht k him j hj).2.2.2.2.2 (by omega)).1.trans (ih (by omega))
    have row (k : ℕ) (hk : k ≤ cols x) : h i k = prefixCount x sel i k := by
      induction k with
      | zero => simp [prefixCount, (hh i hi).1]
      | succ k ih =>
        rw [prefixCount_succ, ← ih (by omega)]
        have step := ht i hi k hk
        by_cases hki : dest x k = i
        · rw [(step.2.2.2.2.1 hki).2, col k hk i hki.ge]
          simp [hki]
        · simp [(step.2.2.2.2.2 hki).2, hki]
    rw [← row _ le_rfl, (hh i hi).2]
  · rintro ⟨sel, hs⟩
    have hcount := selects_count.mp hs
    let v (i j : ℕ) : ℕ := if sel (j / 3) ∧ i ≤ dest x j then 1 else 0
    refine ⟨sel, prefixCount x sel, v, ?_, ?_, ?_⟩
    · intro j hj
      simp [v, not_le_of_gt (dest_lt wf hj)]
    · intro i hi
      exact ⟨by simp [prefixCount], hcount i hi⟩
    intro i hi j hj
    have bound (k : ℕ) (hk : k ≤ cols x) : prefixCount x sel i k ≤ 1 := by
      rw [← hcount i hi]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk))
    refine ⟨bound j hj.le, by unfold v; split <;> omega, bound _ hj,
      by unfold v; split <;> omega, ?_, ?_⟩
    · intro he
      simp [prefixCount_succ, v, he]
    · intro hn
      rw [prefixCount_succ]
      have he : i + 1 ≤ dest x j ↔ i ≤ dest x j := by omega
      simp [v, he, hn]

/-- A well-formed input can be routed iff its triples contain an exact cover of the universe. -/
theorem routed_iff (wf : WellFormed x) : Routed x ↔ ExactCoverBy3SetsFeasible x :=
  (routed_iff_selects wf).trans (selected_iff wf)

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
