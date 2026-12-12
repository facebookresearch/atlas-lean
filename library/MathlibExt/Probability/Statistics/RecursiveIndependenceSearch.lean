/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# Frontier rounds of the recursive independence test

A round queries each vertex on its current frontier against every remaining candidate, and
recurses with only the newly discovered vertices. The stopping round also costs queries.
The initial frontier consists of the response alone. Only the Boolean decisions of the
marginal tests enter this part of the algorithm. See Nilsson, Peña, Björkegren and Tegnér,
BMC Bioinformatics 8 (2007), 150, Figure 2.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

variable {V : Type*} [DecidableEq V] (edge : V → V → Bool)

/-- Candidates reached in a single round. -/
def discoveries (F R : Finset V) : Finset V := R.filter fun j => ∃ i ∈ F, edge i j = true

/-- A complete run from frontier `F` and unvisited candidates `R`, returning the set of
new discoveries and the number of marginal tests performed. -/
inductive SearchRun : Finset V → Finset V → Finset V → ℕ → Prop where
  | stop {F R} (h : discoveries edge F R = ∅) : SearchRun F R ∅ (F.card * R.card)
  | step {F R D c} (h : (discoveries edge F R).Nonempty)
      (next : SearchRun (discoveries edge F R) (R \ discoveries edge F R) D c) :
      SearchRun F R (discoveries edge F R ∪ D) (F.card * R.card + c)

omit [DecidableEq V] in
private theorem discoveries_sub (F R : Finset V) : discoveries edge F R ⊆ R :=
  Finset.filter_subset _ _

/-- A complete run always exists, including when there are no candidates or no discoveries. -/
theorem exists_searchRun (F R : Finset V) : ∃ D c, SearchRun edge F R D c := by
  by_cases h : (discoveries edge F R).Nonempty
  · have hsize := Finset.card_sdiff_add_card_eq_card (discoveries_sub edge F R)
    have hpos := Finset.card_pos.mpr h
    obtain ⟨D, c, hn⟩ := exists_searchRun (discoveries edge F R) (R \ discoveries edge F R)
    exact ⟨_, _, .step h hn⟩
  · exact ⟨_, _, .stop (Finset.not_nonempty_iff_eq_empty.mp h)⟩
termination_by R.card

namespace SearchRun

variable {edge} {F R D : Finset V} {c : ℕ}

theorem subset (h : SearchRun edge F R D c) : D ⊆ R := by
  induction h with
  | stop => exact Finset.empty_subset _
  | step _ _ ih => exact Finset.union_subset (discoveries_sub ..) (ih.trans Finset.sdiff_subset)

/-- A visit to a frontier vertex costs at most `R.card` tests, and no discovery is visited
twice. Starting from one response gives the bound `n * (1 + number discovered)`, including
the `n` initial tests even when there are no discoveries. -/
theorem cost_le (h : SearchRun edge F R D c) : c ≤ (F.card + D.card) * R.card := by
  induction h with
  | stop => simp
  | @step F R D c _ next ih =>
    have hd : Disjoint (discoveries edge F R) D := Finset.disjoint_left.mpr fun i hi hiD =>
      (Finset.mem_sdiff.mp (next.subset hiD)).2 hi
    rw [Finset.card_union_of_disjoint hd, Nat.add_mul]
    have hle := Finset.card_le_card (Finset.sdiff_subset : R \ discoveries edge F R ⊆ R)
    exact Nat.add_le_add_left (ih.trans (Nat.mul_le_mul_left _ hle)) _

/-- Every reported discovery has a path of positive tests from the initial frontier. -/
theorem sound (h : SearchRun edge F R D c) {j : V} (hj : j ∈ D) :
    ∃ i ∈ F, Relation.ReflTransGen (fun a b => edge a b = true) i j := by
  induction h generalizing j with
  | stop => simp at hj
  | @step F R D c _ _ ih =>
    have direct : ∀ k ∈ discoveries edge F R, ∃ i ∈ F, edge i k = true := by
      intro k hk
      simpa [discoveries] using (Finset.mem_filter.mp hk).2
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, e⟩ := direct _ hj
      exact ⟨i, hi, .single e⟩
    · obtain ⟨k, hk, path⟩ := ih hj
      obtain ⟨i, hi, e⟩ := direct _ hk
      exact ⟨i, hi, .head e path⟩

/-- At termination no positive test crosses from a visited vertex to an undiscovered candidate. -/
theorem closed (h : SearchRun edge F R D c) {i j : V} (hi : i ∈ F ∪ D) (hj : j ∈ R)
    (e : edge i j = true) : j ∈ D := by
  induction h generalizing i j with
  | @stop F R h =>
    have hi' : i ∈ F := by simpa using hi
    have hj' : j ∈ discoveries edge F R := Finset.mem_filter.mpr ⟨hj, i, hi', e⟩
    simp [h] at hj'
  | @step F R D c _ _ ih =>
    by_cases hk : j ∈ discoveries edge F R
    · exact Finset.mem_union_left _ hk
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact (hk (Finset.mem_filter.mpr ⟨hj, i, hi, e⟩)).elim
      · exact Finset.mem_union_right _ (ih hi (Finset.mem_sdiff.mpr ⟨hj, hk⟩) e)

/-- With the label as the only initial vertex, the final output consists exactly of all other
vertices connected to it by a (directed) chain of positive marginal tests. -/
theorem mem_iff_reachable [Fintype V] {y k : V}
    (h : SearchRun edge {y} (Finset.univ.erase y) D c) :
    k ∈ D ↔ k ≠ y ∧ Relation.ReflTransGen (fun a b => edge a b = true) y k := by
  constructor
  · intro hk
    obtain ⟨i, hi, path⟩ := h.sound hk
    have hi' := Finset.mem_singleton.mp hi
    exact ⟨(Finset.mem_erase.mp (h.subset hk)).1, hi' ▸ path⟩
  · rintro ⟨hne, path⟩
    have mem : k ∈ {y} ∪ D := by
      clear hne
      induction path with
      | refl => simp
      | @tail a b _ e ih =>
        by_cases heq : b = y
        · simp [heq]
        · exact Finset.mem_union_right _ (h.closed ih (by simp [heq]) e)
    simpa [hne] using mem

end SearchRun

end MathlibExt.Probability.RecursiveIndependence
