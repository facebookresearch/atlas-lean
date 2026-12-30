/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Layout
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat

/-!
# Placing the variable columns and clause rows

Keep variable labels in first-occurrence order. Only the labels in the formula
consume space. Place the clause rows immediately after the variable columns,
allocating a separate receiver even for a repeated literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

namespace Translate

/-- The distinct labels as they first occur when scanning the clauses. -/
def names (φ : Cslib.Logic.LegacyPL.CNF) : List ℕ :=
  (φ.flatten.map Prod.fst).eraseDups

/-- Allocate 57 places for each label in order. -/
def columns (xs : List ℕ) : List Column :=
  xs.zipIdx.map fun x => ⟨x.1, 57 * x.2⟩

/-- The first three literals of a clause with the prescribed row base.
Missing entries default to the negative literal at label zero. -/
def row (b : ℕ) (c : Cslib.Logic.LegacyPL.CNFClause) : Row :=
  ⟨b, c.getD 0 (0, false), c.getD 1 (0, false), c.getD 2 (0, false)⟩

/-- Allocate one row of 150 places per clause after `k` columns. -/
def rows (k : ℕ) (φ : Cslib.Logic.LegacyPL.CNF) : List Row :=
  φ.zipIdx.map fun c => row (57 * k + 150 * c.2) c.1

private theorem intervals {α : Type} (xs : List α) (b m i : ℕ) :
    (xs.zipIdx i).flatMap (fun x => segment (b + m * x.2) m) =
      segment (b + m * i) (m * xs.length) := by
  induction xs generalizing i with
  | nil => simp [segment]
  | cons a xs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, ih, List.length_cons,
      Nat.mul_succ m i, ← Nat.add_assoc, segment_join, Nat.mul_succ, Nat.add_comm m]

/-- The two groups together occupy exactly the first `57 |xs| + 150 |φ|` places. -/
theorem packed (xs : List ℕ) (φ : Cslib.Logic.LegacyPL.CNF) :
    Packed (columns xs) (rows xs.length φ) (57 * xs.length + 150 * φ.length) := by
  have h₁ : Columns.sorted (columns xs) = segment 0 (57 * xs.length) := by
    simpa [Columns.sorted, columns, List.flatMap_map] using intervals xs 0 57 0
  have h₂ : Rows.sorted (rows xs.length φ) = segment (57 * xs.length) (150 * φ.length) := by
    simpa [Rows.sorted, rows, row, List.flatMap_map] using intervals φ (57 * xs.length) 150 0
  unfold Packed
  rw [h₁, h₂, show segment (57 * xs.length) (150 * φ.length) =
      segment (0 + 57 * xs.length) (150 * φ.length) by simp, segment_join]

/-- Reading the labels in order undoes column allocation. -/
theorem labels (xs : List ℕ) : Columns.labels (columns xs) = xs := by
  rw [Columns.labels, columns, List.map_map]
  exact List.zipIdx_map_fst _ _

private theorem distinct_scan (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct_scan _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The syntactic columns of a formula have distinct labels. -/
theorem distinct (φ : Cslib.Logic.LegacyPL.CNF) :
    (Columns.labels (columns (names φ))).Nodup := by
  rw [labels]
  exact distinct_scan _

private theorem selected_iff {c : Cslib.Logic.LegacyPL.CNFClause} (hc : c.length = 3)
    (b : ℕ) (l : ℕ × Bool) : (∃ a, (row b c).selected a = l) ↔ l ∈ c := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, c = [x, y, z] := by
    match c with
    | [x, y, z] => exact ⟨x, y, z, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hc
  constructor
  · rintro ⟨(_ | (_ | _)), rfl⟩ <;> simp [row, Row.selected]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact ⟨none, rfl⟩
    · exact ⟨some false, rfl⟩
    · exact ⟨some true, rfl⟩

variable {i : MonotoneThreeSat.MonotoneThreeSatInstance}

/-- For a well-formed formula, all three labels of each row have columns. -/
theorem covers (h : MonotoneThreeSat.WellFormed i) :
    Columns.Covers (columns (names i.2)) (rows (names i.2).length i.2) := by
  intro r hr a
  obtain ⟨⟨c, j⟩, hm, rfl⟩ := List.mem_map.mp hr
  have hc : c ∈ i.2 := by
    rw [← List.zipIdx_map_fst 0 i.2]
    exact List.mem_map_of_mem (f := Prod.fst) hm
  rw [labels, names, List.mem_eraseDups]
  exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨c, hc,
    (selected_iff (h c hc).1 _ _).mp ⟨a, rfl⟩⟩)


private theorem rows_iff (h : MonotoneThreeSat.WellFormed i) (a : ℕ → Bool) (k : ℕ) :
    Rows.Satisfied (rows k i.2) (truth a) ↔ Cslib.Logic.LegacyPL.CNF.Satisfies a i.2 := by
  constructor
  · intro hr c hc
    rw [← List.zipIdx_map_fst 0 i.2] at hc
    obtain ⟨⟨d, j⟩, hm, rfl⟩ := List.mem_map.mp hc
    have hd : d ∈ i.2 := by
      rw [← List.zipIdx_map_fst 0 i.2]
      exact List.mem_map_of_mem (f := Prod.fst) hm
    obtain ⟨b, hb⟩ := hr _ (List.mem_map_of_mem (f := fun x =>
      row (57 * k + 150 * x.2) x.1) hm)
    exact ⟨_, (selected_iff (h d hd).1 (57 * k + 150 * j) _).mp ⟨b, rfl⟩,
      (beq_iff_eq.mp hb).symm⟩
  · intro hs r hr
    obtain ⟨⟨c, j⟩, hm, rfl⟩ := List.mem_map.mp hr
    have hc : c ∈ i.2 := by
      rw [← List.zipIdx_map_fst 0 i.2]
      exact List.mem_map_of_mem (f := Prod.fst) hm
    obtain ⟨l, hl, ht⟩ := hs c hc
    obtain ⟨b, rfl⟩ := (selected_iff (h c hc).1 (57 * k + 150 * j) l).mpr hl
    exact ⟨b, beq_iff_eq.mpr ht.symm⟩

/-- For a well-formed instance the row criterion is equivalent to feasibility
with a truth list of exactly the declared length. -/
theorem satisfied_iff (h : MonotoneThreeSat.WellFormed i) (k : ℕ) :
    (∃ a, Rows.Satisfied (rows k i.2) (truth a)) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun j : Fin i.1 => a j), List.length_ofFn, ?_⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := (rows_iff h a k).mp ha c hc
    have hb := (h c hc).2.1 l hl
    refine ⟨l, hl, ?_⟩
    change a l.1 = l.2 at hv
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hb, hv]
  · rintro ⟨v, _, hv⟩
    exact ⟨_, (rows_iff h (fun j => v.getD j false) k).mpr hv⟩

end Translate

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
