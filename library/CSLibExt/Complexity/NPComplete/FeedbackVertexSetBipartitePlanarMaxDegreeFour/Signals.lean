/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Network

/-!
# Propagating truth values across a rectangle

The north inputs are constant down each column. A horizontal signal just before a cell is
true exactly when the assignment has already hit a literal in that row. The two boundary
conditions are the empty disjunction on the left and the full row on the right.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

variable {m n : ℕ} (M : Matrix m n)

/-- Each row has a present literal whose sign agrees with the chosen bit of its column. -/
@[expose] public def Satisfied : Prop :=
  ∃ a : Fin n → Bool, ∀ i : Fin m, ∃ j : Fin n, (M (i, j)).1 = true ∧ a j = (M (i, j)).2

private def seen (a : Fin n → Bool) (i : Fin m) (k : ℕ) : Bool :=
  decide (∃ j : Fin n, j.val < k ∧ (M (i, j)).1 = true ∧ a j = (M (i, j)).2)

private theorem next_seen (a : Fin n → Bool) (i : Fin m) (j : Fin n) :
    advance (M (i, j)).1 (M (i, j)).2 (seen M a i j.val) (a j) = seen M a i (j.val + 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [advance, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, seen, decide_eq_true_eq]
  constructor
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, by omega, h⟩
    · exact ⟨j, by omega, h⟩
  · rintro ⟨k, hk, h⟩
    by_cases he : k = j
    · exact .inr (he ▸ h)
    · exact .inl ⟨k, by omega, h⟩

private theorem from_assignment (h : Satisfied M) : ∃ f, (board M).Sat f := by
  obtain ⟨a, ha⟩ := h
  choose f hw hn h using fun z : Index m n => realize (M z).1 (M z).2 (east z) (south z)
    (first z) (seen M a z.1 z.2.val) (a z.2)
  refine ⟨fun p => f p.1 p.2, (sat_iff M _).mpr ?_⟩
  intro z
  apply h z
  · intro he
    have hk := of_decide_eq_true he
    rw [next_seen, hw]
    simp [shift, bump, hk]
  · intro he
    obtain ⟨j, hj⟩ := ha z.1
    rw [next_seen]
    simp only [east, decide_eq_true_eq] at he
    exact decide_eq_true ⟨j, by omega, hj⟩
  · intro _
    rw [hn]
    rfl
  · intro h₀
    rw [show z.2.val = 0 from of_decide_eq_true h₀]
    simp [seen]

private theorem to_assignment (hm : 0 < m) (hn : 0 < n) {f} (h : (board M).Sat f) :
    Satisfied M := by
  have hv (z : Index m n) := sound ((sat_iff M f).mp h z)
  let a (j : Fin n) := f ((⟨0, hm⟩, j), 1)
  have column (j : Fin n) (i : Fin m) : f ((i, j), 1) = a j := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      let z : Index m n := (⟨i, by omega⟩, j)
      have he := (hv z).2.2.2.2.1 (show south z from decide_eq_true hi)
      rw [(hv z).1, ih (by omega)] at he
      simpa [z, shift, bump, hi] using he.symm
  refine ⟨a, fun i => ?_⟩
  have row (j : Fin n) : f ((i, j), 4) = seen M a i (j.val + 1) := by
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero =>
      let z : Index m n := (i, ⟨0, hj⟩)
      have hw := (hv z).2.2.2.2.2 (show first z from decide_eq_true rfl)
      rw [(hv z).2.1, hw, column]
      simpa [seen] using next_seen M a i (⟨0, hj⟩ : Fin n)
    | succ j ih =>
      let z : Index m n := (i, ⟨j, by omega⟩)
      have he := (hv z).2.2.1 (show east z from decide_eq_true hj)
      have hw : f ((i, ⟨j + 1, hj⟩), 0) = seen M a i (j + 1) := by
        rw [ih (by omega)] at he
        simpa [shift, bump, hj, z] using he.symm
      rw [(hv (i, ⟨j + 1, hj⟩)).2.1, hw, column]
      exact next_seen M a i _
  let j : Fin n := ⟨n - 1, by omega⟩
  have hlast := (hv (i, j)).2.2.2.1 (by simp [east, j]; omega)
  rw [row] at hlast
  obtain ⟨k, _, hk⟩ := of_decide_eq_true hlast
  exact ⟨k, hk⟩

/-- For positive grid dimensions, the board is satisfiable exactly when one choice of the
column bits hits a present literal of the matching sign in every row. -/
public theorem board_iff (hm : 0 < m) (hn : 0 < n) : (∃ f, (board M).Sat f) ↔ Satisfied M :=
  ⟨fun ⟨_, h⟩ => to_assignment M hm hn h, from_assignment M⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
