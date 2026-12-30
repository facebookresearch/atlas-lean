/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Selection

/-!
# Contact coverage and signal flow

A horizontal or vertical path between two cells must be touched at one of its ends.
On the first row, a single path between the upper inputs of opposite polarities
prevents both columns from carrying a true signal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open Patch Patch.Zone Finset

local notation "Pt" => (ℤ × ℤ)

variable {b : Board} {s : ℕ → ℕ → State} {f : Loc → Zone → Prop}

/-- A selected contact lights a signal path, including a contact through the literal
tap on the west path. The south path is always lit on the bottom row.
All pieces other than signal paths are declared lit. -/
def Lit (b : Board) (s : ℕ → ℕ → State) (d : Loc) : Zone → Prop
  | west => ¬(s d.1 d.2).h ∨ (s d.1 d.2).x ∨ (b.tap d.1 d.2 ∧ (s d.1 d.2).y)
  | north => ¬(s d.1 d.2).v ∨ (s d.1 d.2).z
  | tube => ¬(s d.1 d.2).z ∨ (s d.1 d.2).y
  | prev => ¬(s d.1 d.2).x ∨ (0 < d.2 ∧ (s d.1 (d.2 - 1)).h)
  | east => (s d.1 d.2).h ∨ (d.2 + 1 < b.width ∧ ¬(s d.1 (d.2 + 1)).x)
  | above => ¬(s d.1 d.2).y ∨
      (if d.1 = 0 then ¬(s d.1 (mate d.2)).y else (s (d.1 - 1) d.2).v)
  | south => (s d.1 d.2).v ∨ d.1 + 1 = b.rows ∨ ¬(s (d.1 + 1) d.2).y
  | _ => True

private theorem lit_wiring (b : Board) (s : ℕ → ℕ → State) : b.Wiring (b.Lit s) := by
  constructor
  · simp [Lit]
  · intro i c hi _
    simp [Lit, hi]
  · intro i c _ hc
    simp [Lit, hc, or_comm]
  · intro i c hi _
    simp [Lit, hi.ne, or_comm]
  · intro c _ _ even
    have a : mate c = c + 1 := by simp [mate, even]
    have k : mate (c + 1) = c := by rw [← a, (mate_spec _).2.2]
    simp [Lit, a, k, or_comm]

private theorem lit_contacts (d : Loc) (g : Guard) (t : Zone) (h : t ∈ b.Reach s d g) :
    b.Lit s d t := by
  cases g with
  | cross =>
    cases hh : (s d.1 d.2).h <;> cases hv : (s d.1 d.2).v <;>
      simp only [Reach, contacts, pick, hh, hv, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl | rfl <;> simp [Lit, hh, hv]
  | left =>
    cases hx : (s d.1 d.2).x <;>
      simp only [Reach, contacts, pick, hx, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl | rfl <;> simp [Lit, hx]
  | upper =>
    cases hy : (s d.1 d.2).y <;> cases ht : b.tap d.1 d.2 <;>
      simp only [Reach, contacts, pick, hy, Bool.false_eq_true, ↓reduceIte, mode, ht, Bool.and_self,
        Bool.and_true, Bool.and_false, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | h <;> simp [Lit, hy, ht] <;>
      grind [Lit]
  | relay =>
    cases hz : (s d.1 d.2).z <;>
      simp only [Reach, contacts, pick, hz, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl | rfl <;> simp [Lit, hz]

/-- Contact coverage recovers every local signal condition, including exclusion at
the top and the required output on the right. -/
theorem Covered.runs (cover : b.Covered s) : b.Runs s := by
  have all := cover _ (lit_wiring b s) fun d _ ↦ lit_contacts d
  intro i c hi hc
  have a := all (i, c) (mem_cells.mpr ⟨hi, hc⟩)
  refine ⟨(a west).resolve_left ∘ not_not.mpr, (a north).resolve_left ∘ not_not.mpr,
    (a tube).resolve_left ∘ not_not.mpr, (a prev).resolve_left ∘ not_not.mpr, ?_,
    (a above).resolve_left ∘ not_not.mpr⟩
  intro e
  exact (a east).resolve_right fun h ↦ (Nat.ne_of_lt h.1) e

/-- Conversely, at least one selected neighbor reaches each signal path of a run.
Every background region can already reach a selected neighbor. -/
theorem covered_of_runs (run : b.Runs s) : b.Covered s := by
  intro f w hit
  have left (i c : ℕ) (hi : i < b.rows) (hc : c < b.width) : f (i, c) prev := by
    by_cases hx : (s i c).x
    · obtain ⟨pos, hh⟩ := (run i c hi hc).2.2.2.1 hx
      obtain _ | c := c
      · omega
      change (s i c).h at hh
      exact (w.horiz i c hi hc).2.2.mp
        (hit _ (mem_cells.mpr ⟨hi, Nat.lt_of_succ_lt hc⟩) .cross _
          (by simp [Reach, contacts, pick, hh]))
    exact hit _ (mem_cells.mpr ⟨hi, hc⟩) .left _ (by simp [Reach, contacts, pick, hx])
  have upper (i c : ℕ) (hi : i < b.rows) (hc : c < b.width) : f (i, c) above := by
    by_cases hy : (s i c).y
    · have source := (run i c hi hc).2.2.2.2.2 hy
      cases i with
      | zero =>
        have hm : f (0, mate c) above := by
          have no : ¬(s 0 (mate c)).y := source
          exact hit _ (mem_cells.mpr ⟨hi, mate_lt hc⟩) .upper _
            (by simp [Reach, contacts, pick, no])
        have hk := mate_lt hc
        unfold mate at hk hm
        split at hm
        · exact (w.pair c hi (by split at hk <;> omega) (by assumption)).mpr hm
        · obtain _ | c := c
          · omega
          exact (w.pair c hi hc (by omega)).mp hm
      | succ i =>
        have hv : (s i c).v := source
        exact (w.vert i c hi hc).2.2.mp
          (hit _ (mem_cells.mpr ⟨Nat.lt_of_succ_lt hi, hc⟩) .cross _
            (by simp [Reach, contacts, pick, hv]))
    exact hit _ (mem_cells.mpr ⟨hi, hc⟩) .upper _ (by simp [Reach, contacts, pick, hy])
  rintro ⟨i, c⟩ hd z
  have hi : i < b.rows := (mem_cells.mp hd).1
  have hc : c < b.width := (mem_cells.mp hd).2
  obtain ⟨west', north', tube', -, last, -⟩ := run i c hi hc
  have corner : f (i, c) se := by
    by_cases e : c + 1 = b.width
    · exact (w.right i c hi e).mp (hit _ hd .relay _ (by simp [Reach, contacts]))
    exact (w.horiz i c hi (by omega)).2.1.mpr (hit _ (mem_cells.mpr ⟨hi, by dsimp; omega⟩)
      .left _ (by simp [Reach, contacts]))
  cases z with
  | lock g => exact hit _ hd g _ (lock_contact_iff.mpr rfl)
  | prev => exact left i c hi hc
  | above => exact upper i c hi hc
  | se => exact corner
  | nw | sw => exact hit _ hd .left _ (by simp [Reach, contacts])
  | middle | ne => exact hit _ hd .relay _ (by simp [Reach, contacts])
  | west =>
    by_cases hh : (s i c).h
    · rcases west' hh with hx | ⟨ht, hy⟩
      · exact hit _ hd .left _ (by simp [Reach, contacts, pick, hx])
      · exact hit _ hd .upper _ (by simp [Reach, contacts, pick, mode, ht, hy])
    exact hit _ hd .cross _ (by simp [Reach, contacts, pick, hh])
  | north =>
    by_cases hv : (s i c).v
    · exact hit _ hd .relay _ (by simp [Reach, contacts, pick, north' hv])
    exact hit _ hd .cross _ (by simp [Reach, contacts, pick, hv])
  | tube =>
    by_cases hz : (s i c).z
    · exact hit _ hd .upper _ (by simp [Reach, contacts, pick, tube' hz])
    exact hit _ hd .relay _ (by simp [Reach, contacts, pick, hz])
  | east =>
    by_cases e : c + 1 = b.width
    · exact hit _ hd .cross _ (by simp [Reach, contacts, pick, last e])
    exact (w.horiz i c hi (by omega)).2.2.mpr (left _ _ hi (by omega))
  | south =>
    by_cases e : i + 1 = b.rows
    · exact (w.bottom i c e hc).2.mpr corner
    exact (w.vert i c (by omega) hc).2.2.mpr (upper _ _ (by omega) hc)

/-- On a board of positive dimensions, a predicate respecting the wiring and
both bridges in each cell holds throughout the five background pieces of every cell
if it holds in the northwest piece at the origin. -/
theorem background (w : b.Wiring f)
    (bridge : ∀ d ∈ b.cells, (f d nw ↔ f d sw) ∧ (f d middle ↔ f d ne))
    (hr : 0 < b.rows) (hw : 0 < b.width) (start : f (0, 0) nw) :
    ∀ d ∈ b.cells, f d nw ∧ f d sw ∧ f d middle ∧ f d ne ∧ f d se := by
  have column (i c : ℕ) (hi : i < b.rows) (hc : c < b.width) :
      f (0, c) nw ↔ f (i, c) nw := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hl := Nat.lt_of_succ_lt hi
      exact (ih hl).trans ((bridge _ (mem_cells.mpr ⟨hl, hc⟩)).1.trans (w.vert i c hi hc).1)
  have bot := Nat.sub_add_cancel hr
  have hb : b.rows - 1 < b.rows := by omega
  have upper (c : ℕ) (hc : c < b.width) : f (0, c) nw := by
    induction c with
    | zero => exact start
    | succ c ih =>
      have hl := Nat.lt_of_succ_lt hc
      have a := (column _ _ hb hl).mp (ih hl)
      have k := (bridge _ (mem_cells.mpr ⟨hb, hl⟩)).1.mp a
      have e := w.bottom _ c bot hl
      have a' := (w.horiz _ c hb hc).2.1.mp (e.2.mp (e.1.mp k))
      exact (column _ _ hb hc).mpr ((bridge _ (mem_cells.mpr ⟨hb, hc⟩)).1.mpr a')
  have left (i c : ℕ) (hi : i < b.rows) (hc : c < b.width) : f (i, c) nw ∧ f (i, c) sw := by
    have a := (column i c hi hc).mp (upper c hc)
    exact ⟨a, (bridge _ (mem_cells.mpr ⟨hi, hc⟩)).1.mp a⟩
  have rightEdge (i : ℕ) (hi : i < b.rows) : f (i, b.width - 1) se := by
    have bound : i ≤ b.rows - 1 := by omega
    induction bound using Nat.decreasingInduction with
    | self =>
      have hl : b.width - 1 < b.width := by omega
      have e := w.bottom _ _ bot hl
      exact e.2.mp (e.1.mp (left _ _ hb hl).2)
    | of_succ i lt ih =>
      have h := w.right (i + 1) _ (by omega) (Nat.sub_add_cancel hw)
      exact (w.vert i _ (by omega) (by omega)).2.1.mpr (h.mpr (ih (by omega)))
  rintro ⟨i, c⟩ hd
  have hi : i < b.rows := (mem_cells.mp hd).1
  have hc : c < b.width := (mem_cells.mp hd).2
  obtain ⟨a, k⟩ := left i c hi hc
  have right : f (i, c) ne ∧ f (i, c) se := by
    by_cases h : c + 1 = b.width
    · have e : f (i, c) se := by
        rw [show c = b.width - 1 by omega]
        exact rightEdge i hi
      exact ⟨(w.right i c hi h).mpr e, e⟩
    have r := w.horiz i c hi (by omega)
    have l := left i (c + 1) hi (by omega)
    exact ⟨r.1.mpr l.1, r.2.1.mpr l.2⟩
  exact ⟨a, k, (bridge _ hd).2.mpr right.1, right⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
