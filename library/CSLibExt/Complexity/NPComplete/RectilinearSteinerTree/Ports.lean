/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch

/-!
# The interfaces of the lattice crossing

Check all contacts between different pieces and all four sides of the rectangle.
For the separation check, intersect the bit mask of the closed neighborhood of
one piece with the mask of the other.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch

open Zone

/-- The only allowed adjacencies between zones within a cell occur on the
two closing boundaries. Equality allows steps within a single piece. -/
def Internal (m : Mode) (z t : Zone) : Prop :=
  z = t ∨
  (m.last ∧ ((z = ne ∧ t = se) ∨ (z = se ∧ t = ne))) ∨
  (m.bottom ∧ ((z = south ∧ (t = sw ∨ t = se)) ∨ (t = south ∧ (z = sw ∨ z = se))))

instance instDecidableInternal (m : Mode) (z t : Zone) : Decidable (Internal m z t) := by
  unfold Internal
  infer_instance

/-- A pair of zones has a contact inside a cell. -/
def Touch (m : Mode) (z t : Zone) : Prop :=
  ∃ p ∈ piece m z, ∃ q ∈ piece m t, near p q

/-- Necessary conditions on all side contacts used by adjacent cells. -/
def Boundary (m : Mode) (z : Zone) (p : Loc) : Prop :=
  (p.1 = 25 → ¬m.last →
    (p.2 = 19 ∧ z = ne) ∨ (p.2 = 25 ∧ z = se) ∨ (p.2 = 22 ∧ z = east) ∨
      (p.2 = 3 ∧ z = above ∧ m.cap = .right)) ∧
  (p.1 = 0 →
    (p.2 = 19 ∧ z = nw) ∨ (p.2 = 25 ∧ z = sw) ∨ (p.2 = 22 ∧ z = prev) ∨
      (p.2 = 3 ∧ z = above ∧ m.cap = .left)) ∧
  (p.2 = 30 → ¬m.bottom →
    (p.1 = 3 ∧ z = sw) ∨ (p.1 = 10 ∧ z = sw) ∨ (p.1 = 20 ∧ z = se) ∨
      (p.1 = 15 ∧ z = south)) ∧
  (p.2 = 0 →
    (p.1 = 3 ∧ z = nw) ∨ (p.1 = 20 ∧ z = ne) ∨ (p.1 = 15 ∧ z = above))

/-- Endpoints for all intercell connections and the closing contacts. -/
def Ports (m : Mode) : Prop :=
  ((25, 19) ∈ piece m ne ∧ (25, 25) ∈ piece m se ∧
    (0, 19) ∈ piece m nw ∧ (0, 25) ∈ piece m sw ∧ (0, 22) ∈ piece m prev) ∧
  ((3, 30) ∈ piece m sw ∧ (20, 30) ∈ piece m se ∧ (15, 30) ∈ piece m south) ∧
  (m.cap = .down → (3, 0) ∈ piece m nw ∧ (20, 0) ∈ piece m ne ∧ (15, 0) ∈ piece m above) ∧
  (m.cap = .right → (25, 3) ∈ piece m above) ∧
  (m.cap = .left → (0, 3) ∈ piece m above) ∧
  (¬m.last → (25, 22) ∈ piece m east) ∧
  (m.last → Touch m ne se) ∧
  (m.bottom → Touch m sw south ∧ Touch m south se)

set_option synthInstance.maxSize 512 in
/-- Every required interface is present, including the closing contacts at right
and bottom when the corresponding boundary flag is set. -/
theorem ports (m : Mode) : Ports m := by
  suffices h : ∀ m ∈ modes, Ports m from h m (mem_modes m)
  unfold Ports Touch
  decide +kernel

set_option synthInstance.maxSize 512 in
private theorem boundary (m : Mode) (z : Zone) {p : Loc} (hp : p ∈ piece m z) :
    Boundary m z p := by
  suffices h : ∀ m ∈ modes, ∀ z ∈ zones, ∀ p ∈ piece m z, Boundary m z p from
    h m (mem_modes m) z (mem_zones z) _ hp
  unfold Boundary
  decide +kernel

private def compatible (m : Mode) (z t : Zone) : Bool :=
  decide (Internal m z t) ||
    ((flags (((piece m z).flatMap neighbors).filter fun q ↦ q.1 < 26)).1 &&&
      (flags (piece m t)).1 == 0)

/-- A contact inside a cell has to be one of the specified internal connections. -/
theorem internal {m : Mode} {z t : Zone} (h : Touch m z t) : Internal m z t := by
  have check : (modes.all fun m ↦ zones.all fun z ↦ zones.all (compatible m z)) = true := by
    decide +kernel
  have cm := List.all_eq_true.mp check m (mem_modes m)
  have cz := List.all_eq_true.mp cm z (mem_zones z)
  have ct := List.all_eq_true.mp cz t (mem_zones t)
  simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ct
  rcases ct with h' | mask
  · exact h'
  obtain ⟨p, hp, q, hq, hn⟩ := h
  have hmem : q ∈ (piece m z).flatMap neighbors :=
    List.mem_flatMap.mpr ⟨p, hp, near_iff.mp hn⟩
  have hf : q ∈ ((piece m z).flatMap neighbors).filter (fun q ↦ q.1 < 26) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true ((piece_info m t).2.2 q hq).1⟩
  have := congrArg (fun n : ℕ ↦ n.testBit (mark q)) mask
  simp [Nat.testBit_and, flags_mem hf, flags_mem hq] at this

/-- Contacts across an internal vertical side are the two background links, the
horizontal signal, and possibly the top-row polarity link. -/
theorem across {m n : Mode} {y : ℕ} {z t : Zone}
    (hm : ¬m.last) (hz : (25, y) ∈ piece m z) (ht : (0, y) ∈ piece n t) :
    (z = ne ∧ t = nw) ∨ (z = se ∧ t = sw) ∨ (z = east ∧ t = prev) ∨
      (z = above ∧ t = above ∧ m.cap = .right ∧ n.cap = .left) := by
  have h := (boundary _ _ hz).1 rfl hm
  have k := (boundary _ _ ht).2.1 rfl
  grind

/-- Contacts across an internal horizontal side are the two background links
and the vertical signal. -/
theorem down {m n : Mode} {x : ℕ} {z t : Zone}
    (hm : ¬m.bottom) (hz : (x, 30) ∈ piece m z) (ht : (x, 0) ∈ piece n t) :
    (z = sw ∧ t = nw) ∨ (z = se ∧ t = ne) ∨ (z = south ∧ t = above) := by
  have h := (boundary _ _ hz).2.2.1 rfl hm
  have k := (boundary _ _ ht).2.2.2 rfl
  grind

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch
