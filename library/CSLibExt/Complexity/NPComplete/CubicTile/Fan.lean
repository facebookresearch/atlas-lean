/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.ConflictTable

/-!
# Attachment slots of the lower page

Reserve slot two for upper edges at port sites and at the two interiors of
each subdivided edge. The lower incidences of a site are ordered with earlier
neighbors first and both groups in decreasing spine order. The capacity check
can ignore all but one conditional label. At site 294 only one of the two
possible taps at 38 and 39 conflicts with the chosen sign.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile.Book

open Finset

/-- Number of slots available for lower edges of each original or subdivision
site. The eight port sites and all subdivision sites reserve the third slot. -/
def capacity (v : ℕ) : ℕ :=
  if 311 ≤ v ∨ v ∈ [18, 19, 40, 41, 176, 177, 202, 203] then 2 else 3

private def scan : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | i, c, x :: xs =>
    let d := if i = x then c + 1 else 1
    i ≤ x && d ≤ capacity x && scan x d xs

private theorem scan_spec {xs : List ℕ} {i c : ℕ} (hc : c ≤ capacity i)
    (hs : scan i c xs = true) (v : ℕ) :
    xs.count v + (if i = v then c else 0) ≤ capacity v ∧ (v < i → xs.count v = 0) := by
  induction xs generalizing i c with
  | nil =>
    simp only [List.count_nil, zero_add]
    split <;> grind
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hle, hd⟩, ht⟩ := hs
    obtain ⟨hb, hv⟩ := ih hd ht
    simp only [List.count_cons, beq_iff_eq]
    split_ifs at * <;> grind

/-- Both orientations of each lower piece, omitting the one label at site 294
that cannot be active at this sign. -/
def darts (odd neg : Bool) : List (ℕ × ℕ) :=
  ((lower odd).filter fun p => p.1 != (38 + neg.toNat, 294)).flatMap fun p =>
    [p.2, p.2.swap]

-- The original sites with a third incidence, apart from the sign-dependent
-- choice of 38 or 39. Both books use split index 73 for the edge from 38.
private def thirds : List ℕ :=
  [0, 1, 2, 5, 6, 9, 10, 13, 14, 17, 21, 22, 25, 26, 29, 30, 33, 34, 36, 37, 42, 45, 46, 48,
   51, 52, 55, 56, 58, 61, 62, 65, 66, 69, 70, 72, 75, 77, 78, 81, 82, 84, 87, 88, 91, 92,
   95, 96, 98, 101, 102, 104, 107, 108, 111, 112, 115, 116, 118, 121, 122, 124, 127, 128,
   131, 133, 134, 136, 139, 140, 142, 144, 147, 148, 151, 152, 155, 156, 159, 160, 163, 164,
   167, 168, 170, 173, 174, 178, 181, 182, 184, 186, 187, 189, 191, 192, 194, 197, 198, 200,
   201, 204, 207, 208, 210, 211, 212, 217, 218, 219, 224, 225, 226, 231, 232, 233, 238, 239,
   240, 245, 246, 247, 252, 253, 254, 259, 260, 261, 266, 267, 268, 273, 274, 275, 280, 281,
   282, 287, 288, 289, 294, 295, 296, 297, 301, 302, 303]

private def endpoints (neg : Bool) : List ℕ :=
  (List.range 469).flatMap fun v =>
    if v < 311 then
      if thirds.contains v || v == 39 - neg.toNat then [v, v, v] else [v, v]
    else if !neg && (v == 457 || v == 458) then [] else [v]

private theorem scan_endpoints (neg : Bool) : scan 0 0 (endpoints neg) = true := by
  cases neg <;> decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the multiplicities of the lower endpoints for both signs and row parities.
private theorem darts_perm (odd neg : Bool) :
    (endpoints neg).Perm ((darts odd neg).map Prod.fst) := by
  cases odd <;> cases neg <;> decide +kernel

/-- Lower-page neighbors after removing the pieces of the conflict at site 294 excluded by
the sign. Other disabled labels may still contribute. -/
def fan (odd neg : Bool) (v : ℕ) : Finset ℕ :=
  (((darts odd neg).filter fun e => e.1 == v).map Prod.snd).toFinset

/-- For both row parities and either sign, each lower fan fits in the available
slots. Count occurrences before dropping duplicates with `List.toFinset_card_le`. -/
theorem fan_card_le (odd neg : Bool) (v : ℕ) : (fan odd neg v).card ≤ capacity v := by
  have h := (scan_spec (Nat.zero_le _) (scan_endpoints neg) v).1
  rw [List.Perm.count_eq (darts_perm odd neg), List.count_eq_countP,
    List.countP_eq_length_filter, List.filter_map] at h
  unfold fan
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_map, Function.comp_def, ite_self, add_zero] at h ⊢
  exact h

/-- Each live lower piece supplies a neighbor at both ends of its two fans. -/
theorem mem_fan {odd left right : Bool} {p e : ℕ × ℕ} {q : Bool × Bool}
    (h : (e, p) ∈ lower odd) (ha : live left right q e) :
    p.2 ∈ fan odd q.2 p.1 ∧ p.1 ∈ fan odd q.2 p.2 := by
  have hn : e ≠ (38 + q.2.toNat, 294) := by
    rintro rfl
    cases q with
    | mk a b =>
      cases b <;> simp [live, literal] at ha
  have hm : (e, p) ∈ (lower odd).filter (fun a => a.1 != (38 + q.2.toNat, 294)) :=
    List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hn⟩
  have h₁ : p ∈ darts odd q.2 := List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_self ..⟩
  have h₂ : p.swap ∈ darts odd q.2 :=
    List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  simp only [fan, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨⟨p, ⟨h₁, rfl⟩, rfl⟩, ⟨p.swap, ⟨h₂, rfl⟩, rfl⟩⟩

/-- For spine positions below 469, a smaller key means an earlier slot. Neighbors on either
side appear in decreasing order, with the group to the left of the site first. -/
def fanKey (v w : ℕ) : ℕ := (if w < v then 0 else 469) + (468 - w)

/-- Slot number for a lower incidence, numbered from zero, given the site
numbers of the two ends. -/
def slot (odd neg : Bool) (v w : ℕ) : ℕ :=
  ((fan odd neg v).filter fun u =>
    fanKey (pos odd v) (pos odd u) < fanKey (pos odd v) (pos odd w)).card

variable {odd neg : Bool} {v w u : ℕ}

/-- A neighbor of a site has a slot below its capacity. The strict inequality
uses `Finset.card_lt_card` with that neighbor as the omitted member. -/
theorem slot_lt (hw : w ∈ fan odd neg v) : slot odd neg v w < capacity v := by
  refine lt_of_lt_of_le (card_lt_card ?_) (fan_card_le odd neg v)
  exact (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨w, hw, by simp⟩

/-- For a neighbor in the fan, every larger key has a strictly larger slot.
This applies `Finset.card_lt_card` to the two strict initial segments. -/
theorem slot_lt_slot (hw : w ∈ fan odd neg v)
    (h : fanKey (pos odd v) (pos odd w) < fanKey (pos odd v) (pos odd u)) :
    slot odd neg v w < slot odd neg v u := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨w, mem_filter.mpr ⟨hw, h⟩, by simp⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 h⟩

end MetaMathlibExt.Complexity.NPComplete.CubicTile.Book
