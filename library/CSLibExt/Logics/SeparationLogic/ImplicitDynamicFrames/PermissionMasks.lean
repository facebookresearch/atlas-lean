/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Interval.Set.Defs

/-!
# Permission masks and fractional heaps

The two splitting relations have independent definitions. A mask split accounts only for
fractions; a partial heap split must also preserve both pieces' values. Restriction transports
splits in both directions, without a finiteness condition on the locations in use.

## References

* [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and Implicit
  Dynamic Frames* (ECOOP 2011, Definitions 1–2 and 6–8)][parkinson2011relationship]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.ImplicitDynamicFrames

/-- A value is an object identifier from `O`, an integer, or null. -/
inductive Value (O : Type*) where
  | obj (i : O)
  | int (n : ℤ)
  | null

/-- A total heap gives a value at every pair of an object identifier and a field identifier. -/
abbrev Heap (O F : Type*) := O × F → Value O

/-- A permission mask assigns each object-field pair a rational in `[0, 1]`, without a
finiteness constraint. Zero denotes absence of permission.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definitions 6–8)][parkinson2011relationship]
(not read; unverified). -/
abbrev Mask (O F : Type*) := O × F → Set.Icc (0 : ℚ) 1

/-- A share carried by an occupied cell is rational, strictly positive and at most one. -/
abbrev Share := Set.Ioc (0 : ℚ) 1

/-- A fractional heap is an arbitrary partial map from object-field pairs to values paired
with positive shares. Its domain need not be finite.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definition 2)][parkinson2011relationship]
(not read; unverified). -/
abbrev FracHeap (O F : Type*) := O × F → Option (Value O × Share)

variable {O F : Type*}

/-- The empty mask assigns zero to every location. -/
def Mask.empty : Mask O F := fun _ => ⟨0, le_rfl, zero_le_one⟩

/-- Two masks are compatible when their fractions sum to at most one at every location. -/
def Mask.Compatible (a b : Mask O F) : Prop := ∀ l, (a l).val + (b l).val ≤ 1

/-- `Join a b m` means that the pointwise sum of `a` and `b` is `m`. The sum must therefore
stay within the mask bound at every location. -/
def Mask.Join (a b m : Mask O F) : Prop := ∀ l, (a l).val + (b l).val = (m l).val

/-- Two masks have a sum mask exactly when they are compatible. -/
theorem Mask.exists_join_iff (a b : Mask O F) : (∃ m, a.Join b m) ↔ a.Compatible b := by
  constructor
  · rintro ⟨m, h⟩ l
    exact (h l).le.trans (m l).property.2
  · intro h
    exact ⟨fun l => ⟨_, add_nonneg (a l).property.1 (b l).property.1, h l⟩, fun _ => rfl⟩

/-- Agreement on `m` requires equal heap values wherever `m` is strictly positive. -/
def Agree (H K : Heap O F) (m : Mask O F) : Prop := ∀ l, 0 < (m l).val → H l = K l

/-- Restricting `H` to `m` records `(H l, m l)` at each positively permitted location `l`
and leaves all other locations absent.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definitions 6–8)][parkinson2011relationship]
(not read; unverified). -/
def restrict (H : Heap O F) (m : Mask O F) : FracHeap O F := fun l =>
  if h : 0 < (m l).val then some (H l, ⟨_, h, (m l).property.2⟩) else none

/-- The mask of a partial heap reads the stored fraction, using zero at absent locations. -/
def FracHeap.mask (h : FracHeap O F) : Mask O F := fun l =>
  match h l with
  | none => Mask.empty l
  | some (_, q) => ⟨q.val, q.property.1.le, q.property.2⟩

/-- Complete a partial heap by putting null at each missing location and keeping all values
at occupied locations. -/
def FracHeap.total (h : FracHeap O F) : Heap O F := fun l =>
  match h l with
  | none => .null
  | some (v, _) => v

/-- `Join a b c` means that at every location the shares in `a` and `b` (zero for absence)
sum to the share in `c` and each present input supplies the value in `c`. Thus overlapping
entries must agree and their shares cannot sum to more than one. -/
def FracHeap.Join (a b c : FracHeap O F) : Prop :=
  a.mask.Join b.mask c.mask ∧ Agree c.total a.total a.mask ∧ Agree c.total b.total b.mask

/-- Restricting to a mask recovers exactly that mask as the partial heap's shares. -/
@[simp] theorem mask_restrict (H : Heap O F) (m : Mask O F) : (restrict H m).mask = m := by
  funext l
  apply Subtype.ext
  by_cases hl : 0 < (m l).val
  · simp [FracHeap.mask, restrict, hl]
  · simpa [FracHeap.mask, restrict, hl, Mask.empty] using
      le_antisymm (m l).property.1 (le_of_not_gt hl)

/-- Completing a restriction gives back the original values at every positive share. -/
theorem total_restrict (H : Heap O F) (m : Mask O F) : Agree (restrict H m).total H m := by
  intro l hl
  simp [FracHeap.total, restrict, hl]

/-- Restricting the null completion of a partial heap to its own mask gives that heap. -/
@[simp] theorem FracHeap.restrict_total (h : FracHeap O F) : restrict h.total h.mask = h := by
  funext l
  cases hl : h l with
  | none =>
    have hm : (h.mask l).val = 0 := by simp [mask, hl, Mask.empty]
    simp [restrict, hm]
  | some p =>
    have hm : (h.mask l).val = p.2.val := by simp [mask, hl]
    simp [restrict, total, hl, hm, p.2.property.1]

/-- Two total heaps restrict to the same partial heap at a fixed mask exactly when they agree
at every positively permitted location. -/
theorem restrict_eq_iff (H K : Heap O F) (m : Mask O F) : restrict H m = restrict K m ↔
    Agree H K m := by
  constructor
  · intro h l hl
    simpa [restrict, hl] using congrFun h l
  · intro h
    funext l
    simp only [restrict]
    split
    · rw [h l (by assumption)]
    · rfl

/-- The left summand's permission at each location is at most that of the sum. -/
theorem Mask.Join.le_left {a b m : Mask O F} (h : a.Join b m) (l : O × F) :
    (a l).val ≤ (m l).val := (le_add_of_nonneg_right (b l).property.1).trans (h l).le

/-- A mask sum is unchanged when the summands are exchanged. -/
theorem Mask.Join.comm {a b m : Mask O F} (h : a.Join b m) : b.Join a m :=
  fun l => (add_comm _ _).trans (h l)

/-- Two partial heaps join to the restriction of `H` to `m` exactly when their masks sum to
`m` and each heap is the restriction of `H` to its own mask. -/
theorem join_restrict_iff (a b : FracHeap O F) (H : Heap O F) (m : Mask O F) :
    a.Join b (restrict H m) ↔
      a.mask.Join b.mask m ∧ restrict H a.mask = a ∧ restrict H b.mask = b := by
  have piece (x : FracHeap O F) (hle : ∀ l, (x.mask l).val ≤ (m l).val) :
      Agree (restrict H m).total x.total x.mask ↔ restrict H x.mask = x := by
    rw [← restrict_eq_iff, FracHeap.restrict_total,
      (restrict_eq_iff _ H x.mask).mpr (fun l hl => total_restrict H m l (hl.trans_le (hle l)))]
  rw [FracHeap.Join, mask_restrict]
  exact and_congr_right fun h => and_congr (piece a h.le_left) (piece b h.comm.le_left)

/-- Restricting one total heap to two masks and a proposed sum turns a mask split into a
partial heap split and reflects it back. -/
theorem restrict_join_iff (H : Heap O F) (a b m : Mask O F) :
    (restrict H a).Join (restrict H b) (restrict H m) ↔ a.Join b m := by
  simp [join_restrict_iff]

end Cslib.ImplicitDynamicFrames
