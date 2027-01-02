/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.WordMove

/-!
# Signed word compaction and staged heap representation

This is an original mathematical formalization by Jincheng Guu, aided by Codex.
It models the predecrement move loop and the already adjusted scratch-cell representation.
It preserves explicit overlap direction, RAM bounds, integer bounds and staged-layout premises.
Establishing that recursive collection produces this layout remains a separate obligation.

Motivation: Justine Alexandra Roberts Tunney, Sector Lisp, `lisp.c`, lines 43–48, 162–179,
and 220–241 at the following pinned source (ISC license):
https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/lisp.c
-/
@[expose] public section

/-! The physical layout bridge for the C GC epilogue. Each logical cons occupies
two negative-addressed words. Scratch fields already contain the adjusted final
pointers, exactly the format expected from Gc's `Cons(...) + k` return values.
The remaining recursive-Gc obligation is to establish this staged layout and
restricted representation; no claim about C parsing or ISA execution is made. -/
namespace Cslib.GarbageCollection.RecursiveCopying.WordStaging

/-- The negative word frontier occupied by `n` two-word cells. -/
def frontier (n : Nat) : Int := -2 * (n : Int)
/-- The negative car-word address of logical cell `a`. -/
def cellAddress (a : Nat) : Int := -2 * ((a : Int) + 1)

/-- Encode atoms as nonnegative integers and cells by their negative car-word addresses. -/
def encodePtr : Ptr → Int
  | .atom s => s
  | .cell a => cellAddress a

/-- Old cell indices retain identity; scratch indices are moved to the old mark. -/
def renumber (mark base : Nat) (a : Nat) : Nat :=
  if a < mark then a else mark + (a - base)

/-- Renumbering fixes every cell below the saved mark. -/
theorem renumber_old (mark base a : Nat) (ha : a < mark) : renumber mark base a = a := by
  simp [renumber, ha]

/-- If the scratch region follows the mark, its cell `base + i` moves to `mark + i`. -/
theorem renumber_scratch (mark base i : Nat) (order : mark ≤ base) :
    renumber mark base (base + i) = mark + i := by
  have ha : ¬ base + i < mark := by omega
  simp [renumber, ha]

/-- Every encoded cell address is strictly negative. -/
theorem cellAddress_negative (a : Nat) : cellAddress a < 0 := by
  unfold cellAddress
  omega

/-- The C `x < A` test is exactly the abstract new-cell test. -/
theorem new_cell_test (a mark : Nat) : cellAddress a < frontier mark ↔ mark ≤ a := by
  unfold cellAddress frontier
  omega

/-- Gc returns the eventual destination pointer, not the scratch address. -/
theorem preadjust_pointer (mark base i : Nat) :
    cellAddress (base + i) + (frontier mark - frontier base) = cellAddress (mark + i) := by
  simp only [cellAddress, frontier, Int.natCast_add]
  omega

/-- Cell `base + i` starts two words per cell below the scratch frontier. -/
theorem cellAddress_offset (base i : Nat) :
    cellAddress (base + i) = frontier base - 2 * (i + 1 : Nat) := by
  simp only [cellAddress, frontier, Int.natCast_add]
  omega

/-- Structural representation restricted to old and copied scratch cells.
Discarded evaluation cells in [mark, base) are excluded from this relation. -/
inductive RegionRep (h : Heap) (mark base count : Nat) : Ptr → Value → Prop where
  | atom (s) : RegionRep h mark base count (.atom s) (.atom s)
  | old {a p q x y} : a < mark → h a = some (p, q) →
      RegionRep h mark base count p x → RegionRep h mark base count q y →
      RegionRep h mark base count (.cell a) (.cons x y)
  | scratch {i p q x y} : i < count → h (base + i) = some (p, q) →
      RegionRep h mark base count p x → RegionRep h mark base count q y →
      RegionRep h mark base count (.cell (base + i)) (.cons x y)

/-- Restricting represented addresses retains the ordinary finite-tree representation. -/
theorem RegionRep.toRepresents {h : Heap} {mark base count p v}
    (hv : RegionRep h mark base count p v) : Represents h p v := by
  induction hv with
  | atom s => exact .atom s
  | old _ hc _ _ ihp ihq => exact .cons hc ihp ihq
  | scratch _ hc _ _ ihp ihq => exact .cons hc ihp ihq

/-- Physical staging format. New cells are stored in the scratch segment, but
all their word values encode references to the final compacted layout. -/
def StagedLayout (m : Memory) (h : Heap) (mark base count : Nat) : Prop :=
  (∀ a p q, a < mark → h a = some (p, q) →
    m (cellAddress a) = encodePtr (mapPtr (renumber mark base) p) ∧
    m (cellAddress a + 1) = encodePtr (mapPtr (renumber mark base) q)) ∧
  (∀ i p q, i < count → h (base + i) = some (p, q) →
    m (cellAddress (base + i)) = encodePtr (mapPtr (renumber mark base) p) ∧
    m (cellAddress (base + i) + 1) = encodePtr (mapPtr (renumber mark base) q))

/-- C-facing tree semantics, directly reading car/cdr at x and x+1. -/
inductive CRepresents (m : Memory) : Int → Value → Prop where
  | atom (s : Nat) : CRepresents m s (.atom s)
  | cons {a x y} : a < 0 → CRepresents m (m a) x →
      CRepresents m (m (a + 1)) y → CRepresents m a (.cons x y)

/-- The move leaves both fields of every old cell below the mark unchanged. -/
theorem move_old_fields (count : Nat) (m : Memory) (mark base a : Nat) (ha : a < mark) :
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress a) =
      m (cellAddress a) ∧
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress a + 1) =
      m (cellAddress a + 1) := by
  have hb : frontier mark ≤ cellAddress a := by unfold frontier cellAddress; omega
  constructor
  · exact move_frame _ _ _ _ _ (by omega)
  · exact move_frame _ _ _ _ _ (by omega)

/-- With `mark ≤ base` and `i < count`, both scratch fields reach their final cell addresses. -/
theorem move_scratch_fields (count : Nat) (m : Memory) (mark base i : Nat)
    (order : mark ≤ base) (hi : i < count) :
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress (mark + i)) =
      m (cellAddress (base + i)) ∧
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress (mark + i) + 1) =
      m (cellAddress (base + i) + 1) := by
  have ho : frontier base ≤ frontier mark := by unfold frontier; omega
  simpa only [cellAddress_offset] using move_pair count m (frontier mark) (frontier base) ho i hi

/-- Semantic correctness of the actual two-word predecrement epilogue under
an explicit staging-layout invariant. It allows overlapping source and target. -/
theorem staging_preserves (m : Memory) (h : Heap) (mark base count : Nat)
    (order : mark ≤ base) (layout : StagedLayout m h mark base count)
    {p v} (hv : RegionRep h mark base count p v) :
    CRepresents (move (2 * count) m (frontier mark) (frontier base)).memory
      (encodePtr (mapPtr (renumber mark base) p)) v := by
  induction hv with
  | atom s => exact .atom s
  | @old a p q x y ha hc hp hq ihp ihq =>
    simp only [mapPtr, encodePtr, renumber_old mark base a ha]
    have fields := layout.1 a p q ha hc
    have moved := move_old_fields count m mark base a ha
    apply CRepresents.cons (cellAddress_negative a)
    · rw [moved.1, fields.1]
      exact ihp
    · rw [moved.2, fields.2]
      exact ihq
  | @scratch i p q x y hi hc hp hq ihp ihq =>
    simp only [mapPtr, encodePtr, renumber_scratch mark base i order]
    have fields := layout.2 i p q hi hc
    have moved := move_scratch_fields count m mark base i order hi
    apply CRepresents.cons (cellAddress_negative (mark + i))
    · rw [moved.1, fields.1]
      exact ihp
    · rw [moved.2, fields.2]
      exact ihq

/-- Concrete capacity condition for the C RAM array: 8192 cons cells fit in
its negative half. Scratch usage includes both input cells and expanded copies. -/
theorem staging_ram_bounds (mark base count : Nat) (order : mark ≤ base)
    (capacity : base + count ≤ 8192) (i : Nat) (hi : i < 2 * count) :
    (-16384 ≤ frontier base - (i + 1 : Nat) ∧ frontier base - (i + 1 : Nat) < 16384) ∧
    (-16384 ≤ frontier mark - (i + 1 : Nat) ∧ frontier mark - (i + 1 : Nat) < 16384) := by
  apply move_access_bounds (2 * count) (frontier mark) (frontier base) (-16384) 16384 _ _ _ i hi
  · unfold frontier
    omega
  · unfold frontier
    simp only [Int.natCast_mul]
    omega
  · unfold frontier
    omega
/-- The signed 32-bit integer range, used as an explicit arithmetic obligation. -/
def Int32Safe (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

/-- With ordered regions and at most 8192 cells, the listed frontiers, adjustment,
scratch address and adjusted address lie within the signed 32-bit integer range. -/
theorem staging_int32_safe (mark base count i : Nat) (order : mark ≤ base)
    (capacity : base + count ≤ 8192) (hi : i < count) :
    Int32Safe (frontier mark) ∧ Int32Safe (frontier base) ∧
    Int32Safe (frontier (base + count)) ∧
    Int32Safe (frontier mark - frontier base) ∧
    Int32Safe (cellAddress (base + i)) ∧
    Int32Safe (cellAddress (base + i) + (frontier mark - frontier base)) := by
  unfold Int32Safe frontier cellAddress
  simp only [Int.natCast_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

end Cslib.GarbageCollection.RecursiveCopying.WordStaging
