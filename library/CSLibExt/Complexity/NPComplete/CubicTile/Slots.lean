/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Inside
import MathlibExt.NumberTheory.DivisorCountParity

/-!
# Intercell slots and boundary flags

The local flags record the existence of each of four pairs of intercell
slots. The flags suffice to determine which positions require fillers, even
though the partner of an occupied position can be in a different block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

variable {m n : ℕ} {x y : Coord m n} {p : Bool} {a b : ℕ}

/-- Consecutive blocks that lie in the same row, in spine order. -/
def Step (x y : Coord m n) : Prop := x.1 = y.1 ∧ rank x + 1 = rank y

/-- Consecutive blocks in one row are physical neighbors with the first to
the west in even rows and to the east in odd rows. -/
theorem step_iff : Step x y ↔
    (oddRow x = false ∧ East x y) ∨ (oddRow x = true ∧ East y x) := by
  constructor
  · rintro ⟨hr, he⟩
    have ho : oddRow y = oddRow x := by simp [oddRow, hr]
    rw [rank_eq, rank_eq, ho, hr] at he
    cases hx : oddRow x
    · left
      rw [hx] at he
      exact ⟨rfl, hr, by simp at he; omega⟩
    · right
      rw [hx] at he
      exact ⟨rfl, hr.symm, by simp at he; omega⟩
  · rintro (⟨ho, he⟩ | ⟨ho, he⟩)
    · exact ⟨he.1, by simpa [ho] using he.ranks.2⟩
    · exact ⟨he.1.symm, by simpa [he.ranks.1, ho] using he.ranks.2⟩

/-- The first slot pair has a neighbor exactly when there is a previous
block of the same row. -/
def Mode.incoming (z : Mode) : Bool := !(if z.odd then z.east else z.west)

/-- The last horizontal slot pair has a neighbor exactly when there is a
following block of the same row. -/
def Mode.outgoing (z : Mode) : Bool := !(if z.odd then z.west else z.east)

/-- A vertical seam exists on the specified page. A cell in an odd row
looks north on the upper page and south on the lower page. -/
def hasVertical (p : Bool) (x : Coord m n) : Bool :=
  if oddRow x = p then decide (0 < x.1.val) else decide (x.1.val + 1 < m)

/-- Layout flags of one physical cell in the padded mask. -/
def mode (bits : List Bool) (x : Coord m n) : Mode :=
  ⟨oddRow x, decide (x.2.val = 0), decide (x.2.val + 1 = n), flags n bits x.1.val x.2.val,
    hasVertical true x, hasVertical false x⟩

/-- A lower vertical seam is present precisely when the tail is paired with
another cell. -/
theorem mode_tails (bits : List Bool) (x : Coord m n) :
    (mode bits x).tails = true ↔ mate x ≠ x := by
  cases ho : oddRow x <;>
    simp only [mode, hasVertical, ho, mate, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, decide_eq_true_eq] <;>
    split <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

private theorem east_exists (x : Coord m n) :
    (∃ y, East x y) ↔ x.2.val + 1 ≠ n := by
  constructor
  · rintro ⟨y, _, h⟩
    omega
  · intro h
    exact ⟨(x.1, ⟨x.2.val + 1, by omega⟩), rfl, rfl⟩

private theorem west_exists (x : Coord m n) :
    (∃ y, East y x) ↔ x.2.val ≠ 0 := by
  constructor
  · rintro ⟨y, _, h⟩
    omega
  · intro h
    refine ⟨(x.1, ⟨x.2.val - 1, by omega⟩), rfl, ?_⟩
    dsimp
    omega

/-- The incoming flag of a physical cell detects the preceding block in the row. -/
theorem mode_incoming (bits : List Bool) (x : Coord m n) :
    (mode bits x).incoming = true ↔ ∃ y, Step y x := by
  have he (y : Coord m n) (h : East y x ∨ East x y) : oddRow y = oddRow x := by
    rcases h with h | h
    · exact h.ranks.1
    · exact h.ranks.1.symm
  have hh (y : Coord m n) : Step y x ↔ if oddRow x then East x y else East y x := by
    rw [step_iff]
    cases hx : oddRow x <;> simp <;> grind
  cases hx : oddRow x <;>
    simp [-Prod.exists, Mode.incoming, mode, hh, hx, east_exists, west_exists]

/-- The outgoing flag of a physical cell detects the next block in the row. -/
theorem mode_outgoing (bits : List Bool) (x : Coord m n) :
    (mode bits x).outgoing = true ↔ ∃ y, Step x y := by
  cases hx : oddRow x <;>
    simp [-Prod.exists, Mode.outgoing, mode, step_iff, hx, east_exists, west_exists]

/-- A vertical flag detects precisely the presence of a neighbor across the
specified page, with the first block always in the upper physical row. -/
theorem hasVertical_iff (p : Bool) (x : Coord m n) :
    hasVertical p x = true ↔
      (∃ y, South x y ∧ oddRow x = !p) ∨ (∃ y, South y x ∧ oddRow y = !p) := by
  constructor
  · unfold hasVertical
    split
    · rename_i ho
      intro hh
      have hx := of_decide_eq_true hh
      let y : Coord m n := (⟨x.1.val - 1, by omega⟩, x.2)
      have h : South y x := ⟨by simp [y]; omega, rfl⟩
      exact .inr ⟨y, h, by rw [h.ranks.2.2, ho]⟩
    · rename_i ho
      intro hh
      exact .inl ⟨(⟨x.1.val + 1, of_decide_eq_true hh⟩, x.2), ⟨rfl, rfl⟩, by grind⟩
  · rintro (⟨y, h, ho⟩ | ⟨y, h, ho⟩)
    · have := h.1
      simp [hasVertical, ho]
      omega
    · have := h.1
      have hx : oddRow x = p := by rw [h.ranks.2.2] at ho; simpa using ho
      simp [hasVertical, hx]
      omega

/-- The slots occupied by intercell links, as a function of the flags only. -/
def Reserved (z : Mode) (p : Bool) (a : ℕ) : Prop :=
  (p = true ∧ z.incoming = true ∧ (a = 2 ∨ a = 5)) ∨
  (p = true ∧ z.outgoing = true ∧ (a = 14 ∨ a = 17)) ∨
  ((if p then z.direct else z.tails) = true ∧
    (a = vertical p ∨ a = vertical p + 3))

private theorem mode_vertical (bits : List Bool) (x : Coord m n) (p : Bool) :
    (if p then (mode bits x).direct else (mode bits x).tails) = hasVertical p x := by
  cases p <;> rfl

/-- The local flags reserve the two slots of every link on its page. -/
theorem Link.reserved (h : Link p x a y b) (bits : List Bool) :
    Reserved (mode bits x) p a ∧ Reserved (mode bits y) p b := by
  cases h with
  | across hr h hi =>
    exact ⟨.inr (.inl ⟨rfl, (mode_outgoing ..).mpr ⟨y, hr, h⟩, by omega⟩),
      .inl ⟨rfl, (mode_incoming ..).mpr ⟨x, hr, h⟩, by omega⟩⟩
  | down h ho hi =>
    simp only [Reserved, mode_vertical, hasVertical_iff]
    exact ⟨.inr (.inr ⟨.inl ⟨y, h, ho⟩, by omega⟩),
      .inr (.inr ⟨.inr ⟨x, h, ho⟩, by omega⟩)⟩

/-- A slot is reserved exactly when some link starts or ends there. -/
theorem reserved_iff (bits : List Bool) (x : Coord m n) (p : Bool) (a : ℕ) :
    Reserved (mode bits x) p a ↔ ∃ y b, Link p x a y b ∨ Link p y b x a := by
  constructor
  · simp only [Reserved, mode_vertical, hasVertical_iff, mode_incoming, mode_outgoing]
    rintro (⟨rfl, ⟨y, hr, hs⟩, rfl | rfl⟩ | ⟨rfl, ⟨y, hr, hs⟩, rfl | rfl⟩ |
      ⟨⟨y, h, ho⟩ | ⟨y, h, ho⟩, hslot⟩)
    · exact ⟨y, _, .inr (.across (i := 1) hr hs le_rfl)⟩
    · exact ⟨y, _, .inr (.across (i := 0) hr hs (by decide))⟩
    · exact ⟨y, _, .inl (.across (i := 0) hr hs (by decide))⟩
    · exact ⟨y, _, .inl (.across (i := 1) hr hs le_rfl)⟩
    · rcases hslot with rfl | rfl
      · exact ⟨y, _, .inl (.down (i := 0) h ho (by decide))⟩
      · exact ⟨y, _, .inl (.down (i := 1) h ho le_rfl)⟩
    · rcases hslot with rfl | rfl
      · have ht := Link.down (p := p) (i := 1) h ho le_rfl
        rw [show vertical p + 3 - 3 * 1 = vertical p by omega] at ht
        exact ⟨y, _, .inr ht⟩
      · exact ⟨y, _, .inr (.down (i := 0) h ho (by decide))⟩
  · rintro ⟨y, b, h | h⟩
    · exact (h.reserved bits).1
    · exact (h.reserved bits).2

variable {z : Mode} {q : Bool}

/-- A reserved slot lies in its block and has a unique page. -/
theorem Reserved.bounds (h : Reserved z p a) : a < 1413 ∧ ∀ q, Reserved z q a → q = p := by
  refine ⟨?_, fun q h' => ?_⟩
  · cases p <;> simp [Reserved, vertical] at h <;> omega
  · cases p <;> cases q <;> simp [Reserved, vertical] at * <;> omega

/-- The two kinds of matching incidence cannot occupy the same slot. -/
theorem Inside.not_reserved (h : Inside z p a b) (q : Bool) : ¬Reserved z q a := by
  have := h.free
  cases q <;> simp [Reserved, vertical] <;> omega

/-- Slots occupied on a page, including the slots with partners in another block. -/
def Used (z : Mode) (p : Bool) (a : ℕ) : Prop :=
  Reserved z p a ∨ ∃ b, Inside z p a b

/-- Each occupied slot lies within the block and is occupied on just one page. -/
theorem Used.bounds (h : Used z p a) : a < 1413 ∧ ∀ q, Used z q a → q = p := by
  rcases h with h | ⟨b, h⟩
  · refine ⟨h.bounds.1, fun q h' => ?_⟩
    rcases h' with hr | ⟨c, hc⟩
    · exact h.bounds.2 q hr
    · exact (hc.not_reserved _ h).elim
  · have hs := h.bounds.1
    refine ⟨by unfold InternalSlot at hs; split at hs <;> omega, fun q h' => ?_⟩
    rcases h' with hr | ⟨c, hc⟩
    · exact (h.not_reserved _ hr).elim
    · exact (hc.unique h).1

open Classical in
/-- The occupied slots of a block. -/
noncomputable def occupied (z : Mode) : Finset ℕ :=
  (Finset.range 1413).filter fun a => ∃ p, Used z p a

/-- The range restriction in `occupied` follows from the matching bounds. -/
theorem mem_occupied : a ∈ occupied z ↔ ∃ p, Used z p a := by
  classical
  rw [occupied, Finset.mem_filter]
  exact ⟨And.right, fun ⟨p, h⟩ => ⟨Finset.mem_range.mpr h.bounds.1, p, h⟩⟩

-- Count the external slots by pairing the two slots of each seam locally.
private def flipSlot (a : ℕ) : ℕ :=
  if a ∈ [2, 8, 14, 1407] then a + 3 else a - 3

private theorem reserved_flip (h : Reserved z p a) :
    Reserved z p (flipSlot a) ∧ flipSlot (flipSlot a) = a ∧ flipSlot a ≠ a := by
  rcases h with ⟨rfl, hi, rfl | rfl⟩ | ⟨rfl, ho, rfl | rfl⟩ | ⟨hv, hs⟩
  · simp [Reserved, flipSlot, hi]
  · simp [Reserved, flipSlot, hi]
  · simp [Reserved, flipSlot, ho]
  · simp [Reserved, flipSlot, ho]
  · cases p <;> rcases hs with rfl | rfl <;> simp_all [Reserved, vertical, flipSlot]

open Classical in
private noncomputable def partner (z : Mode) (a : ℕ) : ℕ :=
  if h : ∃ b p, Inside z p a b then h.choose else flipSlot a

private theorem inside_partner (h : Inside z p a b) : partner z a = b := by
  have ht : ∃ c q, Inside z q a c := ⟨b, p, h⟩
  rw [partner, dite_eq_left ht]
  exact (ht.choose_spec.choose_spec.unique h).2

private theorem reserved_partner (h : Reserved z p a) : partner z a = flipSlot a := by
  have ht : ¬∃ c q, Inside z q a c := by
    rintro ⟨c, q, hq⟩
    exact hq.not_reserved p h
  rw [partner, dite_eq_right ht]

/-- Each block has an even number of occupied slots. Apply
`Finset.even_card_of_involution` to the internal partners together with
the local pairing of the two reserved slots at each seam. -/
theorem occupied_even (z : Mode) : Even (occupied z).card := by
  have ht (a : ℕ) (ha : a ∈ occupied z) :
      partner z a ∈ occupied z ∧ partner z (partner z a) = a ∧ partner z a ≠ a := by
    obtain ⟨p, h | ⟨b, h⟩⟩ := mem_occupied.mp ha
    · obtain ⟨hf, he, hn⟩ := reserved_flip h
      rw [reserved_partner h, reserved_partner hf]
      exact ⟨mem_occupied.mpr ⟨p, .inl hf⟩, he, hn⟩
    · rw [inside_partner h, inside_partner h.symm]
      exact ⟨mem_occupied.mpr ⟨p, .inr ⟨a, h.symm⟩⟩, rfl, h.bounds.2.2.symm⟩
  exact Finset.even_card_of_involution (f := partner z) (fun a h => (ht a h).1)
    (fun a h => (ht a h).2.1) (fun a h => (ht a h).2.2)

end MetaMathlibExt.Complexity.NPComplete.CubicTile
