/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Clause

/-!
# Two-row wires

Two consecutive rows with aligned binary gaps have opposite offsets. The offsets in
each row can only increase to the right, so both are constant on any common run.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Slots

/-- The occupied slot of the pair starting at column `x` is at the offset given by `b`. -/
def Signal (s : Slots) (r x : ℕ) (b : Bool) : Prop :=
  s.hit r (x + b.toNat)

/-- A bit in two consecutive rows, with the lower offset inverted. -/
def Pair (s : Slots) (r x : ℕ) (b : Bool) : Prop :=
  s.Signal r x b ∧ s.Signal (r + 1) x (!b)

variable {s : Slots} {r x : ℕ} {a b : Bool}

/-- Adjacent rows using the same pair of slots have complementary offsets. -/
theorem Signal.next (ha : s.Signal r x a) (hb : s.Signal (r + 1) x b) : b = !a := by
  have : b ≠ a := by
    rintro rfl
    exact s.vertical r _ ha hb
  cases a <;> cases b <;> simp_all

/-- When an inverted output meets a non-inverted input one row below, the bits agree. -/
theorem Signal.join (ha : s.Signal r x (!a)) (hb : s.Signal (r + 1) x b) : a = b := by
  simpa using (ha.next hb).symm

/-- Two horizontally adjacent pairs of complementary signals transmit the same bit. -/
theorem Pair.join (ha : s.Pair r x a) (hb : s.Pair r (x + 2) b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (s.horizontal (r + 1) (x + 1) ha.2 hb.2).elim
  · exact (s.horizontal r (x + 1) ha.1 hb.1).elim
  · rfl

private theorem read_gap (h : ∃ z < 2, s.hit r (x + z)) : ∃ b, s.Signal r x b := by
  obtain ⟨z, hz, hit⟩ := h
  rcases show z = 0 ∨ z = 1 by omega with rfl | rfl
  · exact ⟨false, hit⟩
  · exact ⟨true, hit⟩

private theorem read_pair (h : ∃ z < 2, s.hit r (x + z))
    (g : ∃ z < 2, s.hit (r + 1) (x + z)) : ∃ b, s.Pair r x b := by
  obtain ⟨a, ha⟩ := read_gap h
  obtain ⟨b, hb⟩ := read_gap g
  exact ⟨a, ha, ha.next hb ▸ hb⟩

/-- On two consecutive rows with `n + 1` aligned binary gaps, every gap carries the
same bit, with inverted offset on the lower row. -/
theorem wire {n : ℕ} (h : s.Hits r x (List.replicate (n + 1) 2))
    (g : s.Hits (r + 1) x (List.replicate (n + 1) 2)) :
    ∃ b, ∀ j ≤ n, s.Pair r (x + 2 * j) b := by
  induction n generalizing x with
  | zero =>
    rw [List.replicate_succ, Hits] at h g
    obtain ⟨b, hb⟩ := read_pair h.1 g.1
    exact ⟨b, by simpa using hb⟩
  | succ n ih =>
    rw [List.replicate_succ, Hits] at h g
    obtain ⟨b, hb⟩ := ih h.2 g.2
    obtain ⟨a, ha⟩ := read_pair h.1 g.1
    have eq := ha.join (hb 0 (by omega))
    subst a
    refine ⟨b, ?_⟩
    rintro (_ | j) hj
    · exact ha
    · rw [show x + 2 * (j + 1) = x + 2 + 2 * j by omega]
      exact hb j (by omega)

/-- Gaps of one of the two middle rows of a bar, extending its seven central
binary gaps to the left and right sides selected by the flags. -/
def barGaps (left right : Bool) : List ℕ :=
  (if left then [2, 2, 2] else [3, 3]) ++ List.replicate 7 2 ++
    (if right then [2, 2, 2] else [3, 3])

/-- Two aligned bar rows carry a common bit at their center and each enabled side. -/
theorem bar {left right : Bool} (h : s.Hits r x (barGaps left right))
    (g : s.Hits (r + 1) x (barGaps left right)) :
    ∃ b, s.Pair r (x + 12) b ∧ (left → s.Pair r x b) ∧ (right → s.Pair r (x + 24) b) := by
  cases left <;> cases right
  · obtain ⟨b, hb⟩ := wire (n := 6) (x := x + 6)
      ((s.hits_append _ _ (List.replicate 7 2) [3, 3]).mp h.2.2).1
      ((s.hits_append _ _ (List.replicate 7 2) [3, 3]).mp g.2.2).1
    exact ⟨b, hb 3 (by decide), by simp, by simp⟩
  · obtain ⟨b, hb⟩ := wire (n := 9) (x := x + 6) (r := r) (s := s) h.2.2 g.2.2
    exact ⟨b, hb 3 (by decide), by simp, fun _ => hb 9 (by decide)⟩
  · obtain ⟨b, hb⟩ := wire (n := 9) (x := x) (r := r)
      ((s.hits_append _ _ (List.replicate 10 2) [3, 3]).mp h).1
      ((s.hits_append _ _ (List.replicate 10 2) [3, 3]).mp g).1
    exact ⟨b, hb 6 (by decide), fun _ => hb 0 (by decide), by simp⟩
  · obtain ⟨b, hb⟩ := wire (n := 12) (x := x) (r := r) (s := s) h g
    exact ⟨b, hb 6 (by decide), fun _ => hb 0 (by decide), fun _ => hb 12 (by decide)⟩

/-- One row of a vertical wire, with a single binary gap starting at slot 12. -/
def legGaps : List ℕ := [3, 3, 3, 3, 2, 3, 3, 3, 3]

/-- Each row of the vertical wire has a signal in its center pair of slots. -/
theorem leg (h : s.Hits r x legGaps) : ∃ b, s.Signal r (x + 12) b :=
  read_gap h.2.2.2.2.1

/-- Across eight successive rows of a vertical wire the last offset is the
complement of the first. -/
theorem vertical_wire (h : ∀ j < 8, s.Hits (r + j) x legGaps) :
    ∃ b, s.Signal r (x + 12) b ∧ s.Signal (r + 7) (x + 12) (!b) := by
  obtain ⟨b, hb⟩ := leg (h 0 (by decide))
  have step (j : ℕ) (hj : j + 1 < 8) (a : Bool)
      (ha : s.Signal (r + j) (x + 12) a) : s.Signal (r + j + 1) (x + 12) (!a) := by
    obtain ⟨c, hc⟩ := leg (h (j + 1) hj)
    exact ha.next hc ▸ hc
  have two (j : ℕ) (hj : j + 2 < 8) (ha : s.Signal (r + j) (x + 12) b) :
      s.Signal (r + j + 2) (x + 12) b := by
    simpa only [Nat.add_assoc, Bool.not_not] using step (j + 1) hj _ (step j (by omega) _ ha)
  have h₂ := two 0 (by decide) hb
  have h₄ := two 2 (by decide) h₂
  have h₆ := two 4 (by decide) h₄
  exact ⟨b, hb, step 6 (by decide) _ h₆⟩

/-- The upper eight rows of a bar tile with a north port transmit its central bit
to the top boundary. -/
theorem Pair.north (p : s.Pair (r + 8) (x + 12) b)
    (h : ∀ j < 8, s.Hits (r + j) x legGaps) : s.Signal r (x + 12) b := by
  obtain ⟨a, ha, ha'⟩ := vertical_wire h
  exact ha'.join p.1 ▸ ha

/-- The lower eight rows of a bar tile with a south port transmit the complement
of its central bit to the bottom boundary. -/
theorem Pair.south (p : s.Pair (r + 8) (x + 12) b)
    (h : ∀ j < 8, s.Hits (r + 10 + j) x legGaps) :
    s.Signal (r + 17) (x + 12) (!b) := by
  obtain ⟨a, ha, ha'⟩ := vertical_wire h
  exact (p.2.join ha).symm ▸ ha'

/-- The nine rows of a south-facing literal carry the same inverted signal
at the edge next to the clause and at the bottom. -/
theorem south_literal (h : ∀ j < 9, s.Hits (r + 9 + j) x legGaps) :
    ∃ b, s.Signal (r + 9) (x + 12) (!b) ∧ s.Signal (r + 17) (x + 12) (!b) := by
  obtain ⟨a, ha⟩ := leg (h 0 (by decide))
  obtain ⟨b, hb, hb'⟩ := vertical_wire (r := r + 10) (x := x) (s := s)
    (fun j hj => by rw [show r + 10 + j = r + 9 + (1 + j) by omega]; exact h (1 + j) (by omega))
  have eq : a = !b := by simp [ha.next hb]
  exact ⟨b, eq ▸ ha, hb'⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Slots
