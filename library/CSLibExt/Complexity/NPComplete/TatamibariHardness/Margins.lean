/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Encoding

/-!
# Closing the outside edges of a Tatamibari board

A strip on each side isolates the internal tiles from the two outside ends of
every row of cuts. A solution still has to meet every gap of the internal tiles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- Insert a strip of margin tiles on either side of a block. -/
def frame (p : Block) (a b : ℕ) : Shape :=
  if b = 0 ∨ p.width < b then .margin else p.cell a (b - 1)

/-- The instance of the puzzle given by a block with both margin strips. -/
def enclosed (p : Block) := render p.height (p.width + 2) p.frame

variable {p : Block} {u v : Contacts} {R : Contacts → Contacts → Prop}

private def Fill.painting (f : p.Fill u v) : Painting p.height (p.width + 2) p.frame where
  tile a b := if b = 0 ∨ p.width < b then .margin else f.tile a (b - 1)
  shape := by
    intro a ha b hb
    unfold frame
    split
    · rfl
    · exact f.shape _ ha _ (by omega)
  horizontal := by
    intro a ha b hb
    by_cases h : b = 0
    · subst b
      by_cases e : p.width = 0
      · simp [e, Stamp.left, Stamp.right]
      · simpa [show ¬p.width < 1 by omega, Stamp.right] using (f.west a ha (by omega)).symm
    by_cases e : p.width = b
    · subst b
      simpa [h, Stamp.left] using f.east a ha (by omega)
    simpa [h, show ¬p.width < b by omega, show ¬p.width < b + 1 by omega,
      Nat.sub_add_cancel (show 1 ≤ b by omega)] using f.horizontal a ha (b - 1) (by omega)
  vertical := by
    intro a ha b hb
    split
    · rfl
    · exact f.vertical a ha _ (by omega)
  margins := by
    intro a ha
    simp

/-- Enclosing a block realizing a contact relation gives a well-formed puzzle.
It is feasible exactly when some pair of contact lists satisfies that relation. -/
theorem Realizes.enclosed_iff (hp : p.Realizes R) :
    WellFormed p.enclosed ∧ (TatamibariFeasible p.enclosed ↔ ∃ u v, R u v) := by
  have l := render_layout hp.positive (show 0 < p.width + 2 by omega) p.frame
  refine ⟨l.wellFormed, ?_, ?_⟩
  · intro h
    obtain ⟨s⟩ := (l.dense.feasible_iff_cuts l.wellFormed).mp h
    have hmatch : p.Matches s.slots 0 26 := by
      intro a ha b hb y hy
      have e := l.hits s ha (b := b + 1) (by omega) hy
      simpa [frame, show ¬p.width < b + 1 by omega, show 26 * (b + 1) = 26 + 26 * b by omega]
        using e
    obtain ⟨i, o, hio, _, _⟩ := hp.sound _ _ _ hmatch
    exact ⟨i, o, hio⟩
  · rintro ⟨i, o, hio⟩
    obtain ⟨f⟩ := hp.complete i o hio
    exact f.painting.feasible l

/-- A board enclosed between margin strips gives a well-formed puzzle. It is feasible
exactly when a common length-`n` assignment satisfies all `m` sweeps. -/
theorem board_enclosed (n : ℕ) (p : ℕ → ℕ → Option Bool) (m : ℕ) :
    WellFormed (board n p m).enclosed ∧
      (TatamibariFeasible (board n p m).enclosed ↔
        ∃ v : List Bool, v.length = n ∧ ∀ i < m, accumulate (p i) 0 false v) := by
  obtain ⟨hw, hf⟩ := (board_drives n p m).realizes.enclosed_iff
  refine ⟨hw, hf.trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, v, hv, _, _⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, _, v, hv, rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
