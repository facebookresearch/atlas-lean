/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.CaptureProperties

@[expose] public section

/-! A first static lemma: an actual chain with two surrounded empty points
survives an opponent placement and enemy capture. This is not yet the general
pure-eye mop-up theorem. The geometric argument was compared with Apache-2.0
H0mework TwoEyePreservation at revision 5190af978f01c121d50244e34ce538c3b5054f44;
this is a new proof against our rectangular engine. -/
namespace Go.TwoEyes
variable {rows cols : Nat}

structure Geometry (rows cols : Nat) where
  seed : Point rows cols
  core : Finset (Point rows cols)
  eye₁ : Point rows cols
  eye₂ : Point rows cols
  distinct : eye₁ ≠ eye₂
  boundary₁ : ∀ p, Adjacent eye₁ p → p ∈ core
  boundary₂ : ∀ p, Adjacent eye₂ p → p ∈ core
  neighbor₁ : ∃ p, Adjacent eye₁ p
  neighbor₂ : ∃ p, Adjacent eye₂ p

def Holds (g : Geometry rows cols) (color : Color) (b : Board rows cols) : Prop :=
  b g.seed = some color ∧ g.core ⊆ b.component g.seed ∧
    b g.eye₁ = none ∧ b g.eye₂ = none

/-- At most one of the two distinct eyes is filled by a single placement. -/
theorem liberty_after_opponent {g : Geometry rows cols} {color : Color}
    {b : Board rows cols} (holds : Holds g color b) (played : Point rows cols)
    (empty : b played = none) :
    ((b.set played (some color.other)).liberties
      ((b.set played (some color.other)).component g.seed)).Nonempty := by
  rw [Board.component_set_opponent holds.1 empty]
  by_cases first : g.eye₁ = played
  · obtain ⟨stone, adjacent⟩ := g.neighbor₂
    refine ⟨g.eye₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      stone, holds.2.1 (g.boundary₂ stone adjacent), adjacent_symm adjacent⟩⟩
    have different : g.eye₂ ≠ played := by intro h; exact g.distinct (first.trans h.symm)
    simpa [Board.set, different] using holds.2.2.2
  · obtain ⟨stone, adjacent⟩ := g.neighbor₁
    refine ⟨g.eye₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      stone, holds.2.1 (g.boundary₁ stone adjacent), adjacent_symm adjacent⟩⟩
    simpa [Board.set, first] using holds.2.2.1

/-- This statement includes the engine's actual enemy-capture operation. -/
theorem seed_survives_capture {g : Geometry rows cols} {color : Color}
    {b : Board rows cols} (holds : Holds g color b) (played : Point rows cols)
    (empty : b played = none) :
    let placed := b.set played (some color.other)
    (placed.erase (placed.capturedBy color.other played)) g.seed = some color := by
  have retained := Board.not_capturedBy_of_liberty
    (mover := color.other) (played := played) (liberty_after_opponent holds played empty)
  have different : g.seed ≠ played := by
    intro equal
    have incompatible := holds.1
    rw [equal, empty] at incompatible
    cases incompatible
  dsimp only
  rw [Board.erase, ite_eq_right retained]
  simp [Board.set, different, holds.1]

end Go.TwoEyes
