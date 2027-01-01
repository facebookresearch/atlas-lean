/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.ReversalBallGenerators

/-! # Tests for the generators of interval-reversal balls -/

open ReversalPattern
open Cslib.Bioinformatics.Rearrangement.SortingByReversals (USortableIn)

-- An interior reversal sorts 1,3,2,4; the covering generator has only three entries.
example : ∃ p : Peg, p.size = 3 ∧ p.InGrid (Equiv.swap (1 : Fin 4) 2) ∧
    Maximal (fun q : Peg => q.Clean ∧ q.InBall .interval 1) p := by
  let σ := Equiv.swap (1 : Fin 4) 2
  obtain ⟨G, hm, hs, hc⟩ := interval_generators 1 (by decide)
  have sortable : USortableIn 1 4 [1, 3, 2, 4] :=
    .step 0 4 _ 1 2 (by decide) (by decide) (.done 4)
  obtain ⟨p, hp, hg⟩ := (hc 4 σ).mp ⟨1, le_rfl, sortable⟩
  exact ⟨p, (hs p hp).1, hg, (hm p).mp hp⟩

-- The empty permutation needs no actual move, even at positive radius.
example : ∃ p : Peg, p.InGrid (Equiv.refl (Fin 0)) ∧ ¬ p.InBall .interval 1 := by
  obtain ⟨G, _, hs, hc⟩ := interval_generators 2 (by decide)
  obtain ⟨p, hp, hg⟩ := (hc 0 (Equiv.refl _)).mp ⟨0, by decide, .done 0⟩
  exact ⟨p, hg, (hs p hp).2.2⟩

-- Correct size alone does not suffice: a maximal peg cannot carry a dot.
example (σ : Equiv.Perm (Fin 3)) :
    ¬ Maximal (fun q : Peg => q.Clean ∧ q.InBall .interval 1) (dots σ) := by
  obtain ⟨G, hm, hs, _⟩ := interval_generators 1 (by decide)
  intro h
  exact (hs _ ((hm _).mpr h)).2.1 (0 : Fin 3) rfl

-- The clean signed peg 1⁻ 2⁻ 3⁻ has the required size, but lies outside the oriented ball.
example : let p : Peg := ⟨3, Equiv.refl _, fun _ => -1⟩
    p.Clean ∧ (∀ i, p.mark i ≠ 0) ∧ ¬ p.InBall .interval 1 := by decide
