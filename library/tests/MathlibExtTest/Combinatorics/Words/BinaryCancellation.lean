/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.BinaryCancellation

open BinaryCancellation Relation

-- Neither context need erase on its own. Both deletion orientations are legal.
example (n : ℕ) (b : Bool) :
    let p := List.replicate n false
    let s := List.replicate n true
    Step (p ++ b :: (!b) :: s) (p ++ s) ∧ ReflTransGen Step (p ++ s) [] := by
  dsimp only
  exact ⟨step_iff.mpr ⟨_, _, b, rfl, rfl⟩, (reaches_nil_iff _).mpr (by simp [List.count_replicate])⟩

-- A strict surplus of zeros survives with its sign, regardless of the size of the matched part.
example (n k : ℕ) :
    let w := List.replicate n true ++ List.replicate (n + k + 1) false
    ReflTransGen Step w (List.replicate (k + 1) false) ∧
      ∀ v, ¬ Step (List.replicate (k + 1) false) v := by
  dsimp only
  apply terminal_iff.mpr
  simp [List.count_replicate]
  omega

-- The criterion is about all terminal outcomes, not only one chosen algorithm.
example {w u v : List Bool} (hu : ReflTransGen Step w u) (hv : ReflTransGen Step w v)
    (hnu : ∀ z, ¬ Step u z) (hnv : ∀ z, ¬ Step v z) : u = v :=
  (terminal_iff.mp ⟨hu, hnu⟩).trans (terminal_iff.mp ⟨hv, hnv⟩).symm

example (w : List Bool) (hne : w.count false ≠ w.count true) : ¬ ReflTransGen Step w [] :=
  fun h ↦ hne ((reaches_nil_iff _).mp h).symm
