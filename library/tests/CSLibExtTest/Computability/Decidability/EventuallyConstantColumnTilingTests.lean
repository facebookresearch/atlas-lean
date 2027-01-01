/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.EventuallyConstantColumnTiling
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Cslib.Decidability

-- The first tile forces a transition row before the second tile can repeat forever.
example :
    let t : Fin 3 → WangTile ℕ := ![⟨1, 0, 0, 0⟩, ⟨2, 0, 2, 0⟩, ⟨2, 0, 1, 0⟩]
    let T := (Set.finite_range t).toFinset
    HasEventuallyConstantColumnTiling t ∧
      Cslib.QuadrantTilingWanted.HasQuadrantTiling T {p | p.1.val.east = p.2.val.west}
        {p | p.1.val.north = p.2.val.south} := by
  intro t T
  suffices h : HasEventuallyConstantColumnTiling t from ⟨h, h.hasQuadrantTiling⟩
  let tile (i : Fin 3) : T := ⟨t i, (Set.finite_range t).mem_toFinset.mpr ⟨i, rfl⟩⟩
  let f := fun z : ℕ × ℕ =>
    match z.2 with
    | 0 => tile 0
    | 1 => tile 2
    | _ + 2 => tile 1
  refine ⟨f, ?_, rfl, 2, by decide, fun j => ?_⟩
  · intro i j
    match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | _ + 2 => exact ⟨rfl, rfl⟩
  · rw [Nat.add_comm 2 j]

-- The vertical matches alternate, so two successive copies of the second tile cannot occur.
example :
    let t : Fin 2 → WangTile ℕ := ![⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩]
    ¬HasEventuallyConstantColumnTiling t := by
  intro t h
  obtain ⟨g, hg, _, ht⟩ := hasEventuallyConstantColumnTiling_iff_isValidOn.mp h
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ht
  let col (j : ℕ) : {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2} := ⟨(0, j), by simp⟩
  have he := hg.1 (col k) (col (k + 1)) (by simp [col, Prod.mk_add_mk])
  have h₁ : (g (col k)).val = t 1 := hk k le_rfl
  have h₂ : (g (col (k + 1))).val = t 1 := hk _ (Nat.le_succ k)
  rw [h₁, h₂] at he
  exact Nat.zero_ne_one he

-- The second tile works everywhere by itself. The first has no possible right neighbor.
example :
    let t : Fin 2 → WangTile ℕ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩]
    ¬HasEventuallyConstantColumnTiling t := by
  intro t h
  obtain ⟨f, hadj, h₀, _⟩ := h
  have he := (hadj 0 0).1
  obtain ⟨i, hi⟩ := (Set.finite_range t).mem_toFinset.mp (f (0 + 1, 0)).property
  rw [h₀, ← hi] at he
  fin_cases i <;> exact Nat.one_ne_zero he
