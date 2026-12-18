/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.DepthEdgeDeletion

open Cslib.Circuit.DepthReduction Finset Relation

private abbrev line (m : ℕ) (u v : ℕ) := ∃ e ∈ range m, e = u ∧ e + 1 = v

private theorem line_depth (m : ℕ) : DepthLE (range m) id (· + 1) m := by
  intro x y n p
  change RelatesInSteps (line m) x y n at p
  suffices x + n = y ∧ (n = 0 ∨ y ≤ m) by omega
  induction p with
  | refl => simp
  | tail u v i _ edge ih =>
    obtain ⟨e, he, rfl, rfl⟩ := edge
    have := mem_range.mp he
    exact ⟨by omega, Or.inr (by omega)⟩

private theorem full_path (m n : ℕ) (h : n ≤ m) : RelatesInSteps (line m) 0 n n := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .tail _ n _ _ (ih (by omega)) ⟨n, mem_range.mpr (by omega), rfl, rfl⟩

-- Thirteen successive edges: the cut has at most six edges and it cannot be empty.
example : ∃ D ⊆ range 13, D.Nonempty ∧ D.card ≤ 6 ∧ DepthLE (range 13 \ D) id (· + 1) 6 := by
  obtain ⟨D, hD, cost, depth⟩ := exists_depth_reducing_deletion (range 13) id (· + 1)
    13 2 (by decide) (line_depth 13)
  have log13 : Nat.log 2 13 = 3 := by decide +kernel
  refine ⟨D, hD, ?_, by simpa [log13] using cost, depth⟩
  by_contra! hempty
  rw [hempty, sdiff_empty] at depth
  have h : 13 ≤ 6 := depth (full_path 13 13 le_rfl)
  omega

-- Parallel edge identifiers matter: deleting one does not destroy the other edge's walk.
example : ¬DepthLE (({4, 9} : Finset ℕ) \ {4}) (fun _ => false) (fun _ => true) 0 := by
  intro h
  have bad : 1 ≤ 0 := h (.single (a := false) (b := true) ⟨9, by decide, rfl, rfl⟩)
  omega
