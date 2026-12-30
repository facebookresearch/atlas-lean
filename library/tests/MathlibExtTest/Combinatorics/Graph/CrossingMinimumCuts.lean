/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.CrossingMinimumCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

open Finset MathlibExt.Combinatorics.Graph MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

-- In the unit square the two pairs of consecutive vertices are crossing cut sides of capacity 2.
private def weight (x y : Fin 4) : ℕ := if x + 1 = y ∨ y + 1 = x then 1 else 0
private abbrev S : Finset (Fin 4) := {0, 1}
private abbrev T : Finset (Fin 4) := {1, 2}

private theorem cast_cut (X : Finset (Fin 4)) :
    cutCapacity (fun x y ↦ (weight x y : ℝ)) X = ↑(∑ x ∈ X, ∑ y ∈ univ \ X, weight x y) := by
  simp only [cutCapacity, Nat.cast_sum]

example : cutCapacity (fun x y ↦ (weight x y : ℝ)) (S ∩ T) = 2 ∧
    (∑ x ∈ S ∩ T, ∑ y ∈ (S ∪ T)ᶜ, (weight x y : ℝ)) = 0 ∧
    (∑ x ∈ S ∩ T, ∑ y ∈ S \ T, (weight x y : ℝ)) = 2 / 2 := by
  have hmin : ∀ X : Finset (Fin 4), X.Nonempty → Xᶜ.Nonempty →
      2 ≤ ∑ x ∈ X, ∑ y ∈ univ \ X, weight x y := by decide
  have h := crossing_minimum_cut_corners (fun x y ↦ (weight x y : ℝ))
    (fun x y ↦ by simp [weight, or_comm]) (fun _ _ ↦ Nat.cast_nonneg _) (L := 2)
    (fun X hX hX' ↦ by rw [cast_cut]; exact_mod_cast hmin X hX hX') S T
    (by rw [cast_cut]; exact_mod_cast (show (∑ x ∈ S, ∑ y ∈ univ \ S, weight x y) = 2 by decide))
    (by rw [cast_cut]; exact_mod_cast (show (∑ x ∈ T, ∑ y ∈ univ \ T, weight x y) = 2 by decide))
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

-- With no edges the same sides cross at minimum capacity zero.
example : cutCapacity (fun _ _ : Fin 4 ↦ (0 : ℝ)) (S ∩ T) = 0 := by
  have h := crossing_minimum_cut_corners (fun _ _ : Fin 4 ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) (L := 0) (by simp [cutCapacity]) S T
    (by simp [cutCapacity]) (by simp [cutCapacity]) (by decide) (by decide) (by decide) (by decide)
  exact h.1
