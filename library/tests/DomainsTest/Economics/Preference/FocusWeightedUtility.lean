/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.FocusWeightedUtility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for focus-weighted utility -/

namespace DomainsTest.Economics.Preference.Focusing

open Domains.Economics.Preference.Focusing
open Classical

private def a : Fin 3 → ℝ := ![3, 0, 0]
private def b : Fin 3 → ℝ := ![0, 2, 2]
private noncomputable def menu : Finset (Fin 3 → ℝ) := {a, b}
private theorem menu_nonempty : menu.Nonempty := by simp [menu]
private theorem a_mem : a ∈ menu := by simp [menu]
private theorem b_mem : b ∈ menu := by simp [menu]

private def u : Fin 3 → ℝ → ℝ := fun _ => id
private def rangeWeight (r : Set.Ici (0 : ℝ)) : ℝ := r.val
private noncomputable def shiftedWeight (r : Set.Ici (0 : ℝ)) : ℝ := r.val + 1
private theorem rangeWeight_strict : StrictMono rangeWeight := fun _ _ h => h
private theorem shiftedWeight_strict : StrictMono shiftedWeight := by
  intro x y h
  exact add_lt_add_left (show x.val < y.val from h) 1

private theorem range_eval (v : Fin 3 → ℝ → ℝ) (k : Fin 3) :
    (attributeRange v menu menu_nonempty k).val =
      max (v k (a k)) (v k (b k)) - min (v k (a k)) (v k (b k)) := by
  simp [attributeRange, menu, Finset.max'_insert, Finset.min'_insert]

-- Extrema are taken after applying the utility, not in consumption units.
example : (attributeRange (fun _ x => 2 * x) menu menu_nonempty 0).val = 6 := by
  norm_num [range_eval, a, b, max_def, min_def]

-- The concentrated advantage wins under range weighting, despite lower consumption utility.
example : consumptionUtility u a < consumptionUtility u b := by
  norm_num [consumptionUtility, Fin.sum_univ_succ, u, a, b]

private theorem score_a : focusWeightedUtility u rangeWeight rangeWeight_strict menu menu_nonempty
    ⟨a, a_mem⟩ = 9 := by
  norm_num [focusWeightedUtility, rangeWeight, range_eval, Fin.sum_univ_succ, u, a, b, max_def,
    min_def]

private theorem score_b : focusWeightedUtility u rangeWeight rangeWeight_strict menu menu_nonempty
    ⟨b, b_mem⟩ = 8 := by
  norm_num [focusWeightedUtility, rangeWeight, range_eval, Fin.sum_univ_succ, u, a, b, max_def,
    min_def]

private theorem shifted_score (c : menu) :
    focusWeightedUtility u shiftedWeight shiftedWeight_strict menu menu_nonempty c = 12 := by
  obtain ⟨c, hc⟩ := c
  rcases Finset.mem_insert.mp hc with rfl | hc
  · norm_num [focusWeightedUtility, shiftedWeight, range_eval, Fin.sum_univ_succ, u, a, b,
      max_def, min_def]
  · obtain rfl := Finset.mem_singleton.mp hc
    norm_num [focusWeightedUtility, shiftedWeight, range_eval, Fin.sum_univ_succ, u, a, b,
      max_def, min_def]

-- When the shifted weights make both scores equal, both options remain in the choice set.
example : focusChoice u shiftedWeight shiftedWeight_strict menu menu_nonempty =
    (menu : Set (Fin 3 → ℝ)) := by
  ext x
  constructor
  · rintro ⟨c, _, rfl⟩
    exact c.property
  · intro hx
    refine ⟨⟨x, hx⟩, ⟨Set.mem_univ _, ?_⟩, rfl⟩
    intro y _
    rw [shifted_score, shifted_score]

-- A singleton menu has zero range, not a default maximum or minimum.
example (c : Fin 3 → ℝ) (k : Fin 3) :
    (attributeRange u {c} (Finset.singleton_nonempty c) k).val = 0 := by
  simp [attributeRange]

end DomainsTest.Economics.Preference.Focusing
