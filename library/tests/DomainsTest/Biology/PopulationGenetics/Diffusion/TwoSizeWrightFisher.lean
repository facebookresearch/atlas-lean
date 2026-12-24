/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.TwoSizeWrightFisher
import Mathlib.Tactic.NormNum

/-! # Exact hits, overshoots and boundary frequencies for two-size sampling -/

open Domains.Biology.PopulationGenetics.TwoSizeWrightFisher
open scoped unitInterval

noncomputable section

private def half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

-- A large first draw exhausts a unit budget exactly. Both rules keep it.
example : populationSize half 1 true (fun _ => false) = 1 ∧
    populationSize half 1 false (fun _ => false) = 1 := by
  let ω : Fin ⌈1 / half.val⌉₊ → Bool := fun _ => false
  have h : costWalk half 1 ω = 1 := by
    rw [costWalk, Finset.sum_range_one]
    norm_num [cost, half, ω]
  obtain ⟨hl, _, hb, _⟩ := firstPassage_spec half 1 zero_lt_one ω
  have h₁ : firstPassage half 1 ω = 1 := by
    apply le_antisymm (le_of_not_gt fun ht => (hb 1 ht).ne h)
    simpa using hl
  change populationSize half 1 true ω = 1 ∧ populationSize half 1 false ω = 1
  simp [populationSize, h₁, h]

-- A small draw followed by a large one overshoots. Only the last-fit rule drops it.
example : let ω : Fin ⌈1 / half.val⌉₊ → Bool := fun i => decide (i.val = 0)
    populationSize half 1 true ω = 2 ∧ populationSize half 1 false ω = 1 := by
  let ω : Fin ⌈1 / half.val⌉₊ → Bool := fun i => decide (i.val = 0)
  have h : costWalk half 1 ω = 1 / 2 := by norm_num [costWalk, cost, half, ω]
  have h' : costWalk half 2 ω = 3 / 2 := by
    norm_num [costWalk, Finset.sum_range_succ, cost, half, ω]
  obtain ⟨hl, hu, _, hit, _⟩ := firstPassage_spec half 1 zero_lt_one ω
  have h₁ : firstPassage half 1 ω ≠ 1 := by
    intro he
    rw [he, h] at hit
    norm_num at hit
  have h₂ : firstPassage half 1 ω = 2 := by
    norm_num [half] at hl hu h₁ ⊢
    omega
  change populationSize half 1 true ω = 2 ∧ populationSize half 1 false ω = 1
  norm_num [populationSize, h₂, h']

example : (frequency 0 (fun _ : Fin 2 => true) : ℝ) = 0 := by simp [frequency]

example : (frequency 2 (fun i : Fin 2 => decide (i.val = 0)) : ℝ) = 1 / 2 := by
  norm_num [frequency, List.ofFn_succ, List.count_cons]

example : (coefficients half true 0 ⟨1 / 2, by constructor <;> norm_num⟩).1 = -(1 / 8) ∧
    (coefficients half false 0 ⟨1 / 2, by constructor <;> norm_num⟩).1 = 0 := by
  norm_num [coefficients, half]

example (keep : Bool) (ρ : I → ℝ) : (coefficients half keep ρ 0).2 = 0 ∧
    (coefficients half keep ρ 1).2 = 0 := by simp [coefficients]
