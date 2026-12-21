/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarizationPotential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Endpoint and interior histories of a fair split process -/

open MathlibExt.InformationTheory.PolarizationPotential Real Finset

namespace PolarizationPotentialTest

-- The maximal split at the midpoint sends both children to zero potential.
example : (potential ((1:ℝ)/2-1/2) + potential ((1:ℝ)/2+1/2))/2 = 0 := by
  norm_num [potential]

private noncomputable def step (b : Bool) (x : ℝ) :=
  if b then x + min x (1-x)/2 else x - min x (1-x)/2

private noncomputable def tree : (j : ℕ) → (Fin j → Bool) → ℝ
  | 0, _ => 1/2
  | j+1, u => step (u 0) (tree j (Fin.tail u))

private lemma unit (j : ℕ) (u : Fin j → Bool) : tree j u ∈ Set.Icc 0 1 := by
  induction j with
  | zero => norm_num [tree, Set.mem_Icc]
  | succ j ih =>
    let x := tree j (Fin.tail u)
    obtain ⟨h₀,h₁⟩ := ih (Fin.tail u)
    change 0 ≤ x at h₀; change x ≤ 1 at h₁
    have h := le_min h₀ (sub_nonneg.mpr h₁)
    change step (u 0) x ∈ Set.Icc 0 1
    cases u 0 <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
      constructor <;> linarith [min_le_left x (1-x), min_le_right x (1-x)]

private lemma fair : FairSplit tree (1/2) := by
  refine ⟨unit, fun j u ↦ ⟨min (tree j u) (1-tree j u)/2, by linarith, false, ?_, ?_⟩⟩ <;>
    simp [tree, step]

-- First go up from 1/2 to 3/4, then down to 5/8. Neither endpoint is absorbing this path.
example : tree 2 (Fin.cons false (Fin.cons true (fun _ : Fin 0 ↦ false))) = 5/8 := by
  norm_num [tree, step]

-- Both depth-one histories belong to the closed band [1/4,3/4].
example : (#{u : Fin 1 → Bool | tree 1 u ∈ Set.Icc (1/4) (1-1/4)} : ℝ)/2 ≤
    (1-(1/2:ℝ)^2/16)/√(1/4) := by
  simpa only [pow_one] using (tree_bounds fair (by norm_num [Set.mem_Ioc]) 1).2 (1/4) (by norm_num)

end PolarizationPotentialTest
