/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TensorWalkExpansion
import Mathlib.Data.Fin.VecNotation

/-! # The product of two lazy two-state walks -/

namespace TensorWalkExpansionTests

open MathlibExt.Combinatorics.SpectralExpander Matrix Finset
open scoped Kronecker

private abbrev V := Fin 2
private noncomputable def lazyWalk : Matrix V V ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

private lemma reg : lazyWalk ∈ doublyStochastic ℝ V := by
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [lazyWalk]
  · intro i; fin_cases i <;> norm_num [lazyWalk, Fin.sum_univ_two]
  · intro j; fin_cases j <;> norm_num [lazyWalk, Fin.sum_univ_two]

private lemma half : IsSpectralBound lazyWalk (1 / 2) := by
  intro x hx
  rw [Fin.sum_univ_two] at hx
  have h : x 1 = -x 0 := by linarith
  simp [dotProduct, mulVec, lazyWalk, Fin.sum_univ_two, h]
  nlinarith

-- Both factors contract by 1/2. A one-coordinate mode rules out the product estimate 1/4.
example : IsSpectralBound (lazyWalk ⊗ₖ lazyWalk) (1 / 2) ∧
    ¬IsSpectralBound (lazyWalk ⊗ₖ lazyWalk) (1 / 4) := by
  have h := tensor_walk_expansion lazyWalk lazyWalk reg reg
  refine ⟨by simpa using h.2.1 _ _ (by norm_num) (by norm_num) half half, ?_⟩
  intro hb
  have hc := (h.2.2 _ hb).1 (![1, -1] : V → ℝ) (by norm_num [Fin.sum_univ_two])
  norm_num [lazyWalk, mulVec, dotProduct, Fin.sum_univ_two] at hc

-- A mode depending nontrivially on both coordinates really does contract by the product.
example : let x : V × V → ℝ := fun p ↦ if p.1 = p.2 then 1 else -1
    (lazyWalk ⊗ₖ lazyWalk) *ᵥ x = (1 / 4 : ℝ) • x := by
  intro x; funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [x, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, lazyWalk]

-- Three stay labels and one flip label: 9 of the 16 pairs stay at the starting vertex.
private def nbr (v : V) (a : Fin 4) := if a = 3 then 1 - v else v

example : (#{a : Fin 4 × Fin 4 | (nbr 0 a.1, nbr 1 a.2) = (0, 1)} : ℝ) / 16 = 9 / 16 := by
  have h : #{a : Fin 4 × Fin 4 | (nbr 0 a.1, nbr 1 a.2) = (0, 1)} = 9 := by decide +kernel
  rw [h]; norm_num

end TensorWalkExpansionTests
