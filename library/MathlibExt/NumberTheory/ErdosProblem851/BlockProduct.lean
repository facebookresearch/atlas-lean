/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.BrunBlock
import Mathlib.Tactic

/-! # Combining upper and lower sieve weights over several blocks -/

namespace MathlibExt.NumberTheory.Brun

open Finset

/-- **Product Bonferroni bounds.** If $0\le I_i\le U_i$ and $D_i\le I_i$ for each $i$ in a
finite set $S$, then $\prod I_i$ lies between $\prod U_i-\sum_i(U_i-D_i)\prod_{j\ne i}U_j$
and $\prod U_i$. No sign condition on the lower weights $D_i$ is needed. -/
public theorem block_prod_bounds {ι : Type*} [LinearOrder ι] (s : Finset ι) (I U D : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ I i ∧ I i ≤ U i ∧ D i ≤ I i) :
    (∏ i ∈ s, U i) - ∑ i ∈ s, (U i - D i) * ∏ j ∈ s.erase i, U j ≤ ∏ i ∈ s, I i ∧
      (∏ i ∈ s, I i) ≤ ∏ i ∈ s, U i := by
  have hu {i} (hi : i ∈ s) := (h i hi).1.trans (h i hi).2.1
  refine ⟨?_, prod_le_prod₀ (fun i hi ↦ (h i hi).1) fun i hi ↦ (h i hi).2.1⟩
  have he := prod_sub_ordered s U (fun i ↦ U i - I i)
  simp only [sub_sub_cancel] at he
  rw [he]
  apply sub_le_sub_left
  apply sum_le_sum
  intro i hi
  have hsplit : (s.erase i).filter (· < i) = s.filter (· < i) := by ext; grind
  have hsplit' : (s.erase i).filter (fun j ↦ ¬ j < i) = s.filter (i < ·) := by ext; grind
  rw [← prod_filter_mul_prod_filter_not (s.erase i) (· < i), hsplit, hsplit', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j hj ↦ hu (mem_filter.mp hj).1)
  apply mul_le_mul (sub_le_sub_left (h i hi).2.2 _) _
    (prod_nonneg fun j hj ↦ (h j (mem_filter.mp hj).1).1) (by linarith [(h i hi).2])
  exact prod_le_prod₀ (fun j hj ↦ (h j (mem_filter.mp hj).1).1)
    fun j hj ↦ (h j (mem_filter.mp hj).1).2.1

end MathlibExt.NumberTheory.Brun
