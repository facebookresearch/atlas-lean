/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Combinatorics.AP.VanDerWaerdenRatio
import Mathlib.Tactic

/-! # Accumulation of relative errors over disjoint sieve blocks -/

namespace MathlibExt.NumberTheory.Brun

open Finset

private theorem prod_upper {ι : Type*} (s : Finset ι) (U V e : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ U i ∧ 0 ≤ V i ∧ U i ≤ (1 + e i) * V i) :
    ∏ i ∈ s, U i ≤ Real.exp (∑ i ∈ s, e i) * ∏ i ∈ s, V i := by
  rw [Real.exp_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i hi ↦ (h i hi).1) fun i hi ↦ (h i hi).2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (e i)]) (h i hi).2.1)

/-- **Accumulation of block errors.** Suppose both $U_i,D_i$ differ from $V_i\ge0$ by at most
$e_i V_i$, with $e_i\ge0$ and $\sum e_i\le\delta\le1$. The upper product is at most
$e^\delta\prod V_i$. Subtracting the sum of $(U_i-D_i)\prod_{j\ne i}U_j$ from that product
leaves at least $(1-\delta-2\delta e^\delta)\prod V_i$. -/
public theorem relative_block_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U D V e : ι → ℝ) (δ : ℝ) (hδ : (∑ i ∈ s, e i) ≤ δ) (hsmall : δ ≤ 1)
    (h : ∀ i ∈ s, 0 ≤ V i ∧ 0 ≤ e i ∧ |U i - V i| ≤ e i * V i ∧ |D i - V i| ≤ e i * V i) :
    (1 - δ - 2 * δ * Real.exp δ) * (∏ i ∈ s, V i) ≤
      (∏ i ∈ s, U i) - ∑ i ∈ s, (U i - D i) * ∏ j ∈ s.erase i, U j ∧
    (∏ i ∈ s, U i) ≤ Real.exp δ * ∏ i ∈ s, V i := by
  have hv (i) (hi : i ∈ s) := (h i hi).1
  have he (i) (hi : i ∈ s) := (h i hi).2.1
  have he' (i) (hi : i ∈ s) : e i ≤ 1 :=
    ((single_le_sum he hi).trans hδ).trans hsmall
  have hbounds (i) (hi : i ∈ s) : (1 - e i) * V i ≤ U i ∧ U i ≤ (1 + e i) * V i ∧
      U i - D i ≤ 2 * e i * V i := by
    obtain ⟨_, _, hu, hd⟩ := h i hi
    rw [abs_le] at hu hd
    exact ⟨by linarith [hu.1], by linarith [hu.2], by linarith [hu.2, hd.1]⟩
  have hu (i) (hi : i ∈ s) : 0 ≤ U i := (mul_nonneg (sub_nonneg.mpr (he' i hi))
    (hv i hi)).trans (hbounds i hi).1
  have hupper (t : Finset ι) (ht : t ⊆ s) : ∏ i ∈ t, U i ≤ Real.exp δ * ∏ i ∈ t, V i :=
    (prod_upper t U V e fun i hi ↦ ⟨hu i (ht hi), hv i (ht hi), (hbounds i (ht hi)).2.1⟩).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((sum_le_sum_of_subset_of_nonneg ht
        fun i hi _ ↦ he i hi).trans hδ)) (prod_nonneg fun i hi ↦ hv i (ht hi)))
  have hlower : (1 - δ) * ∏ i ∈ s, V i ≤ ∏ i ∈ s, U i := by
    calc
      _ ≤ (∏ i ∈ s, (1 - e i)) * ∏ i ∈ s, V i := mul_le_mul_of_nonneg_right
        ((sub_le_sub_left hδ _).trans (Erdos138.one_sub_sum_le_prod_one_sub s e he he'))
        (prod_nonneg hv)
      _ ≤ _ := by
        rw [← prod_mul_distrib]
        exact prod_le_prod₀ (fun i hi ↦ mul_nonneg (sub_nonneg.mpr (he' i hi)) (hv i hi))
          fun i hi ↦ (hbounds i hi).1
  refine ⟨?_, hupper s (fun _ hx ↦ hx)⟩
  have hsum : (∑ i ∈ s, (U i - D i) * ∏ j ∈ s.erase i, U j) ≤
      (∑ i ∈ s, e i) * (2 * Real.exp δ * ∏ j ∈ s, V j) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ (2 * e i * V i) * (Real.exp δ * ∏ j ∈ s.erase i, V j) :=
        mul_le_mul (hbounds i hi).2.2 (hupper _ (erase_subset ..))
          (prod_nonneg fun j hj ↦ hu j (mem_of_mem_erase hj)) (by positivity [he i hi, hv i hi])
      _ = _ := by rw [← mul_prod_erase s V hi]; ring
  have hδ' := mul_le_mul_of_nonneg_right hδ
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos δ).le) (prod_nonneg hv))
  linarith [hsum.trans hδ']

end MathlibExt.NumberTheory.Brun
