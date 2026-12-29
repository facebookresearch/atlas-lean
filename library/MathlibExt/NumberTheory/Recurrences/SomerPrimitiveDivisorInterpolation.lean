/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith

/-!
# Extrapolation from separated points

For `d > 0` and `n ≥ 0`, take a finite family of `N` nodes in the closed disk of radius
`d` about zero with `n ‖vᵢ - vⱼ‖ ≥ 1` for distinct indices. If an entire function has norm
at most `H` on the circle of radius `16d` and at most `ε ≥ 0` at the nodes, its norm
throughout the disk is at most `H (1/4)^N + ε (4 + 4dn)^N`. Each divided difference
removes one node.
-/

open Metric

namespace MetaMathlibExt.Somer

/-- Let `d > 0`, `n ≥ 0`, and `ε ≥ 0`. Suppose an entire function is bounded in norm
by `H` on the circle of radius `16d` and by `ε` at `N` nodes of norm at most `d`,
with `1 ≤ n ‖vᵢ - vⱼ‖` for distinct indices. At every `z` of norm at most `d`,
its norm is bounded by `H (1/4)^N + ε (4 + 4dn)^N`. -/
public theorem norm_le_of_separated_nodes {ι : Type*} (s : Finset ι) (v : ι → ℂ)
    {d n : ℝ} (hd : 0 < d) (hn : 0 ≤ n)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ d) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ n * ‖v i - v j‖)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {H ε : ℝ} (he : 0 ≤ ε)
    (hout : ∀ z : ℂ, ‖z‖ = 16 * d → ‖f z‖ ≤ H) (hsmall : ∀ i ∈ s, ‖f (v i)‖ ≤ ε)
    {z : ℂ} (hz : ‖z‖ ≤ d) :
    ‖f z‖ ≤ H * (1 / 4) ^ s.card + ε * (4 + 4 * d * n) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing f H ε with
  | empty =>
    simp only [Finset.card_empty, pow_zero, mul_one]
    apply le_add_of_le_of_nonneg _ he
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 16 * d)) hf.diffContOnCl ?_ ?_
    · rw [frontier_ball _ (by positivity)]
      simpa only [mem_sphere, dist_zero_right] using hout
    · rw [closure_ball _ (by positivity), mem_closedBall, dist_zero_right]
      linarith
  | @insert a s ha ih =>
    have hva := hv a (Finset.mem_insert_self _ _)
    have hfa := hsmall a (Finset.mem_insert_self _ _)
    have hsub := Finset.subset_insert a s
    have hdf : Differentiable ℂ (dslope f (v a)) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hf.differentiableOn)
    have hbd (w : ℂ) (hw : ‖w‖ = 16 * d) :
        ‖dslope f (v a) w‖ ≤ (H + ε) / (8 * d) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖w - v a‖ * ‖dslope f (v a) w‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le w (v a)]) (norm_nonneg _)
        _ ≤ H + ε := by
          rw [← norm_smul, sub_smul_dslope]
          exact (norm_sub_le _ _).trans (add_le_add (hout w hw) hfa)
    have hsm (i) (hi : i ∈ s) : ‖dslope f (v a) (v i)‖ ≤ n * (ε + ε) := by
      have h := hsep i (hsub hi) a (Finset.mem_insert_self _ _) (by rintro rfl; contradiction)
      calc
        _ ≤ n * ‖v i - v a‖ * ‖dslope f (v a) (v i)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h
        _ ≤ _ := by
          rw [mul_assoc, ← norm_smul, sub_smul_dslope]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hsmall i (hsub hi)) hfa)) hn
    have hrec := ih (fun i hi ↦ hv i (hsub hi))
      (fun i hi j hj ↦ hsep i (hsub hi) j (hsub hj)) hdf (by positivity : 0 ≤ n * (ε + ε)) hbd hsm
    have h₁ : (1 / 4 : ℝ) ^ s.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ : 1 ≤ (4 + 4 * d * n) ^ s.card := one_le_pow₀ (by nlinarith)
    rw [Finset.card_insert_of_notMem ha, pow_succ, pow_succ]
    calc
      ‖f z‖ ≤ ‖f z - f (v a)‖ + ‖f (v a)‖ := norm_le_norm_sub_add _ _
      _ ≤ 2 * d * ((H + ε) / (8 * d) * (1 / 4) ^ s.card +
          n * (ε + ε) * (4 + 4 * d * n) ^ s.card) + ε := by
        rw [← sub_smul_dslope f (v a) z, norm_smul]
        exact add_le_add (mul_le_mul (by linarith [norm_sub_le z (v a)]) hrec
          (norm_nonneg _) (by positivity)) hfa
      _ ≤ _ := by
        rw [mul_add, ← mul_assoc, show 2 * d * ((H + ε) / (8 * d)) = (H + ε) / 4 by
          field_simp; ring]
        nlinarith [mul_le_mul_of_nonneg_left h₁ he, mul_le_mul_of_nonneg_left h₂ he]

end MetaMathlibExt.Somer
