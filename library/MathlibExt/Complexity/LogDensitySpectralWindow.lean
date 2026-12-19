/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter Real
open scoped Topology BigOperators

private lemma window {n k : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (α : ℝ) (ha : α = 𝔼 x, f x) (pos : 0 < α) (hk : (k : ℝ) ≤ (2 / 5) * log (1 / α)) :
    (∑ S with S.card≤k,boolFourierCoeff n f S^2)≤α^(51/50:ℝ) := by
  let W := ∑ S with S.card≤k,boolFourierCoeff n f S^2
  have spectral : (1/3:ℝ)^k*W≤boolNoiseStab (1/3) f := by
    dsimp only [W]; rw [mul_sum,boolNoiseStab_eq_sum]
    apply le_trans (sum_le_sum (fun S h => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/3) (by norm_num) (mem_filter.mp h).2)
      (sq_nonneg (boolFourierCoeff n f S))))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun S _ _ => by positivity)
  have small := boolNoiseStab_le_rpow_of_indicator (by norm_num : 0≤(1/3:ℝ)) (by norm_num) hf
  rw [← ha,show (2:ℝ)/(1+1/3)=3/2 by norm_num] at small
  have h3 : log 3≤6/5 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have t := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤6/5) 4
    norm_num [sum_range_succ,Nat.factorial] at t ⊢; linarith
  have less : (k:ℝ)*log 3≤ -(12/25)*log α := by
    rw [one_div,log_inv] at hk; nlinarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k),hk]
  have inv : (3:ℝ)^k*α^(3/2:ℝ)≤α^(51/50:ℝ) := by
    rw [rpow_def_of_pos pos,rpow_def_of_pos pos, ← exp_log (by norm_num : 0<(3:ℝ)),
      ← exp_nat_mul, ← exp_add,exp_le_exp]
    rw [exp_log (by norm_num : 0<(3:ℝ))]; linarith only [less]
  have t := mul_le_mul_of_nonneg_left (spectral.trans small) (by positivity : 0≤(3:ℝ)^k)
  rw [← mul_assoc, ← mul_pow,show (3:ℝ)*(1/3)=1 by norm_num,one_pow,one_mul] at t
  exact t.trans inv

/-- **Logarithmically many low degrees capture a vanishing fraction of a sparse indicator.**
For a positive-density indicator on any uniform bit cube, let $W$ be its Walsh weight up
to degree $k$. If $k\le(2/5)\ln(1/\alpha)$ at density $\alpha$, then $W\le\alpha^{51/50}$.
Thus for any sequence of cubes with positive densities tending to zero, the ratio
$W/\alpha$ tends to zero whenever the stated degree window holds, even with varying dimensions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.19, p. 273, which asks for low-level weight o(α) when k≤0.373
ln(1/α). The explicit power saving, its larger cutoff and the sequence formulation proved here
are not attributed to the exercise. -/
theorem log_density_spectral_window :
    (∀ {n k : ℕ} (f : BoolCube n → ℝ), (∀ x, f x = 0 ∨ f x = 1) →
      let α := 𝔼 x, f x
      0 < α → (k : ℝ) ≤ (2/5) * log (1/α) →
        (∑ S with S.card ≤ k, boolFourierCoeff n f S ^ 2) ≤ α ^ (51/50 : ℝ)) ∧
      ∀ (n k : ℕ → ℕ) (f : (j : ℕ) → BoolCube (n j) → ℝ), (∀ j x, f j x = 0 ∨ f j x = 1) →
        let α := fun j => 𝔼 x, f j x
        (∀ j, 0 < α j) → Tendsto α atTop (𝓝 0) → (∀ j, (k j : ℝ) ≤ (2/5) * log (1/α j)) →
          Tendsto (fun j => (∑ S with S.card ≤ k j, boolFourierCoeff (n j) (f j) S ^ 2) / α j)
            atTop (𝓝 0) := by
  refine ⟨fun f h pos hk => window f h _ rfl pos hk,?_⟩
  intro n k f hf α pos lim hk
  have zero := (continuousAt_rpow_const (0:ℝ) (1/50) (.inr (by norm_num))).tendsto.comp lim
  rw [zero_rpow (by norm_num : (1/50:ℝ)≠0)] at zero
  apply squeeze_zero (fun j => div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (pos j).le) _ zero
  intro j; apply (div_le_iff₀ (pos j)).mpr
  dsimp only [Function.comp_apply]
  rw [show α j^(1/50:ℝ)*α j=α j^(51/50:ℝ) by
    conv_lhs => rhs; rw [← rpow_one (α j)]
    rw [← rpow_add (pos j)]; norm_num]
  exact window _ (hf j) _ rfl (pos j) (hk j)

end BooleanCube
