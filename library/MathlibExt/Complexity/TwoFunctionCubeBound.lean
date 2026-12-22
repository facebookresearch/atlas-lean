/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability

private lemma uniform_holder {n : ℕ} (f g : BoolCube n → ℝ) {p q : ℝ} (dual : p.HolderConjugate q) :
    (𝔼 x, f x * g x) ≤ bnt_qnorm p f * bnt_qnorm q g := by
  let N : ℝ := Fintype.card (BoolCube n); have Np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have H := Real.inner_le_Lp_mul_Lq univ f g dual
  simp only [bnt_qnorm,bnt_qnormPow,bnt_uexp_eq_expect,Fintype.expect_eq_sum_div_card]
  change _/N ≤ (_/N)^(1/p)*(_/N)^(1/q)
  rw [div_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) Np.le,
    div_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) Np.le,div_mul_div_comm,
    ← rpow_add Np,show 1/p+1/q=1 by simpa only [one_div] using dual.inv_add_inv_eq_one,rpow_one]
  exact div_le_div_of_nonneg_right H Np.le

private lemma mean_le {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    |𝔼 x, f x| ≤ bnt_qnorm p f := by
  have h := hypercontractivity_theorem f hp (le_refl p) (le_refl (0:ℝ)) (sqrt_nonneg _)
  rw [boolNoiseOp_zero] at h
  simpa only [bnt_qnorm,bnt_qnormPow,bnt_uexp_eq_expect,Fintype.expect_const,one_div,
    rpow_rpow_inv (abs_nonneg _) (show p≠0 by linarith)] using h

/-- **Two-test hypercontractive bound for correlated Boolean queries.**
Take real responses $f,g$ on $n$ fair bits. Each pair of corresponding bits in the two
inputs has correlation $\rho$, independently across positions. For $r,s\ge0$ with
$r s\le1$ and $0\le\rho\le\sqrt{rs}$, the expected response product is at most
$\|f\|_{1+r}\|g\|_{1+s}$ under the uniform probability law. Equivalently one can
average $g$ against the noisy response to $f$. Neither $r$ nor $s$ must itself be at most one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Two-Function Hypercontractivity Theorem, displayed correlation bound, p.
284; Proposition 10.4, (10.2)–(10.3), pp. 285–286. -/
theorem two_function_cube_bound {n : ℕ} (f g : BoolCube n → ℝ) (r s ρ : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (small : r * s ≤ 1) (hρ : 0 ≤ ρ) (corr : ρ ≤ sqrt (r * s)) :
    (𝔼 x, g x * boolNoiseOp ρ f x) ≤ bnt_qnorm (1+r) f * bnt_qnorm (1+s) g := by
  by_cases z : s=0
  · have zz : ρ=0 := by rw [z,mul_zero,sqrt_zero] at corr; exact le_antisymm corr hρ
    rw [zz,boolNoiseOp_zero, ← expect_mul]; apply (le_abs_self _).trans; rw [abs_mul,mul_comm]
    exact mul_le_mul (mean_le _ _ (by linarith)) (mean_le _ _ (by linarith)) (abs_nonneg _)
      (bnt_qnorm_nonneg _ _)
  have sp : 0<s := lt_of_le_of_ne hs (Ne.symm z)
  have dual : (1+s).HolderConjugate (1+1/s) := by
    apply Real.holderConjugate_iff.mpr; refine ⟨by linarith,?_⟩; field_simp; ring
  have hc := hypercontractivity_theorem f (p := 1+r) (q := 1+1/s) (by linarith)
    (by linarith [(le_div_iff₀ sp).2 small]) hρ (by simpa [div_eq_mul_inv] using corr)
  apply (uniform_holder g (boolNoiseOp ρ f) dual).trans
  rw [mul_comm (bnt_qnorm (1+r) f)]; exact mul_le_mul_of_nonneg_left hc (bnt_qnorm_nonneg _ _)

end BooleanCube
