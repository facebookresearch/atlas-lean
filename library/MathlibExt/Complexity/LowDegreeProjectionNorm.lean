/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability

private lemma mean_mono {n : ℕ} (f : BoolCube n → ℝ) {p q : ℝ} (hp : 0 < p) (pq : p ≤ q) :
    bnt_qnorm p f ≤ bnt_qnorm q f := by
  have qp := hp.trans_le pq
  have J := rpow_arith_mean_le_arith_mean_rpow univ
    (fun _ : BoolCube n => (Fintype.card (BoolCube n):ℝ)⁻¹) (fun x => |f x|^p)
    (by intros; positivity) (by simp) (fun _ _ => by positivity)
    ((le_div_iff₀ hp).2 (by linarith) : 1≤q/p)
  simp only [← mul_sum, ← rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp.ne'] at J
  apply (rpow_le_rpow_iff (bnt_qnorm_nonneg _ _) (bnt_qnorm_nonneg _ _) qp).mp
  rw [bnt_qnorm_rpow_self qp.ne']; unfold bnt_qnorm; rw [← rpow_mul (bnt_qnormPow_nonneg _ _)]
  rw [show (1/p)*q=q/p by ring]
  simpa only [bnt_qnormPow,bnt_uexp_eq_expect,Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using J

/-- **Norm bounds on both sides of two for Fourier degree truncation.**
For a real score on $n$ uniform bits, let $P$ keep its parity terms of size at most $k$.
If $q\ge2$, the ratio bound is $\|P f\|_q\le(\sqrt{q-1})^k\|f\|_q$. For $1<q\le2$
the factor is instead $(1/\sqrt{q-1})^k$. The norms use probability weights; even a
score with high-degree terms is allowed, and no division by the score norm is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 10.37, p. 299. -/
theorem low_degree_projection_norm {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) (q : ℝ) (hq : 1 < q) :
    let g := fun x => ∑ S with S.card ≤ k, boolFourierCoeff n f S * cubeChi n S x
    (2 ≤ q → bnt_qnorm q g ≤ sqrt (q-1)^k * bnt_qnorm q f) ∧
      (q ≤ 2 → bnt_qnorm q g ≤ (1/sqrt (q-1))^k * bnt_qnorm q f) := by
  classical
  intro g; let t := sqrt (q-1); have tp : 0<t := sqrt_pos.mpr (sub_pos.mpr hq)
  let a := boolFourierCoeff n f
  have cg S : boolFourierCoeff n g S=if S.card≤k then a S else 0 := by
    have eq : g=fun x => ∑ S,(if S.card≤k then a S else 0)*cubeChi n S x := by
      funext x; simp [g,a,ite_mul,sum_filter]
    rw [eq,boolFourierCoeff_sum_mul_cubeChi]
  have energy (u : BoolCube n → ℝ) : bnt_qnorm 2 u^2=∑ S,boolFourierCoeff n u S^2 :=
    (bnt_qnorm_two_sq _).trans (expect_sq_eq_sum_boolFourierCoeff_sq _)
  have bound (u v : BoolCube n → ℝ) (c : ℝ) (cn : 0≤c)
      (h : ∀ S,boolFourierCoeff n u S^2 ≤ c^2*boolFourierCoeff n v S^2) :
      bnt_qnorm 2 u ≤ c*bnt_qnorm 2 v := by
    apply (sq_le_sq₀ (bnt_qnorm_nonneg _ _) (mul_nonneg cn (bnt_qnorm_nonneg _ _))).mp
    rw [mul_pow,energy,energy,mul_sum]; exact sum_le_sum fun S _ => h S
  constructor
  · intro big; have one : 1≤t := one_le_sqrt.mpr (by linarith)
    have H := hypercontractivity_theorem (boolNoiseOp t g) (p := 2) (q := q) (ρ := t⁻¹)
      (by norm_num) big (by positivity) (by norm_num [t,sqrt_div (by norm_num : (0:ℝ)≤2-1),one_div])
    rw [boolNoiseOp_boolNoiseOp,inv_mul_cancel₀ tp.ne',boolNoiseOp_one] at H
    apply H.trans
    apply LE.le.trans _ (mul_le_mul_of_nonneg_left (mean_mono f (by norm_num) big)
      (pow_nonneg tp.le k))
    apply bound _ _ _ (pow_nonneg tp.le k); intro S; rw [boolFourierCoeff_boolNoiseOp,cg]
    split_ifs with sm
    · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg tp.le _)
        (pow_le_pow_right₀ one sm) 2) (sq_nonneg _)
    · simpa using mul_nonneg (sq_nonneg (t^k)) (sq_nonneg (boolFourierCoeff n f S))
  · intro small; have one : t≤1 := sqrt_le_one.mpr (by linarith)
    have H := hypercontractivity_theorem f (p := q) (q := 2) (ρ := t) hq.le small tp.le
      (by norm_num [t])
    apply (mean_mono g (zero_lt_one.trans hq) small).trans
    rw [one_div]
    apply LE.le.trans _ (mul_le_mul_of_nonneg_left H (pow_nonneg (inv_nonneg.mpr tp.le) k))
    apply bound _ _ _ (by positivity); intro S; rw [cg,boolFourierCoeff_boolNoiseOp]
    split_ifs with sm
    · have unit : 1≤t⁻¹^k*t^S.card := by
        rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos tp _),one_mul]
        exact pow_le_pow_of_le_one tp.le one sm
      have hh := mul_le_mul_of_nonneg_right ((sq_le_sq₀ zero_le_one (by positivity)).2 unit)
        (sq_nonneg (a S))
      dsimp only [a] at hh ⊢; nlinarith only [hh]
    · simpa using mul_nonneg (sq_nonneg (t⁻¹^k)) (sq_nonneg (t^S.card*boolFourierCoeff n f S))

end BooleanCube
