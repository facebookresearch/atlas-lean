/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability Filter
open scoped Topology

private lemma unit_first_moment {n k : ℕ} (p : BoolCube n → ℝ) (deg : MultilinearDegreeLE n p k)
    (unit : (𝔼 x, p x ^ 2) = 1) : exp (-(k:ℝ)) ≤ 𝔼 x, |p x| := by
  classical
  let M := 𝔼 x, |p x|
  have mp : 0<M := by
    by_contra! bad
    have z := le_antisymm bad (expect_nonneg (s := univ) fun x _ => abs_nonneg (p x))
    have zero x : p x=0 := abs_eq_zero.mp ((expect_eq_zero_iff_of_nonneg (s := univ)
      (fun y _ => abs_nonneg (p y))).mp z x (mem_univ _))
    simp [zero] at unit
  have key (s : ℝ) (hs : s∈Set.Ioo 0 1) : -(k:ℝ)*(1+s) ≤ 2*s*log M := by
    let q := 1+s; let r := sqrt s
    have qp : 0<q := by dsimp [q]; linarith [hs.1]
    have rp : 0<r := sqrt_pos.mpr hs.1
    have r1 : r≤1 := sqrt_le_one.mpr hs.2.le
    have qle : 1≤q := by dsimp [q]; linarith [hs.1]
    have q2 : q≤2 := by dsimp [q]; linarith [hs.2]
    have sm : r^k ≤ bnt_qnorm 2 (boolNoiseOp r p) := by
      apply (sq_le_sq₀ (pow_nonneg rp.le _) (bnt_qnorm_nonneg ..)).mp
      rw [bnt_qnorm_two_sq,expect_sq_eq_sum_boolFourierCoeff_sq]
      have total : ∑ S,boolFourierCoeff n p S^2=1 :=
        (expect_sq_eq_sum_boolFourierCoeff_sq p).symm.trans unit
      rw [← mul_one ((r^k)^2), ← total,mul_sum]; apply sum_le_sum; intro S _
      rw [boolFourierCoeff_boolNoiseOp,mul_pow]; by_cases h : S.card≤k
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg rp.le _)
          (pow_le_pow_of_le_one rp.le r1 h) 2) (sq_nonneg _)
      · simp [deg S (lt_of_not_ge h)]
    have hc := hypercontractivity_theorem p qle q2 rp.le
      (show r≤sqrt ((q-1)/(2-1)) by norm_num [q,r])
    have low := rpow_le_rpow (pow_nonneg rp.le _) (sm.trans hc) qp.le
    rw [bnt_qnorm_rpow_self qp.ne',bnt_qnormPow,bnt_uexp_eq_expect] at low
    have mix x : |p x|^q/M^(1-s) ≤ (1-s)*(|p x|/M)+s*(p x)^2 := by
      have h := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs.2.le) hs.1.le
        (div_nonneg (abs_nonneg (p x)) mp.le) (sq_nonneg (p x)) (by ring : (1-s)+s=1)
      rw [div_rpow (abs_nonneg _) mp.le] at h
      have poweq : (p x ^ 2)^s = |p x|^(2*s) := by
        rw [show (2:ℝ)*s=(2:ℕ)*s by norm_num,rpow_natCast_mul (abs_nonneg _),sq_abs]
      rw [poweq,div_mul_eq_mul_div, ← rpow_add_of_nonneg (abs_nonneg _) (by linarith [hs.2])
        (by linarith [hs.1]),show 1-s+2*s=q by dsimp [q]; ring] at h; exact h
    have ave := expect_le_expect (s := univ) (fun x _ => mix x)
    rw [← expect_div,expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_div,unit] at ave
    change _ ≤ (1-s)*(M/M)+s*1 at ave; rw [div_self mp.ne',mul_one,mul_one,sub_add_cancel] at ave
    have up := (div_le_iff₀ (rpow_pos_of_pos mp _)).mp ave; rw [one_mul] at up
    have L := log_le_log (rpow_pos_of_pos (pow_pos rp _) _) (low.trans up)
    rw [log_rpow (pow_pos rp _),log_pow,log_rpow mp] at L
    change q*((k:ℝ)*log (sqrt s))≤_ at L; rw [log_sqrt hs.1.le] at L
    have J := one_sub_inv_le_log_of_pos hs.1; have J' := mul_le_mul_of_nonneg_left J hs.1.le
    have E : s*(1-s⁻¹)=s-1 := by rw [mul_sub,mul_one,mul_inv_cancel₀ hs.1.ne']
    rw [E] at J'; have H := mul_le_mul_of_nonneg_left J' (mul_nonneg qp.le (Nat.cast_nonneg k))
    have L' := mul_le_mul_of_nonneg_left L hs.1.le
    apply (le_of_mul_le_mul_left _ (sub_pos.mpr hs.2)); dsimp only [q] at H L'
    nlinarith only [H,L']
  have edge : -(k:ℝ)*(1+1) ≤ 2*1*log M := by
    apply le_of_tendsto_of_tendsto (f := fun s : ℝ => -(k:ℝ)*(1+s)) (g := fun s => 2*s*log M)
      (b := 𝓝[<] (1:ℝ))
      (by exact (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds)
      (by exact (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with s hs using key s hs
  exact (exp_le_exp.mpr (by linarith : -(k:ℝ) ≤ log M)).trans_eq (exp_log mp)

/-- **A threshold witness carries exponential Fourier mass on its own parities.**
On $n$ fair bits let $p$ be a real score of Fourier degree at most $k$, normalized to
mean square one. Suppose a sign-valued rule $f$ agrees with the sign of $p$ wherever
$p$ is nonzero; ties may receive either sign. Then the sum of squared parity correlations
of $f$ on the nonzero Fourier support of $p$ is at least $\exp(-2k)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Theorem 5.9, p. 116, and Theorem 9.22, p. 262. Theorem 5.9 states
$W^{\le k}[f] \ge e^{-2k}$ for a polynomial threshold function of degree $k$. Its proof uses only
$f p = |p|$, which holds whatever sign $f$ takes where $p = 0$, and its Cauchy–Schwarz step runs
equally over the support of $\hat p$, the sum the proof of Theorem 5.10 (p. 116) uses. -/
theorem ptf_fourier_mass_on_support_ge {n k : ℕ} (p f : BoolCube n → ℝ)
    (deg : MultilinearDegreeLE n p k)
    (unit : (𝔼 x, p x ^ 2) = 1) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (aligned : ∀ x, p x ≠ 0 → (f x = 1 ↔ 0 < p x)) :
    Real.exp (-2*(k:ℝ)) ≤ ∑ S with boolFourierCoeff n p S ≠ 0,boolFourierCoeff n f S^2 := by
  classical
  let A := univ.filter fun S => boolFourierCoeff n p S≠0
  have sign x : f x*p x=|p x| := by
    rcases lt_trichotomy (p x) 0 with h|h|h
    · rw [(sg x).resolve_left (fun z => h.not_gt ((aligned x h.ne).mp z)),abs_of_neg h,neg_one_mul]
    · simp [h]
    · rw [(aligned x h.ne').mpr h,abs_of_pos h,one_mul]
  have eq : (∑ S ∈ A,boolFourierCoeff n f S*boolFourierCoeff n p S)=𝔼 x,|p x| := by
    rw [show (∑ S ∈ A,_) = ∑ S,boolFourierCoeff n f S*boolFourierCoeff n p S from
      sum_subset (filter_subset ..) (fun S _ h => by
        simp [show boolFourierCoeff n p S=0 by simpa [A] using h])]
    rw [← expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [sign]
  have norm : (∑ S ∈ A,boolFourierCoeff n p S^2)=1 := by
    rw [← unit,expect_sq_eq_sum_boolFourierCoeff_sq]; apply sum_subset (filter_subset ..)
    intro S _ h; simp [show boolFourierCoeff n p S=0 by simpa [A] using h]
  have cs := sum_mul_sq_le_sq_mul_sq A (boolFourierCoeff n f) (boolFourierCoeff n p)
  rw [eq,norm,mul_one] at cs
  have h := pow_le_pow_left₀ (exp_pos _).le (unit_first_moment p deg unit) 2
  have E : exp (-2*(k:ℝ))=exp (-(k:ℝ))^2 := by rw [sq, ← exp_add]; congr 1; ring
  exact E.le.trans (h.trans cs)

end BooleanCube
