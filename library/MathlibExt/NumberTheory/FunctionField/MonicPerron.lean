/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

/-!
# Perron's formula over a finite field

Expand the generating function and the geometric series together on the circle. A summable
majorant allows termwise integration. For a monic polynomial of degree `d`, the only surviving
geometric term has index `k` with `d + k = n`.
-/

open Polynomial Metric Filter

namespace MetaMathlibExt

private theorem hasSum_circleIntegral {ι : Type*} [Countable ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : ι → ℂ → ℂ} {b : ι → ℝ} (hb : Summable b)
    (hc : ∀ i, ContinuousOn (f i) (sphere 0 ρ))
    (hle : ∀ i, ∀ z ∈ sphere 0 ρ, ‖f i z‖ ≤ b i) :
    HasSum (fun i => ∮ z in C(0, ρ), f i z) (∮ z in C(0, ρ), ∑' i, f i z) := by
  have h := (tendstoUniformlyOn_tsum hb hle).tendsto_circleIntegral_of_continuousOn hρ
    (.of_forall fun s => continuousOn_finsetSum s fun i _ => hc i)
  simp_rw [circleIntegral.integral_fun_sum (f := f) (fun i _ => (hc i).circleIntegrable hρ)] at h
  exact h

private theorem integral_perron_monomial {ρ : ℝ} (hρ : 0 < ρ) (a : ℂ) (d k n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ρ), a * z ^ d * z ^ k / z ^ n * z⁻¹) =
      if d + k = n then a else 0 := by
  have he : (∮ z in C(0, ρ), a * z ^ d * z ^ k / z ^ n * z⁻¹) =
      a * ∮ z in C(0, ρ), (z - 0) ^ ((d : ℤ) + k - n - 1) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne hρ.ne')
    rw [sub_zero, zpow_sub₀ hz0, zpow_sub₀ hz0, zpow_add₀ hz0, zpow_one,
      zpow_natCast, zpow_natCast, zpow_natCast]
    simp only [div_eq_mul_inv, mul_assoc]
  rw [he]
  split_ifs with h
  · rw [show (d : ℤ) + k - n - 1 = -1 by omega]
    simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv _ hρ.ne']
    rw [mul_comm a, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  · rw [circleIntegral.integral_sub_zpow_of_ne (show (d : ℤ) + k - n - 1 ≠ -1 by omega),
      mul_zero, mul_zero]

/-- **Perron's formula for monic polynomials over a finite field.** Let $F$ be a finite field, let
$a$ be a complex-valued function on $F[T]$, and let $\rho$ be a real number with $0 < \rho < 1$ such
that the series $\sum_f |a(f)| \rho^{\deg f}$ over all monic $f \in F[T]$ converges. Put
$A(u) = \sum_f a(f) u^{\deg f}$, the sum again over all monic $f$. Then for every natural number
$n$, with the circle $|u| = \rho$ traversed counterclockwise,

$$\sum_{f \text{ monic},\ \deg f \le n} a(f) = \frac{1}{2 \pi i} \oint_{|u| = \rho}
\frac{A(u)}{u^n (1 - u)} \, \frac{du}{u}.$$

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Lemma 1 (Perron's Formula)
(`integers-2026-A80-lem-1`). -/
public theorem monic_perron_formula {F : Type*} [Field F] [Finite F]
    (a : F[X] → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (habs : Summable fun f : {f : F[X] // f.Monic} => ‖a f‖ * ρ ^ (f : F[X]).natDegree)
    (n : ℕ) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ n}, a f =
      (2 * Real.pi * Complex.I)⁻¹ •
        ∮ u in C(0, ρ),
          (∑' f : {f : F[X] // f.Monic}, a f * u ^ (f : F[X]).natDegree) /
            (u ^ n * (1 - u)) * u⁻¹ := by
  classical
  let M := {f : F[X] // f.Monic}
  have : Countable M := by
    suffices h : {f : F[X] | f.Monic}.Countable from h.to_subtype
    refine (Set.countable_iUnion fun m => (finite_monics (F := F) m).countable).mono ?_
    exact fun f hf => Set.mem_iUnion.mpr ⟨f.natDegree, hf, le_rfl⟩
  let t (p : M × ℕ) (u : ℂ) := a p.1 * u ^ p.1.val.natDegree * u ^ p.2 / u ^ n * u⁻¹
  have hg := summable_geometric_of_lt_one hρ0.le hρ1
  have hb := habs.mul_of_nonneg hg (fun f => mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _))
    (fun k => pow_nonneg hρ0.le k)
  have hc (p : M × ℕ) : ContinuousOn (t p) (sphere 0 ρ) := by
    have hn (u : ℂ) (hu : u ∈ sphere 0 ρ) : u ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hu).trans_ne hρ0.ne')
    exact ((continuousOn_const.mul (continuousOn_id.pow _)).mul (continuousOn_id.pow _)
      |>.div (continuousOn_id.pow n) (fun u hu => pow_ne_zero n (hn u hu))).mul
        (continuousOn_id.inv₀ hn)
  have hi := hasSum_circleIntegral hρ0.le ((hb.div_const (ρ ^ n)).mul_right ρ⁻¹) hc
    (fun p u hu => by simp only [t, norm_mul, norm_div, norm_inv, norm_pow,
      mem_sphere_zero_iff_norm.mp hu, le_refl])
  -- Identify the product series on the circle before taking its integral.
  have ht (u : ℂ) (hu : u ∈ sphere 0 ρ) : (∑' p, t p u) =
      (∑' f : M, a f * u ^ f.val.natDegree) / (u ^ n * (1 - u)) * u⁻¹ := by
    have huρ := mem_sphere_zero_iff_norm.mp hu
    have ha : Summable fun f : M => ‖a f * u ^ f.val.natDegree‖ := by
      simpa only [norm_mul, norm_pow, huρ] using habs
    have hk : Summable fun k : ℕ => ‖u ^ k‖ := by simpa only [norm_pow, huρ] using hg
    unfold t
    rw [tsum_mul_right, tsum_div_const, ← tsum_mul_tsum_of_summable_norm ha hk,
      tsum_geometric_of_norm_lt_one (huρ.trans_lt hρ1)]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [← circleIntegral.integral_congr hρ0.le ht, smul_eq_mul, finsum_mem_def,
    ← tsum_eq_finsum (L := .unconditional F[X]) ((finite_monics n).subset
      Set.support_indicator_subset)]
  -- For each monic polynomial, sum over the geometric index first.
  apply HasSum.tsum_eq
  have hs : Function.support ({f : F[X] | f.Monic ∧ f.natDegree ≤ n}.indicator a) ⊆
      {f : F[X] | f.Monic} := fun _ hf => (Set.support_indicator_subset hf).1
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  refine (hi.mul_left (2 * Real.pi * Complex.I)⁻¹).prod_fiberwise fun f => ?_
  simp only [Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, f.property, true_and, t,
    integral_perron_monomial hρ0]
  by_cases hf : f.val.natDegree ≤ n
  · rw [ite_eq_left hf]
    exact (hasSum_ite_eq (n - f.val.natDegree) (a f)).congr_fun fun k => by
      simp only [show f.val.natDegree + k = n ↔ k = n - f.val.natDegree by omega]
  · rw [ite_eq_right hf]
    exact hasSum_zero.congr_fun fun k => ite_eq_right (by omega)

end MetaMathlibExt
