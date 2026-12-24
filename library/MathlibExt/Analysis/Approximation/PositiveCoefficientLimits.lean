/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Sequences

/-! # Limits of polynomials with nonnegative coefficients on the unit interval -/

public section

open Set Filter
open scoped Topology

namespace Polynomial

private lemma hasSum_eval_coeff (p : ℝ[X]) (x : ℝ) :
    HasSum (fun k => p.coeff k * x ^ k) (p.eval x) := by
  rw [eval_eq_sum, Polynomial.sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by simp [notMem_support_iff.mp hk]

private lemma partial_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n j : ℕ) :
    0 ≤ (PowerSeries.trunc n (PowerSeries.mk a)).coeff j := by
  rw [PowerSeries.coeff_trunc]; split <;> simp [ha]

private lemma partial_eval (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (PowerSeries.trunc n (PowerSeries.mk a)).eval x = ∑ k ∈ Finset.range n, a k * x ^ k := by
  rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]
  simp

private lemma uniform_partial {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    TendstoUniformlyOn (fun n x => (PowerSeries.trunc n (PowerSeries.mk a)).eval x)
      (fun x => ∑' k, a k * x ^ k)
      atTop (Icc 0 1) := by
  simp only [partial_eval]
  apply tendstoUniformlyOn_tsum_nat hs; intro k x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha k) (pow_nonneg hx.1 k))]
  exact mul_le_of_le_one_right (ha k) (pow_le_one₀ hx.1 hx.2)

/-- **Pointwise limits of polynomials with nonnegative coefficients.** A real function $f$ on
$[0,1]$ is a pointwise limit of real polynomials with nonnegative coefficients if and only if
there is a summable sequence $a_k\ge0$ such that $f(x)=\sum_{k\ge0}a_k x^k$ for $0\le x<1$
and $f(1)\ge\sum_{k\ge0}a_k$.

Source: proved here. -/
theorem pointwise_limit_nonneg_coeff_iff (f : ℝ → ℝ) :
    (∃ p : ℕ → ℝ[X], (∀ n k, 0 ≤ (p n).coeff k) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x))) ↔
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧ (∑' k, a k) ≤ f 1 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, f x = ∑' k, a k * x ^ k := by
  classical
  constructor
  · rintro ⟨p, hp, hlim⟩
    have h1 := hlim 1 (right_mem_Icc.mpr zero_le_one)
    obtain ⟨M, hM⟩ := h1.bddAbove_range
    have hsum (n : ℕ) : HasSum (p n).coeff ((p n).eval 1) := by
      simpa only [one_pow, mul_one] using hasSum_eval_coeff (p n) 1
    have hbound (n k : ℕ) : (p n).coeff k ≤ M := by
      have he := (hsum n).summable.sum_le_tsum ({k} : Finset ℕ) (fun j _ => hp n j)
      rw [(hsum n).tsum_eq, Finset.sum_singleton] at he
      exact he.trans (hM ⟨n, rfl⟩)
    have hbox (n : ℕ) : (fun k => (p n).coeff k) ∈ univ.pi (fun _ : ℕ => Icc 0 M) :=
      fun k _ => ⟨hp n k, hbound n k⟩
    obtain ⟨a, ha, φ, hφ, hc⟩ := (isCompact_univ_pi fun _ : ℕ => isCompact_Icc).tendsto_subseq hbox
    have hcoeff (k : ℕ) : Tendsto (fun n => (p (φ n)).coeff k) atTop (𝓝 (a k)) :=
      tendsto_pi_nhds.mp hc k
    have hn (k : ℕ) := (ha k (mem_univ _)).1
    have hb (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ f 1 := by
      apply le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun k _ => hcoeff k))
        (h1.comp hφ.tendsto_atTop); intro n
      change ∑ k ∈ Finset.range N, (p (φ n)).coeff k ≤ (p (φ n)).eval 1
      rw [← (hsum (φ n)).tsum_eq]
      exact (hsum (φ n)).summable.sum_le_tsum _ (fun k _ => hp _ k)
    have hs := summable_of_sum_range_le hn hb
    refine ⟨a, hn, hs, hs.tsum_le_of_sum_range_le hb, fun x hx => ?_⟩
    have H := tendsto_tsum_of_dominated_convergence (f := fun n k => (p (φ n)).coeff k * x ^ k)
      ((summable_geometric_of_lt_one hx.1 hx.2).mul_left M)
      (fun k => (hcoeff k).mul_const (x ^ k)) (Eventually.of_forall fun n k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp _ k) (pow_nonneg hx.1 _))]
        exact mul_le_mul_of_nonneg_right (hbound _ _) (pow_nonneg hx.1 _))
    simp only [(hasSum_eval_coeff _ _).tsum_eq] at H
    exact tendsto_nhds_unique ((hlim x ⟨hx.1, hx.2.le⟩).comp hφ.tendsto_atTop) H
  · rintro ⟨a, ha, hs, hb, he⟩
    let d := f 1 - ∑' k, a k
    have hd : 0 ≤ d := sub_nonneg.mpr hb
    refine ⟨fun n => PowerSeries.trunc n (PowerSeries.mk a) + monomial n d, fun n k => ?_,
      fun x hx => ?_⟩
    · rw [coeff_add, coeff_monomial_apply]
      exact add_nonneg (partial_nonneg ha n k) (by split <;> simp [hd])
    · by_cases h : x = 1
      · subst x; simp only [eval_add, partial_eval, eval_monomial, one_pow, mul_one]
        simpa [d] using hs.tendsto_sum_tsum_nat.add_const d
      · have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h⟩
        have H := ((uniform_partial ha hs).tendsto_at hx).add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hx'.1 hx'.2).const_mul d)
        simpa only [eval_add, eval_monomial, mul_zero, add_zero, he x hx'] using H

/-- **Uniform limits of polynomials with nonnegative coefficients.** A real function $f$ on
$[0,1]$ is a uniform limit of real polynomials with nonnegative coefficients if and only if
there is a summable sequence $a_k\ge0$ such that $f(x)=\sum_{k\ge0}a_k x^k$ for every
$x\in[0,1]$, including $x=1$.

Source: proved here. -/
theorem uniform_limit_nonneg_coeff_iff (f : ℝ → ℝ) :
    (∃ p : ℕ → ℝ[X], (∀ n k, 0 ≤ (p n).coeff k) ∧
      TendstoUniformlyOn (fun n x => (p n).eval x) f atTop (Icc 0 1)) ↔
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = ∑' k, a k * x ^ k := by
  constructor
  · rintro ⟨p, hp, H⟩
    obtain ⟨a, ha, hs, -, he⟩ := (pointwise_limit_nonneg_coeff_iff f).mp
      ⟨p, hp, fun _ hx => H.tendsto_at hx⟩
    refine ⟨a, ha, hs, ?_⟩
    have hEq : EqOn f (fun x => ∑' k, a k * x ^ k) (Ico 0 1) := fun x hx => he x hx
    apply hEq.of_subset_closure
      (H.continuousOn (Frequently.of_forall fun n => (p n).continuous.continuousOn))
      ((uniform_partial ha hs).continuousOn (Frequently.of_forall fun n =>
        (PowerSeries.trunc n (PowerSeries.mk a)).continuous.continuousOn)) Ico_subset_Icc_self
    rw [closure_Ico zero_ne_one]
  · rintro ⟨a, ha, hs, he⟩
    exact ⟨fun n => PowerSeries.trunc n (PowerSeries.mk a), partial_nonneg ha,
      (uniform_partial ha hs).congr_right (fun x hx => (he x hx).symm)⟩

end Polynomial
