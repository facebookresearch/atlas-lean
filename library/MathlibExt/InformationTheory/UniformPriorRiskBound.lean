/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory Finset Set

/-- **A uniform-interval minimax risk bound includes the endpoint bias.**
On a finite observation alphabet suppose the law at real parameter $t$ has masses
$u_i(t)^2$, normalized to sum to one for each $t$, with continuously differentiable real
amplitudes. Fix $a>0$ and a real-valued estimator $T_i$. Let $J$ be the uniform average on
$[-a,a]$ of the square-root Fisher information $4\sum_i u_i'(t)^2$. Every uniform bound
$R$ on the estimator's mean squared error over this interval satisfies
$R\ge (1/a+\sqrt J)^{-2}$. The estimator need not be unbiased at either endpoint.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.4(a–b), (VI.3), p. 661. The exercise asks for a minimax
mean-square risk bound for iid observations, with $n$ times averaged one-observation Fisher
information. The formulation for a finite full experiment with differentiable square-root
amplitudes, using the full-experiment information, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_prior_risk_bound {I : Type*} [Fintype I] (a : ℝ) (ha : 0 < a)
    (u g : I → ℝ → ℝ) (der : ∀ i t, HasDerivAt (u i) (g i t) t) (cg : ∀ i, Continuous (g i))
    (pn : ∀ t, ∑ i, (u i t) ^ 2 = 1) (T : I → ℝ) (R : ℝ)
    (risk : ∀ t ∈ Set.Icc (-a) a, (∑ i, (u i t) ^ 2 * (T i - t) ^ 2) ≤ R) :
    let J := (∫ t in (-a)..a, 4 * ∑ i, (g i t) ^ 2) / (2 * a)
    1 / (1 / a + √J) ^ 2 ≤ R := by
  intro J
  let m := fun t => ∑ i, (u i t)^2*T i
  let f := fun t => ∑ i, (2*u i t*g i t)*T i
  let E := fun t => 4*∑ i, (g i t)^2
  have cu i : Continuous (u i) := continuous_iff_continuousAt.mpr fun t => (der i t).continuousAt
  have cf : Continuous f := by dsimp [f]; fun_prop
  have ce : Continuous E := by dsimp [E]; fun_prop
  have dm t : HasDerivAt m (f t) t := by
    have h := HasDerivAt.fun_sum (u := univ) (fun i _ => ((der i t).pow 2).mul_const (T i))
    simpa [m,f] using h
  have orth t : (∑ i, 2*u i t*g i t)=0 := by
    have h := HasDerivAt.fun_sum (u := univ) (fun i _ => (der i t).pow 2)
    change HasDerivAt (fun z => ∑ i, (u i z)^2) _ t at h
    simp only [pn,Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
    exact h.unique (hasDerivAt_const _ _)
  have endbias t (ht : t ∈ Set.Icc (-a) a) : |m t-t| ≤ √R := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => u i t) (fun i => u i t*(T i-t))
    have e i : u i t*(u i t*(T i-t))=(u i t)^2*T i-(u i t)^2*t := by ring
    simp_rw [e,sum_sub_distrib,← sum_mul,pn,one_mul,mul_pow] at h
    have bd : (m t-t)^2 ≤ R := h.trans (risk t ht)
    exact le_sqrt_of_sq_le (by simpa using bd)
  have derbd t (ht : t ∈ Set.Icc (-a) a) : (f t)^2 ≤ R*E t := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => u i t*(T i-t)) (fun i => 2*g i t)
    have e i : u i t*(T i-t)*(2*g i t)=2*u i t*g i t*T i-(2*u i t*g i t)*t := by ring
    simp_rw [e,sum_sub_distrib,← sum_mul,orth,zero_mul,sub_zero,mul_pow] at h
    have en : (∑ i, (2:ℝ)^2*(g i t)^2)=E t := by dsimp only [E]; rw [← mul_sum]; norm_num
    rw [en] at h; exact h.trans (mul_le_mul_of_nonneg_right (risk t ht) (by dsimp [E]; positivity))
  have ha' : -a≤a := by linarith
  have ir : 0 ≤ R :=
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (risk a ⟨ha',le_rfl⟩)
  have nJ : 0 ≤ J :=
    div_nonneg (intervalIntegral.integral_nonneg ha' fun t _ => by positivity) (by positivity)
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -a) (b := a)
    (fun t _ => dm t) (cf.intervalIntegrable _ _)
  let c := (m a-m (-a))/(2*a)
  have sc : c*(2*a)=m a-m (-a) := div_mul_cancel₀ _ (by positivity)
  have ei : (∫ t in (-a)..a, E t)=J*(2*a) := (div_mul_cancel₀ _ (by positivity)).symm
  have quad := intervalIntegral.integral_nonneg (μ := volume) ha'
    (f := fun t => (f t-c)^2) (fun t _ => sq_nonneg _)
  have e t : (f t-c)^2=(f t)^2-2*c*f t+c^2 := by ring
  have i1 : IntervalIntegrable (fun t => (f t)^2) volume (-a) a := (cf.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => 2*c*f t) volume (-a) a :=
    (cf.const_mul _).intervalIntegrable _ _
  simp_rw [e] at quad; rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2,intervalIntegral.integral_const_mul,FTC,
    intervalIntegral.integral_const,smul_eq_mul,← sc] at quad
  have im := intervalIntegral.integral_mono_on (μ := volume) ha' i1
    ((ce.const_mul R).intervalIntegrable _ _) derbd
  rw [intervalIntegral.integral_const_mul,ei] at im
  have cb : c^2 ≤ R*J := by by_contra! hh; nlinarith [mul_pos ha (sub_pos.mpr hh)]
  have root : c ≤ √R*√J := by
    have h : c^2 ≤ (√R*√J)^2 := by rw [mul_pow,sq_sqrt ir,sq_sqrt nJ]; exact cb
    exact le_of_sq_le_sq h (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have b1 := (abs_le.mp (endbias a ⟨ha',le_rfl⟩)).1
  have b2 := (abs_le.mp (endbias (-a) ⟨le_rfl,ha'⟩)).2
  have last : 1 ≤ (1/a+√J)*√R := by
    apply (mul_le_mul_iff_right₀ ha).mp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right root ha.le]
  have den : 0<1/a+√J := add_pos_of_pos_of_nonneg (one_div_pos.mpr ha) (sqrt_nonneg _)
  apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
  have sqr := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) last
  nlinarith [sq_sqrt ir,show (√R*(1/a+√J))^2=R*(1/a+√J)^2 by rw [mul_pow,sq_sqrt ir]]

end InformationTheory
