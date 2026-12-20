/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace InformationTheory

open MeasureTheory Finset Set
open scoped Interval

/-- **Prior and sampling Fisher information jointly bound Bayes squared error.**
Consider a real parameter on $[a,b]$, $a<b$, with prior density $h^2$ of integral one,
and a finite observation alphabet with conditional probabilities $g_y^2$ summing to one.
The real amplitudes $h,g_y$ are differentiable with continuous derivatives, and $h$ vanishes
at both endpoints. For every estimator $T_y$ the prior-averaged mean squared error times
$4\int_a^b(h'^2+h^2\sum_y(g'_y)^2)$ is at least one. The two terms are the prior and
prior-averaged sampling Fisher information in square-root-density coordinates.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.2, Theorem 29.2, (29.8)–(29.10), pp. 578–579, specialized to finite
observations and continuously differentiable density amplitudes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem interval_bayes_cramer_rao {Y : Type*} [Fintype Y] {a b : ℝ} (ab : a < b)
    (h h' : ℝ → ℝ) (g g' : Y → ℝ → ℝ) (dh : ∀ x, HasDerivAt h (h' x) x)
    (dg : ∀ i x, HasDerivAt (g i) (g' i x) x) (ch : Continuous h') (cg : ∀ i, Continuous (g' i))
    (ha : h a = 0) (hb : h b = 0) (hn : (∫ x in a..b, (h x) ^ 2) = 1)
    (gn : ∀ x, ∑ i, (g i x) ^ 2 = 1) (T : Y → ℝ) :
    let R := ∫ x in a..b, ∑ i, ((T i - x) * h x * g i x) ^ 2
    let J := 4 * (∫ x in a..b, (h' x) ^ 2 + (h x) ^ 2 * ∑ i, (g' i x) ^ 2)
    1 ≤ R * J := by
  intro R J
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have gc i : Continuous (g i) := continuous_iff_continuousAt.mpr fun x => (dg i x).continuousAt
  let u := fun i x => (T i-x)*h x*g i x
  let v := fun i x => 2*(h' x*g i x+h x*g' i x)
  have uc i : Continuous (u i) := by dsimp [u]; fun_prop
  have vc i : Continuous (v i) := by dsimp [v]; fun_prop
  have orth x : ∑ i, g i x*g' i x=0 := by
    have s := HasDerivAt.fun_sum (u := univ) (fun i _ => (dg i x).pow 2)
    have e : (fun x => ∑ i, (g i x)^2) = fun _ => 1 := funext gn
    simp only [Pi.pow_apply] at s; rw [e] at s; have val := s.unique (hasDerivAt_const x (1:ℝ))
    simpa [mul_assoc,← mul_sum] using val
  have energy x : ∑ i, (v i x)^2 = 4*((h' x)^2+(h x)^2*∑ i, (g' i x)^2) := by
    have e i : (v i x)^2 = 4*(h' x)^2*(g i x)^2 + 8*h x*h' x*(g i x*g' i x)+4*(h x)^2*(g' i
        x)^2 := by
      dsimp only [v]
      ring
    simp_rw [e,sum_add_distrib,← mul_sum,gn,orth]; ring
  let U := fun x => ∑ i, (u i x)^2
  let V := fun x => ∑ i, (v i x)^2
  let W := fun x => ∑ i, u i x*v i x
  have cu : Continuous U := by dsimp [U]; fun_prop
  have cv : Continuous V := by dsimp [V]; fun_prop
  have cw : Continuous W := by dsimp [W]; fun_prop
  have val : (∫ x in a..b, W x) = 1 := by
    let F := fun x => ∑ i, (T i-x)*(h x*g i x)^2
    have der x : HasDerivAt F (W x-(h x)^2) x := by
      have t i := (((hasDerivAt_id x).const_sub (T i)).mul (((dh x).mul (dg i x)).pow 2))
      have tot := HasDerivAt.fun_sum (u := univ) (fun i _ => t i)
      change HasDerivAt F _ x at tot; convert tot using 1
      have e i : -1*(h x*g i x)^2+
          (T i-x)*(↑(2:ℕ)*(h x*g i x)^(2-1)*(h' x*g i x+h x*g' i x)) =
          u i x*v i x-(h x)^2*(g i x)^2  := by
        dsimp only [u,v]; ring
      dsimp only [W,Pi.pow_apply,Pi.mul_apply,id_eq]
      simp only [e,sum_sub_distrib,← mul_sum,gn,mul_one]
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := F)
        (f' := fun x => W x-(h x)^2)
      (fun x _ => der x) ((cw.sub (hc.pow 2)).intervalIntegrable a b)
    have sqi : IntervalIntegrable (fun x => (h x)^2) volume a b := (hc.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (cw.intervalIntegrable _ _) sqi,hn] at ft
    simp [F,ha,hb] at ft; linarith
  have vj : (∫ x in a..b, V x) = J := by
    dsimp only [V,J]
    simp_rw [energy]
    rw [intervalIntegral.integral_const_mul]
  have quad (s : ℝ) : 0 ≤ R-2*s+s^2*J := by
    have e x : (∑ i, (u i x-s*v i x)^2) = U x-2*s*W x+s^2*V x := by
      have e i : (u i x-s*v i x)^2=(u i x)^2-2*s*(u i x*v i x)+s^2*(v i x)^2 := by ring
      simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum]; rfl
    have nn := intervalIntegral.integral_nonneg (μ := volume) ab.le (f := fun x => ∑ i,
        (u i x-s*v i x)^2) (fun x _ => sum_nonneg fun i _ => sq_nonneg _)
    simp_rw [e] at nn
    have isw : IntervalIntegrable (fun x => 2*s*W x) volume a b :=
        (cw.const_mul _).intervalIntegrable _ _
    have isv : IntervalIntegrable (fun x => s^2*V x) volume a b :=
        (cv.const_mul _).intervalIntegrable _ _
    have isu : IntervalIntegrable (fun x => U x-2*s*W x) volume a b :=
        (cu.intervalIntegrable _ _).sub isw
    rw [intervalIntegral.integral_add isu isv,intervalIntegral.integral_sub
        (cu.intervalIntegrable _ _) isw,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,val,vj,mul_one] at nn
    exact nn
  have j0 : 0 ≤ J := vj ▸ intervalIntegral.integral_nonneg ab.le
      (fun x _ => sum_nonneg fun i _ => sq_nonneg (v i x))
  rcases j0.eq_or_lt with h | h
  · exfalso; have bad := quad (R+1); rw [← h,mul_zero,add_zero] at bad; linarith [quad 0]
  · have ok := quad (1/J); field_simp [h.ne'] at ok; nlinarith

end InformationTheory
