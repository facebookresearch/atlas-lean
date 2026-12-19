/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Sqrt

namespace InformationTheory

open Real MeasureTheory Finset

/-- **Integrated Fisher energy controls Hellinger distance along a smooth path.**
On a finite alphabet take a continuously differentiable real amplitude $u_i(t)$ per symbol,
with derivative $g_i$. Between real parameters $a<b$, the sum of squared changes of the
nonnegative square roots $|u_i|$ is at most $(b-a)\int_a^b\sum_i g_i(t)^2\,dt$. When
$p_i(t)=u_i(t)^2$ sums to one, this is the squared Hellinger distance between the endpoints,
with no factor one half, bounded by $(b-a)/4$ times integrated square-root Fisher information
$J(t)=4\sum_i g_i(t)^2$. The inequality itself needs no normalization or common support.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.5(b), (VI.5), p. 661. The exercise asks for a bound on
squared Hellinger distance by the averaged Fisher information for a parametric family of laws.
The finite-amplitude formulation, including signed amplitudes, unnormalized paths and zero
coordinates, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_fisher_path {I : Type*} [Fintype I] {a b : ℝ} (ab : a < b)
    (u g : I → ℝ → ℝ) (der : ∀ i t, HasDerivAt (u i) (g i t) t) (cg : ∀ i, Continuous (g i)) :
    (∑ i, (√((u i b) ^ 2) - √((u i a) ^ 2)) ^ 2) ≤
      (b - a) / 4 * ∫ t in a..b, 4 * ∑ i, (g i t) ^ 2 := by
  have each i : (|u i b|-|u i a|)^2 ≤ (b-a)*∫ t in a..b, (g i t)^2 := by
    let c := (u i b-u i a)/(b-a)
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ => der i t) ((cg i).intervalIntegrable _ _)
    have nn := intervalIntegral.integral_nonneg (μ := volume) ab.le
      (f := fun t => (g i t-c)^2) (fun t _ => sq_nonneg _)
    have e t : (g i t-c)^2 = (g i t)^2-2*c*g i t+c^2 := by ring
    have s1 : IntervalIntegrable (fun t => (g i t)^2) volume a b :=
      ((cg i).pow 2).intervalIntegrable _ _
    have s2 : IntervalIntegrable (fun t => 2*c*g i t) volume a b :=
      ((cg i).const_mul _).intervalIntegrable _ _
    simp_rw [e] at nn; rw [intervalIntegral.integral_add (s1.sub s2) intervalIntegrable_const,
      intervalIntegral.integral_sub s1 s2,intervalIntegral.integral_const_mul,ft,
      intervalIntegral.integral_const] at nn
    simp only [smul_eq_mul] at nn
    have ce : c*(b-a)=u i b-u i a := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
    have sq : (u i b-u i a)^2 ≤ (b-a)*∫ t in a..b, (g i t)^2 := by
      rw [← ce] at nn ⊢; nlinarith [mul_nonneg (sub_pos.mpr ab).le nn]
    have ar := abs_abs_sub_abs_le_abs_sub (u i b) (u i a)
    exact (sq_le_sq.mpr ar).trans sq
  simp_rw [sqrt_sq_eq_abs]; rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun i t => (g i t)^2)
    (fun i _ => ((cg i).pow 2).intervalIntegrable a b)]
  have h := sum_le_sum (s := univ) fun i _ => each i
  rw [← mul_sum] at h; linarith

end InformationTheory
