/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set Filter MeasureTheory
open scoped Topology

/-- **The optimal cubic correction in the log-odds expansion grows with the parameter.**
For $0<x<1$ put $R(x)=(\log((1+x)/(1-x))-2x)/x^3$. This quantity increases strictly
and tends to $2/3$ at zero. On $0<x\le1/2$, the smallest constant $C$ for which
$((1-x)/(1+x))^{1/x}\ge\exp(-2-Cx^2)$ throughout is $8(\log 3-1)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.30(b), p. 276, which asks for the weaker bound with $C=1$ on
$0<\delta\le1/2$, an exponential lower bound on the correlation factor in the KKL estimate. The
strict monotonicity of $R$ on $0<x<1$, its limit $2/3$ at zero, and the sharp coefficient
$8(\log 3-1)$ on $0<x\le1/2$ are derived here. No maximum-influence theorem is claimed. -/
theorem kkl_logarithmic_correction :
    let R := fun x : ℝ => (log ((1+x)/(1-x))-2*x)/x^3
    StrictMonoOn R (Ioo 0 1) ∧ Tendsto R (𝓝[>] 0) (𝓝 (2/3)) ∧
      ∀ C : ℝ, (∀ x∈Ioc (0:ℝ) (1/2), exp (-2-C*x^2) ≤ ((1-x)/(1+x))^(1/x)) ↔
        8*(log 3-1) ≤ C := by
  intro R
  let K x t : ℝ := 2*t^2/(1-(x*t)^2)
  have pos {x t : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : 0<1-(x*t)^2 := by
    have v := mul_le_mul_of_nonneg_left ht.2 hx.1.le
    have z := mul_nonneg hx.1.le ht.1
    nlinarith only [mul_pos (by linarith only [v,hx.2] : 0<1-x*t) (show 0<1+x*t by linarith)]
  have con {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : ContinuousOn (K x) (Icc 0 1) := by
    intro t ht; dsimp [K]; fun_prop (disch := exact (pos hx ht).ne')
  have rep {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : (∫ t in (0:ℝ)..1,K x t)=R x := by
    let F t := (log (1+x*t)-log (1-x*t)-2*x*t)/x^3
    have der t (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (K x t) t := by
      have u := (hasDerivAt_id t).const_mul x
      have p : 0<1+x*t := by nlinarith [mul_nonneg hx.1.le ht.1]
      have m : 0<1-x*t := by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hx.1.le,hx.2]
      have d := (((((u.const_add 1).log p.ne').sub ((u.const_sub 1).log m.ne')).sub
        ((hasDerivAt_id t).const_mul (2*x))).div_const (x^3))
      apply d.congr_deriv; dsimp [K]; rw [show 1-(x*t)^2=(1+x*t)*(1-x*t) by ring]
      field_simp [p.ne',m.ne',hx.1.ne',(pos hx ht).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => der t (by simpa using ht))
      ((con hx).intervalIntegrable_of_Icc (by norm_num))]
    simp [F,R,log_div (by linarith [hx.1] : 1+x≠0) (sub_pos.mpr hx.2).ne']
  have mono : StrictMonoOn R (Ioo 0 1) := by
    intro x hx y hy hxy; rw [← rep hx,← rep hy]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    · norm_num
    · simpa using con hx
    · simpa using con hy
    · intro t ht; dsimp [K]
      apply div_le_div_of_nonneg_left (by positivity) (pos hy (Set.Ioc_subset_Icc_self ht))
      have le := mul_le_mul_of_nonneg_right hxy.le ht.1.le
      nlinarith only [sq_le_sq₀ (mul_nonneg hx.1.le ht.1.le) (mul_nonneg hy.1.le ht.1.le) |>.mpr le]
    · refine ⟨1,by norm_num,?_⟩; dsimp [K]; simp only [mul_one,one_pow]
      apply div_lt_div_of_pos_left (by norm_num)
        (by simpa using pos hy (show (1:ℝ)∈Icc 0 1 by norm_num))
      exact sub_lt_sub_left ((sq_lt_sq₀ hx.1.le hy.1.le).mpr hxy) _
  refine ⟨mono,?_,?_⟩
  · have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo (0:ℝ) 1 := by
      have lt1 := gt_mem_nhds (by norm_num : (0:ℝ)<1)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds lt1] with x h h' using ⟨h,h'⟩
    have approx : ∀ᶠ x in 𝓝[>] (0:ℝ), |R x-2/3| ≤ 2*x^2/(1-x^2) := near.mono fun x hx => by
      have h := sum_range_sub_log_div_le (x := x) (by simpa [abs_of_pos hx.1] using hx.2) 2
      norm_num [Finset.sum_range_succ,abs_of_pos hx.1] at h
      have e : R x-2/3 = (2/x^3)*(1/2*log ((1+x)/(1-x))-(x+x^3/3)) := by
        dsimp [R]; field_simp [hx.1.ne']; ring
      have xp := hx.1
      rw [e,abs_mul,abs_of_pos (by positivity : 0<2/x^3)]
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤2/x^3)).trans_eq
      field_simp [hx.1.ne']
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) approx
    have cont : ContinuousAt (fun x : ℝ => 2*x^2/(1-x^2)) 0 := by fun_prop (disch := norm_num)
    simpa using cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · intro C
    have eq {x : ℝ} (hx : x∈Ioc (0:ℝ) (1/2)) :
        exp (-2-C*x^2) ≤ ((1-x)/(1+x))^(1/x) ↔ R x≤C := by
      have h1 : 0<1-x := by linarith [hx.2]
      have h2 : 0<1+x := by linarith [hx.1]
      rw [rpow_def_of_pos (div_pos h1 h2),exp_le_exp,log_div h1.ne' h2.ne']
      dsimp [R]; rw [log_div h2.ne' h1.ne',div_le_iff₀ (pow_pos hx.1 3)]
      rw [mul_one_div,le_div_iff₀ hx.1]; constructor <;> intro h <;> linarith only [h]
    have half : R (1/2)=8*(log 3-1) := by norm_num [R]; ring
    constructor
    · intro h; rw [← half]; exact (eq (by norm_num : (1/2:ℝ)∈Ioc 0 (1/2))).mp (h _ (by norm_num))
    · intro h x hx; apply (eq hx).mpr
      exact (mono.monotoneOn ⟨hx.1,by linarith [hx.2]⟩ (by norm_num) hx.2).trans (half.trans_le h)

end MathlibExt.Complexity
