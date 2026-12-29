/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Real Filter
open scoped Topology

private lemma remainder (a t : ℝ) (ha : 0 < a) (small : |t / a| ≤ 1 / 2) :
    |a^2 * log (1+t/a) - a*t + t^2/2| ≤ 2*|t|^3/a := by
  have h := abs_log_sub_add_sum_range_le (x := -(t/a)) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ,sub_neg_eq_add] at h
  have den : 0 < 1-|t/a| := by linarith
  have d := (le_div_iff₀ den).mp h
  have scale : a^2 * |-(t/a)+(t/a)^2/2+log (1+t/a)| = |a^2*log (1+t/a)-a*t+t^2/2| := by
    calc _ = |a^2 * (-(t/a)+(t/a)^2/2+log (1+t/a))| := by rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
         _ = _ := by congr 1; field_simp; ring
  rw [← scale]; apply (le_div_iff₀ ha).mpr
  have half : |-(t/a)+(t/a)^2/2+log (1+t/a)| ≤ 2*|t/a|^3 := by
    nlinarith only [d,small,mul_nonneg (abs_nonneg (-(t/a)+(t/a)^2/2+log (1+t/a)))
      (sub_nonneg.mpr small)]
  have fac : 2*|t/a|^3 = (2*|t|^3)/a^3 := by rw [abs_div,abs_of_pos ha,div_pow]; ring
  rw [fac] at half
  have up := (le_div_iff₀ (pow_pos ha 3)).mp half; nlinarith only [up]

/-- **The Gaussian radial profile has a limiting shape at fixed distance from its peak.**
In dimension $k+2$ put $a=\sqrt{k+1}$ and $H(r)=r^{k+1}e^{-r^2/2}$. For $a+t>0$ the
ratio $H(a+t)/H(a)$ is at most $e^{-t^2/2}$. As the dimension tends to infinity, at every
fixed real displacement $t$ the ratio tends to $e^{-t^2}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.17(a–c), pp. 372–373, which asks for the centered-ball area
profile, maximizing radius and peak-height behavior. $H$ is the factor $r^{n-1}e^{-r^2/2}$ of
(11.46) with $n=k+2$, without its constant factor. The normalized profile at a fixed
displacement from the maximizing radius, its global envelope, and the limiting ratio are proved
here; this is not a new proof of the surface-area formula. -/
theorem gaussian_radial_mode_profile (t : ℝ) :
    let a := fun k : ℕ => sqrt ((k:ℝ)+1)
    let H := fun (k : ℕ) (r : ℝ) => r^(k+1) * exp (-r^2/2)
    (∀ k, 0 < a k+t → H k (a k+t) / H k (a k) ≤ exp (-t^2/2)) ∧
      Tendsto (fun k => H k (a k+t) / H k (a k)) atTop (𝓝 (exp (-t^2))) := by
  intro a H
  have ap k : 0 < a k := sqrt_pos_of_pos (by positivity)
  have sqA k : (a k)^2 = (k:ℝ)+1 := sq_sqrt (by positivity)
  let Z k := (a k)^2*log (1+t/a k)-a k*t+t^2/2
  have logForm k (ok : 0 < a k+t) : H k (a k+t)/H k (a k) = exp (Z k-t^2) := by
    dsimp only [H,Z]; rw [mul_div_mul_comm, ← div_pow,← exp_sub]
    have rr : (a k+t)/a k = 1+t/a k := by field_simp [(ap k).ne']
    have pos : 0 < 1+t/a k := rr ▸ div_pos ok (ap k)
    rw [rr,← exp_log pos, ← Real.exp_nat_mul,← exp_add, exp_log pos]; congr 1
    rw [sqA]; push_cast; nlinarith only [sqA k]
  have top : Tendsto a atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have van : Tendsto (fun k => t/a k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  refine ⟨?_, ?_⟩
  · intro k ok; rw [logForm k ok,exp_le_exp]; dsimp [Z]
    have p : 0 < 1+t/a k := by
      have eq : 1+t/a k = (a k+t)/a k := by field_simp [(ap k).ne']
      rw [eq]; exact div_pos ok (ap k)
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) (sq_nonneg (a k))
    have e : (a k)^2*(1+t/a k-1)=a k*t := by field_simp [(ap k).ne']; ring
    linarith only [e,h]
  · have hz : Tendsto Z atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      apply squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) _
        (tendsto_const_nhds.div_atTop top : Tendsto (fun k => (2*|t|^3)/a k) atTop (𝓝 0))
      filter_upwards [van.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1/2)] with k hk
      exact remainder _ _ (ap k) hk
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hz.sub_const (t^2))
    apply (show Tendsto (fun k => exp (Z k-t^2)) atTop (𝓝 (exp (-t^2))) by
      simpa [Function.comp_def] using h).congr'
    filter_upwards [top.eventually_gt_atTop (-t)] with k hk using (logForm k (by linarith)).symm

end MathlibExt.Probability
