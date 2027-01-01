/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

/-- **Gaussian maxima at the one-exceedance quantile.**
For $n\ge2$ independent standard normals let $b_n$ be the normal quantile with upper
tail $1/n$. For every real $x$, the probability their maximum is at most $b_n+x/b_n$
tends to $\exp(-\exp(-x))$. More generally, displacing any large threshold $t$ by
$x/t$ multiplies its upper-tail probability asymptotically by $\exp(-x)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, defines the standard normal density, distribution
and tail. The tail-shift ratio and the quantile-normalized maximum limit are proved here. -/
theorem gaussian_maximum_quantile_limit (x : ℝ) :
    let F := cdf (gaussianReal 0 1)
    let Q := fun t => 1-F t
    let b := fun n : ℕ => cdfQuantile (gaussianReal 0 1) (1-1/(n:ℝ))
    Tendsto (fun t : ℝ => Q (t+x/t)/Q t) atTop (𝓝 (exp (-x))) ∧
      Tendsto (fun n : ℕ => (F (b n+x/b n))^n) atTop (𝓝 (exp (-exp (-x)))) := by
  intro F Q b
  let φ := gaussianPDFReal 0 1
  have pφ t : 0<φ t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have der t : HasDerivAt Q (-φ t) t := by
    simpa [Q,F,φ] using (hasDerivAt_stdNormal_cdf t).const_sub 1
  have tail : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q,F,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_cdf_atTop (gaussianReal 0 1))
  have small : Tendsto (fun t : ℝ => x/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have inf : Tendsto (fun t : ℝ => t+x/t) atTop atTop := tendsto_atTop.2 fun a => by
    filter_upwards [eventually_ge_atTop (a+1),
      small.eventually (lt_mem_nhds (by norm_num : -1<(0:ℝ)))] with t h₁ h₂
    linarith
  have ratio : Tendsto (fun t : ℝ => Q (t+x/t)/Q t) atTop (𝓝 (exp (-x))) := by
    let d := fun t : ℝ => 1-x/t^2
    have dshift t (ht : 0<t) : HasDerivAt (fun z : ℝ => z+x/z) (d t) t := by
      convert (hasDerivAt_id t).fun_add ((hasDerivAt_const t x).div (hasDerivAt_id t) ht.ne') using
        1 <;> first | rfl | (dsimp [d]; ring)
    apply HasDerivAt.lhopital_zero_atTop_on_Ioi (a := 0)
      (fun t ht => (der _).comp t (dshift t ht)) (fun t _ => der t) (fun t _ => neg_ne_zero.mpr (pφ
        t).ne') (tail.comp inf) tail
    have dd : Tendsto d atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := x)).div_atTop (tendsto_pow_atTop (by decide : 2≠0)
        : Tendsto (fun t : ℝ => t^2) atTop atTop)
      simpa [d] using (tendsto_const_nhds (x := (1:ℝ))).sub h
    have expLim : Tendsto (fun t : ℝ => exp (-x-(x/t)^2/2)) atTop (𝓝 (exp (-x))) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := -x)).sub ((small.pow 2).div_const 2))
    have lim := expLim.mul dd; rw [mul_one] at lim; apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have e : -((t+x/t)^2)/2= -t^2/2+(-x-(x/t)^2/2) := by field_simp; ring
    have pdf (u : ℝ) : φ u=(sqrt (2*π))⁻¹*exp (-u^2/2) := by simp [φ,gaussianPDFReal_def]
    rw [pdf,pdf,e,exp_add]; field_simp
  refine ⟨ratio,?_⟩
  have tendN : Tendsto (fun n : ℕ => 1-1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have inverse : ∀ᶠ n in atTop,F (b n)=1-1/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
    constructor <;> have h : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
    · exact sub_lt_self _ (by positivity)
  have big : Tendsto b atTop atTop := tendsto_atTop.2 fun t => by
    have lt : F t<1 := (strictMono_cdf_gaussianReal 0 one_ne_zero (lt_add_one t)).trans_le
      (cdf_le_one _ _)
    filter_upwards [tendN.eventually (lt_mem_nhds lt),inverse] with n h e
    exact ((strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp (h.trans_eq e.symm)).le
  have rate : Tendsto (fun n : ℕ => (n:ℝ)*(-Q (b n+x/b n))) atTop (𝓝 (-exp (-x))) := by
    apply (ratio.comp big).neg.congr'; filter_upwards [inverse,eventually_gt_atTop (0:ℕ)] with n e h
    dsimp only [Function.comp_apply,Pi.neg_apply,Q]; rw [e]; field_simp; ring
  have limit := tendsto_one_add_pow_exp_of_tendsto rate
  simpa only [Q,neg_sub,add_sub_cancel] using limit

end MathlibExt.Probability
