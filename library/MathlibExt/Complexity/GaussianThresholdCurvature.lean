/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open ProbabilityTheory MeasureTheory Real Set Filter
open scoped Topology

/-- **Curvature and concavity of the Gaussian threshold profile.**
For $0<a<1$, let $Q(a)$ be the lower-tail quantile of the standard Gaussian and put
$U(a)=\varphi(Q(a))$, where $\varphi$ is its density. Give the profile value zero at both
endpoints. It is concave on $[0,1]$; in the interior $U'(a)=-Q(a)$ and
$U''(a)=-1/U(a)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.43, p. 139, which asks for the differential equation and
concavity of the profile of Definition 5.26, p. 125. Definition 5.26 defines the profile as
$\varphi\circ\Phi^{-1}$ with $\Phi$ the standard Gaussian cdf, and the endpoint values
$U(0)=U(1)=0$ appear in Section 11.4, p. 347; the first-derivative formula $U'=-Q$ is derived
here. -/
theorem gaussian_threshold_curvature :
    let Q := cdfQuantile (gaussianReal 0 1)
    let U := fun a : ℝ => if a ∈ Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 (Q a) else 0
    ConcaveOn ℝ (Icc 0 1) U ∧ ∀ a ∈ Ioo (0 : ℝ) 1,
      HasDerivAt U (-Q a) a ∧ HasDerivAt (deriv U) (-1 / U a) a := by
  intro Q U; let F := cdf (gaussianReal 0 1); let φ := gaussianPDFReal 0 1
  have strict : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  have range x : F x ∈ Ioo (0:ℝ) 1 :=
    ⟨(cdf_nonneg _ _).trans_lt (strict (sub_one_lt x)),
      (strict (lt_add_one x)).trans_le (cdf_le_one _ _)⟩
  have inverse a (ha : a∈Ioo (0:ℝ) 1) : F (Q a)=a :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) ha
  have φpos x : 0<φ x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have φder x : HasDerivAt φ (-x*φ x) x := by
    have eq : φ=fun z : ℝ => (sqrt (2*π))⁻¹*exp (-z^2/2) := by
      funext z; simp [φ,gaussianPDFReal_def]
    have d : HasDerivAt (fun z : ℝ => -z^2/2) (-x) x := by
      convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1; ring
    rw [eq]; convert d.exp.const_mul _ using 1; ring
  have qder a (ha : a∈Ioo (0:ℝ) 1) : HasDerivAt Q (φ (Q a))⁻¹ a := by
    apply HasDerivAt.of_local_left_inverse _ (hasDerivAt_stdNormal_cdf (Q a)) (φpos _).ne'
    · filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht using inverse t ht
    · apply tendsto_order.mpr; constructor
      · intro z hz
        have lt : F z<a := (strict hz).trans_eq (inverse _ ha)
        filter_upwards [lt_mem_nhds lt,isOpen_Ioo.mem_nhds ha] with t ht ht'
        exact strict.lt_iff_lt.mp (ht.trans_eq (inverse _ ht').symm)
      · intro z hz
        have gt : a<F z := (inverse _ ha).symm.trans_lt (strict hz)
        filter_upwards [gt_mem_nhds gt,isOpen_Ioo.mem_nhds ha] with t ht ht'
        exact strict.lt_iff_lt.mp ((inverse _ ht').trans_lt ht)
  have der a (ha : a∈Ioo (0:ℝ) 1) : HasDerivAt U (-Q a) a := by
    have h := (φder (Q a)).comp a (qder a ha)
    rw [show -Q a*φ (Q a)*(φ (Q a))⁻¹= -Q a by field_simp [(φpos _).ne']] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    simp only [U,ht,ite_true,Function.comp_apply,φ]
  have second a (ha : a∈Ioo (0:ℝ) 1) : HasDerivAt (deriv U) (-1/U a) a := by
    have h := (qder a ha).neg
    rw [show -1/U a= -(φ (Q a))⁻¹ by simp only [U,ha,ite_true,φ,neg_div,one_div]]
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht using (der t ht).deriv
  have tail : Tendsto φ atTop (𝓝 0) := by
    have d : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2≠0)).atTop_div_const (by norm_num)
    have e := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp d)
    simpa [φ,gaussianPDFReal_def,Function.comp_def,neg_div] using e.const_mul (sqrt (2*π))⁻¹
  have up : Tendsto Q (𝓝[<] (1:ℝ)) atTop := by
    apply tendsto_atTop.2; intro z
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (range z).2),self_mem_nhdsWithin] with a ha h1
    exact (strict.le_iff_le.mp (ha.le.trans_eq (inverse a ⟨(range z).1.trans ha,h1⟩).symm))
  have down : Tendsto (fun a => -Q a) (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop.2; intro z
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (range (-z)).1),self_mem_nhdsWithin]
      with a ha h0
    have := strict.le_iff_le.mp ((inverse a ⟨h0,ha.trans (range _).2⟩).le.trans ha.le)
    linarith
  have zero : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply (tail.comp down).congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with a h0 h1
    change φ (-Q a)=U a; dsimp only [U]; rw [ite_eq_left (show a∈Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    simp [φ,gaussianPDFReal_def]
  have one : Tendsto U (𝓝[<] (1:ℝ)) (𝓝 0) := by
    apply (tail.comp up).congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with a h1 h0
    change φ (Q a)=U a; dsimp only [U]; rw [ite_eq_left (show a∈Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
  have continuous : ContinuousOn U (Icc 0 1) := by
    intro a ha; rcases ha.1.eq_or_lt with eq|p
    · subst a; apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
      apply continuousWithinAt_Ioi_iff_Ici.mp; simpa [ContinuousWithinAt,U] using zero
    rcases ha.2.eq_or_lt with eq|p'
    · subst a; apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
      apply continuousWithinAt_Iio_iff_Iic.mp; simpa [ContinuousWithinAt,U] using one
    exact (der a ⟨p,p'⟩).continuousAt.continuousWithinAt
  refine ⟨concaveOn_of_deriv2_nonpos (convex_Icc ..) continuous ?_ ?_ ?_,
    fun a ha => ⟨der a ha,second a ha⟩⟩
  all_goals rw [interior_Icc]; intro x hx
  · exact (der x hx).differentiableAt.differentiableWithinAt
  · exact (second x hx).differentiableAt.differentiableWithinAt
  · change deriv (deriv U) x≤0; rw [(second x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (by simpa only [U,hx,ite_true,φ] using (φpos (Q x)).le)

end MathlibExt.Complexity
