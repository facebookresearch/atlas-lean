/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

private abbrev μ := gaussianReal 0 1
private abbrev Q := cdfQuantile μ
private abbrev φ := gaussianPDFReal 0 1

private lemma qder {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : HasDerivAt Q (φ (Q a))⁻¹ a := by
  have strict := strictMono_cdf_gaussianReal (0:ℝ) (v := 1) one_ne_zero
  have inv {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) : cdf μ (Q u)=u :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu
  apply HasDerivAt.of_local_left_inverse _ (hasDerivAt_stdNormal_cdf _)
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with t h using inv h
  · apply tendsto_order.mpr; constructor
    · intro z hz; have h := (strict hz).trans_eq (inv ha)
      filter_upwards [lt_mem_nhds h,isOpen_Ioo.mem_nhds ha] with t ht h' using
        strict.lt_iff_lt.mp (ht.trans_eq (inv h').symm)
    · intro z hz; have h := (inv ha).symm.trans_lt (strict hz)
      filter_upwards [gt_mem_nhds h,isOpen_Ioo.mem_nhds ha] with t ht h' using
        strict.lt_iff_lt.mp ((inv h').trans_lt ht)

/-- **Slopes of Gaussian quadrant acceptance in marginal probability coordinates.**
For $-1<r<1$ use the standard bivariate normal law with correlation $r$: at first
coordinate $x$ the second is normal with mean $rx$ and variance $1-r^2$. Let $B(a,b)$
be its mass below both standard normal quantiles $t=\Phi^{-1}(a)$ and $u=\Phi^{-1}(b)$.
For $0<a,b<1$ its partial derivatives in $a$ and $b$ are respectively
$\Phi((u-rt)/\sqrt{1-r^2})$ and $\Phi((t-ru)/\sqrt{1-r^2})$, with $\Phi$ the standard
normal lower-tail distribution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.77 and Exercise 11.19(d), pp. 373–374, which ask for the
partial derivatives of the Gaussian quadrant probability in its marginal probabilities. The
formulas below use interior marginal probabilities and nondegenerate correlation; the density
representation and the derivative proof are supplied here. -/
theorem gaussian_quadrant_slopes (r : Set.Ioo (-1 : ℝ) 1) :
    let V := 1-(r:ℝ)^2
    let v := V.toNNReal
    let F := cdf (gaussianReal 0 1)
    let q := cdfQuantile (gaussianReal 0 1)
    let B := fun a b : ℝ => ∫ x in Iic (q a), ∫ y in Iic (q b),
      gaussianPDFReal 0 1 x * gaussianPDFReal (r*x) v y
    ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun z => B z b) (F ((q b-r*q a)/sqrt V)) a ∧
      HasDerivAt (B a) (F ((q a-r*q b)/sqrt V)) b := by
  intro V v F q B a ha b hb
  have vp : 0<V := by
    dsimp [V]; nlinarith only [mul_pos (sub_pos.mpr r.property.2)
      (show 0<1+(r:ℝ) by linarith [r.property.1])]
  have val : (v:ℝ)=V := by simp [v,vp.le]
  have vn : v≠0 := by intro e; rw [e,NNReal.coe_zero] at val; linarith
  let K := fun x y : ℝ => φ x*gaussianPDFReal (r*x) v y
  have kcont : Continuous (Function.uncurry K) := by
    dsimp [K,gaussianPDFReal_def,Function.uncurry]; fun_prop
  have sym x y : K x y=K y x := by
    dsimp only [K,φ,gaussianPDFReal_def]; simp only [NNReal.coe_one,mul_one,sub_zero,val]
    rw [mul_mul_mul_comm,mul_mul_mul_comm _ _ (sqrt (2*π*V))⁻¹, ← exp_add, ← exp_add]
    congr 2; field_simp; dsimp only [V]; ring
  have kn x y : 0≤K x y := mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)
  have integr : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply (integrable_prod_iff kcont.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (integrable_gaussianPDFReal (r*x) v).const_mul (φ x)),?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (kn _ _)]
    dsimp only [K]; simp_rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ vn,mul_one]
    exact integrable_gaussianPDFReal 0 1
  have swap s t : B s t=B t s := by
    have I : Integrable (Function.uncurry K) ((volume.restrict (Iic (q s))).prod
        (volume.restrict (Iic (q t)))) := by rw [Measure.prod_restrict]; exact integr.integrableOn
    change (∫ x in Iic (q s),∫ y in Iic (q t),K x y)=_
    rw [integral_integral_swap I]; apply setIntegral_congr_fun measurableSet_Iic; intro x _
    apply setIntegral_congr_fun measurableSet_Iic; intro y _; exact sym y x
  have reduce x t : (∫ y in Iic t,K x y)=φ x*F ((t-r*x)/sqrt V) := by
    dsimp only [K]; rw [integral_const_mul]; congr 1
    rw [← val, ← cdf_gaussianReal_eq_std (r*x) t vn,cdf_eq_real,measureReal_def,
      gaussianReal_apply_eq_integral _ vn,ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Iic fun y _ => gaussianPDFReal_nonneg _ _ _
  have first (a b : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
      HasDerivAt (fun z => B z b) (F ((q b-r*q a)/sqrt V)) a := by
    let W x := φ x*F ((q b-r*x)/sqrt V)
    have wc : Continuous W := by
      apply Continuous.mul
      · dsimp only [φ,gaussianPDFReal_def]; fun_prop
      · exact (continuous_cdf_gaussianReal 0 one_ne_zero).comp (by fun_prop)
    have wi : Integrable W := (integrable_gaussianPDFReal 0 1).mono' wc.aestronglyMeasurable
      (ae_of_all _ fun x => by
        change ‖φ x*F ((q b-r*x)/sqrt V)‖≤φ x
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg ..) (cdf_nonneg ..))]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg ..) (cdf_le_one ..))
    have ft : HasDerivAt (fun t => ∫ x in Iic t,W x) (W (q a)) (q a) := by
      have h := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := q a)
        (wc.intervalIntegrable ..) (wc.stronglyMeasurableAtFilter ..) wc.continuousAt).const_add
          (∫ x in Iic 0,W x)
      apply h.congr_of_eventuallyEq; apply Eventually.of_forall; intro y
      have eq := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y)
        wi.integrableOn wi.integrableOn
      linarith only [eq]
    have h := ft.comp a (qder ha); dsimp only [W] at h
    rw [show φ (q a)*F ((q b-r*q a)/sqrt V)*(φ (q a))⁻¹=F ((q b-r*q a)/sqrt V) by
      field_simp [(gaussianPDFReal_pos 0 1 _ one_ne_zero).ne']] at h
    apply h.congr_of_eventuallyEq; apply Eventually.of_forall; intro y
    change (∫ x in Iic (q y),∫ z in Iic (q b),K x z)=_
    simp_rw [reduce]; rfl
  exact ⟨first a b ha,(first b a hb).congr_of_eventuallyEq (Eventually.of_forall (swap a))⟩

end
end MathlibExt.Complexity
