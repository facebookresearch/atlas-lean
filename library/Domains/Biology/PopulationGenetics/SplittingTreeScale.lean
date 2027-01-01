/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTreeBranching
public import MathlibExt.Probability.ProbabilityGeneratingFunction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.MeasureTheory.Measure.LaplaceDeterminacy

/-!
# The population size of a splitting tree and its scale function

For a splitting tree with lifetime law `PV` and birth rate `b`, whose population size at time `u` is
`N_u`, this file shows that the scale function `W` of the lifespan measure `b PV` gives the
generating functions of `N_u`, integrated in time: for `s ∈ [0, 1]` and `t ≥ 0`,
`exp (b ∫_0^t (1 - E[s^{N_u}]) du) = (1 - s) W(t) + s` (`exp_integral_one_sub_pgf_popSize`). It also
proves the renewal equation of the generating function of `N_t` (`ofReal_pgf_popSize`).

## References

* N. Champagnat and A. Lambert, *Splitting trees with neutral Poissonian mutations I: Small
  families*, Stochastic Process. Appl. 122 (2012), 1003–1033, Section 2 in the numbering of
  arXiv:1009.0680 (not read; unverified), for the case `s = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathlibExt.Probability
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.SplittingTree

/-! ### The exponential of a primitive -/

section Primitive

variable {f : ℝ → ℝ} {b : ℝ}

private lemma intervalIntegrable_of_bounded (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hfb : ∀ t, f t ≤ b) (x y : ℝ) : IntervalIntegrable f volume x y :=
  (intervalIntegrable_const (c := b)).mono_fun hf.aestronglyMeasurable (ae_of_all _ fun s ↦ by
    change ‖f s‖ ≤ ‖b‖
    rw [Real.norm_of_nonneg (hf0 s), Real.norm_of_nonneg ((hf0 s).trans (hfb s))]
    exact hfb s)

-- For `0 ≤ f ≤ b < x`, the function `t ↦ (x - f t) exp (∫_0^t f - x t)` has integral `1` over
-- `(0, ∞)`.
private lemma integral_sub_mul_exp_primitive (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hfb : ∀ t, f t ≤ b) {x : ℝ} (hx : b < x) :
    IntegrableOn (fun t ↦ (x - f t) * Real.exp ((∫ u in (0 : ℝ)..t, f u) - x * t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (x - f t) * Real.exp ((∫ u in (0 : ℝ)..t, f u) - x * t) = 1 := by
  have hfi := intervalIntegrable_of_bounded hf hf0 hfb
  have hb0 : 0 ≤ b := (hf0 0).trans (hfb 0)
  set G : ℝ → ℝ := fun t ↦ (∫ u in (0 : ℝ)..t, f u) - x * t with hG
  have hprim : Continuous fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u :=
    intervalIntegral.continuous_primitive hfi 0
  have hGc : Continuous G := by fun_prop
  have hGle : ∀ t, 0 ≤ t → G t ≤ -(x - b) * t := fun t ht ↦ by
    have h1 : ∫ u in (0 : ℝ)..t, f u ≤ ∫ _ in (0 : ℝ)..t, b :=
      intervalIntegral.integral_mono_on ht (hfi _ _) (by simp) fun u _ ↦ hfb u
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    simp only [hG]
    nlinarith
  have hloc : LocallyIntegrable f volume := by
    refine (locallyIntegrable_const b).mono hf.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 s), Real.norm_of_nonneg hb0]
    exact hfb s
  have hint : IntegrableOn (fun t ↦ (x - f t) * Real.exp (G t)) (Ioi 0) := by
    have h1 : IntegrableOn (fun t ↦ x * Real.exp (-(x - b) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (sub_pos.2 hx)).const_mul x
    refine h1.mono' ((measurable_const.sub hf).mul
      (Real.measurable_exp.comp hGc.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h2 : 0 ≤ x - f t := by linarith [hfb t]
    rw [norm_mul, Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (by linarith [hf0 t]) (Real.exp_le_exp.2 (hGle t (le_of_lt ht)))
      (Real.exp_pos _).le (by linarith)
  refine ⟨hint, ?_⟩
  -- The fundamental theorem of calculus for the absolutely continuous function `exp ∘ G`.
  have hFTC : ∀ R, 0 ≤ R → ∫ t in (0 : ℝ)..R, (x - f t) * Real.exp (G t) =
      1 - Real.exp (G R) := by
    intro R hR
    have hGac : AbsolutelyContinuousOnInterval G 0 R := by
      have h1 : AbsolutelyContinuousOnInterval (fun t ↦ ∫ u in (0 : ℝ)..t, f u) 0 R :=
        (hfi 0 R).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
      have h2 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ x * t) 0 R :=
        ((LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval).const_mul x
      exact h1.sub h2
    obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).locallyLipschitz.locallyLipschitzOn
      (s := G '' uIcc 0 R)
      |>.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image hGc)
    have hFac : AbsolutelyContinuousOnInterval (Real.exp ∘ G) 0 R :=
      hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hGac
    have h3 := hFac.integral_deriv_eq_sub
    have h4 : ∫ t in (0 : ℝ)..R, deriv (Real.exp ∘ G) t =
        ∫ t in (0 : ℝ)..R, -((x - f t) * Real.exp (G t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht _
      have h5 : HasDerivAt G (f t - x) t := by
        have := (ht 0).fun_sub ((hasDerivAt_id' t).const_mul x)
        rwa [mul_one] at this
      have h6 : HasDerivAt (Real.exp ∘ G) (Real.exp (G t) * (f t - x)) t := h5.exp
      rw [h6.deriv]
      ring
    rw [h4, intervalIntegral.integral_neg] at h3
    have h7 : G 0 = 0 := by simp [hG]
    simp only [Function.comp_apply, h7, Real.exp_zero] at h3
    linarith
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ 1 - Real.exp (G R)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-(x - b) * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (sub_pos.2 hx)))
    refine squeeze_zero' (Eventually.of_forall fun R ↦ (Real.exp_pos _).le) ?_ h1
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact Real.exp_le_exp.2 (hGle R hR)
  have hlim3 : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (x - f t) * Real.exp (G t)) atTop
      (𝓝 (1 - 0)) :=
    hlim2.congr' (by filter_upwards [eventually_ge_atTop 0] with R hR using (hFTC R hR).symm)
  rw [sub_zero] at hlim3
  exact tendsto_nhds_unique hlim1 hlim3

end Primitive

/-! ### The renewal equation of the generating function -/

section Law

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)

theorem measurable_popSize_apply (t : ℝ) : Measurable fun ω : Sample ↦ popSize ω t :=
  measurable_popSize.comp measurable_prodMk_left

theorem measurable_pgf_popSize (s : ℝ) :
    Measurable fun t ↦ pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s := by
  have h : Measurable fun p : ℝ × Sample ↦ s ^ popSize p.2 p.1 :=
    measurable_const.pow measurable_popSize
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem pgf_popSize_nonneg {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    0 ≤ pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s :=
  integral_nonneg fun _ ↦ pow_nonneg hs _

theorem pgf_popSize_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s ≤ 1 := by
  have h := integral_mono (integrable_pow_of_abs_le_one (μ := measure PV hb hν)
    (measurable_popSize_apply t) (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)) (integrable_const (1 : ℝ))
    fun ω ↦ pow_le_one₀ hs.1 hs.2
  simpa [pgf] using h

-- The renewal equation of the generating function of the population size: the ancestor lives for a
-- time `v`, bears children at rate `b` until time `t` or its death, and each child founds an
-- independent copy of the tree.
theorem ofReal_pgf_popSize (hPV0 : PV {0} = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal (pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s) =
      ∫⁻ v, ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else 1) *
        ENNReal.ofReal (Real.exp (-(b * ∫ a in (0 : ℝ)..ageAt t v,
          (1 - pgf (fun ω ↦ popSize ω (t - a)) (measure PV hb hν) s)))) ∂PV := by
  have hc : Measurable fun v : ℝ≥0∞ ↦ ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else 1) :=
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const).ennreal_ofReal
  have hg : Measurable (Function.uncurry fun (a : ℝ) (ω : Sample) ↦ s ^ popSize ω (t - a)) :=
    measurable_const.pow (measurable_popSize.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have h := lintegral_mul_prod_subtree PV hb hν hc (measurable_ageAt t) hg
    (fun a ω ↦ pow_nonneg hs.1 _) (fun a ω ↦ pow_le_one₀ hs.1 hs.2)
  simp only [pgf]
  rw [← h, ofReal_integral_eq_lintegral_ofReal
    (integrable_pow_of_abs_le_one (measurable_popSize_apply t)
      (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)) (ae_of_all _ fun ω ↦ pow_nonneg hs.1 _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isRegularTree PV hb hν hPV0] with ω hω
  rw [hω.popSize_eq ht, pow_add, ENNReal.ofReal_mul (pow_nonneg hs.1 _),
    ← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ pow_nonneg hs.1 _]
  congr 2
  split_ifs <;> simp

-- The birth rate times the defect `1 - E[s^{N_u}]` of the generating function of the population
-- size.
private noncomputable def defect (s u : ℝ) : ℝ :=
  b * (1 - pgf (fun ω ↦ popSize ω u) (measure PV hb hν) s)

-- The primitive of `defect` that vanishes at `0`.
private noncomputable def defectPrimitive (s t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, defect PV hb hν s u

private lemma measurable_defect (s : ℝ) : Measurable (defect PV hb hν s) :=
  measurable_const.mul (measurable_const.sub (measurable_pgf_popSize PV hb hν s))

private lemma defect_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) : 0 ≤ defect PV hb hν s u :=
  mul_nonneg hb.le (sub_nonneg.2 (pgf_popSize_le_one PV hb hν hs u))

private lemma defect_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) : defect PV hb hν s u ≤ b :=
  mul_le_of_le_one_right hb.le (sub_le_self _ (pgf_popSize_nonneg PV hb hν hs.1 u))

private lemma continuous_defectPrimitive {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Continuous (defectPrimitive PV hb hν s) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_bounded
    (measurable_defect PV hb hν s) (defect_nonneg PV hb hν hs) (defect_le PV hb hν hs)) 0

-- The renewal equation in terms of the exponential of the primitive of the defect.
private lemma ofReal_pgf_mul_exp (hPV0 : PV {0} = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal (pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s) *
        ENNReal.ofReal (Real.exp (defectPrimitive PV hb hν s t)) =
      ∫⁻ v, ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else
        Real.exp (defectPrimitive PV hb hν s (t - v.toReal))) ∂PV := by
  have hfi := intervalIntegrable_of_bounded
    (measurable_defect PV hb hν s) (defect_nonneg PV hb hν hs) (defect_le PV hb hν hs)
  rw [ofReal_pgf_popSize PV hb hν hPV0 hs ht, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v ↦ ?_
  have hint : ∀ τ : ℝ, b * ∫ a in (0 : ℝ)..τ,
      (1 - pgf (fun ω ↦ popSize ω (t - a)) (measure PV hb hν) s) =
      defectPrimitive PV hb hν s t - defectPrimitive PV hb hν s (t - τ) := by
    intro τ
    rw [← intervalIntegral.integral_const_mul]
    change ∫ a in (0 : ℝ)..τ, defect PV hb hν s (t - a) = _
    rw [intervalIntegral.integral_comp_sub_left (defect PV hb hν s) t, sub_zero]
    exact (intervalIntegral.integral_interval_sub_left (hfi 0 t) (hfi 0 (t - τ))).symm
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hint]
  by_cases hv : ENNReal.ofReal t ≤ v
  · have hage : ((ageAt t v : ℝ≥0) : ℝ) = t := by
      rw [ageAt, min_eq_left hv]
      exact Real.coe_toNNReal t ht
    rw [ite_eq_left hv, ite_eq_left hv, hage]
    simp [defectPrimitive]
  · have hage : ((ageAt t v : ℝ≥0) : ℝ) = v.toReal := by
      rw [ageAt, min_eq_right (not_le.1 hv).le]
      rfl
    rw [ite_eq_right hv, ite_eq_right hv, hage, ENNReal.ofReal_one, one_mul]
    congr 2
    ring

-- `e^{-x v}` for a lifetime `v`, with `e^{-∞} = 0`.
private noncomputable def discount (x : ℝ) (v : ℝ≥0∞) : ℝ :=
  if v = ∞ then 0 else Real.exp (-(x * v.toReal))

private lemma measurable_discount (x : ℝ) : Measurable (discount x) :=
  Measurable.ite (measurableSet_singleton ∞) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal).neg)

private lemma discount_nonneg (x : ℝ) (v : ℝ≥0∞) : 0 ≤ discount x v := by
  unfold discount
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

private lemma discount_le_one {x : ℝ} (hx : 0 ≤ x) (v : ℝ≥0∞) : discount x v ≤ 1 := by
  unfold discount
  split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (by have := v.toReal_nonneg; nlinarith [mul_nonneg hx this])

private lemma integrable_discount {x : ℝ} (hx : 0 ≤ x) : Integrable (discount x) PV :=
  Integrable.of_bound (measurable_discount x).aestronglyMeasurable 1 (ae_of_all _ fun v ↦ by
    rw [Real.norm_of_nonneg (discount_nonneg x v)]
    exact discount_le_one hx v)

include hb in
private lemma laplaceExponent_eq {x : ℝ} (hx : 0 ≤ x) :
    laplaceExponent (ENNReal.ofReal b • PV) x = x - b * (1 - ∫ v, discount x v ∂PV) := by
  have h : (fun r : ℝ≥0∞ ↦ if r = ∞ then (1 : ℝ) else 1 - Real.exp (-(x * r.toReal))) =
      fun r ↦ 1 - discount x r := by
    funext r
    unfold discount
    split_ifs <;> simp
  rw [laplaceExponent, h, integral_smul_measure, integral_sub (integrable_const _)
    (integrable_discount PV hx), ENNReal.toReal_ofReal hb.le]
  simp

include hb in
private lemma sub_le_laplaceExponent {x : ℝ} (hx : 0 ≤ x) :
    x - b ≤ laplaceExponent (ENNReal.ofReal b • PV) x := by
  rw [laplaceExponent_eq PV hb hx]
  have : 0 ≤ ∫ v, discount x v ∂PV := integral_nonneg (discount_nonneg x)
  nlinarith [mul_nonneg hb.le this]

-- The Laplace transform of the function of `t` that is `s` up to the lifetime `v` and
-- `Y (t - v)` after it.
private lemma lintegral_exp_mul_ite {Y : ℝ → ℝ} (hYc : Continuous Y) (hY0 : ∀ t, 0 ≤ Y t) {x : ℝ}
    (hx : 0 < x) (hYi : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * Y t) (Ioi 0)) {s : ℝ}
    (hs : 0 ≤ s) (v : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t))) *
        ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else Y (t - v.toReal)) =
      ENNReal.ofReal (s * (1 - discount x v) / x +
        discount x v * ∫ t in Ioi 0, Real.exp (-(x * t)) * Y t) := by
  have hexp : ∀ c : ℝ, IntegrableOn (fun t ↦ Real.exp (-(x * t))) (Ioi c) ∧
      ∫ t in Ioi c, Real.exp (-(x * t)) = Real.exp (-(x * c)) / x := fun c ↦ by
    have h1 := exp_neg_integrableOn_Ioi c hx
    have h2 := integral_exp_mul_Ioi (neg_lt_zero.2 hx) c
    simp only [neg_mul] at h1 h2
    exact ⟨h1, by rw [h2, neg_div_neg_eq]⟩
  by_cases hv : v = ∞
  · subst hv
    simp only [le_top, ite_true, discount, sub_zero, mul_one, zero_mul, add_zero]
    simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hexp 0).1.mul_const s)
      (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le hs), integral_mul_const, (hexp 0).2]
    congr 1
    simp
    ring
  · set r := v.toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hd : discount x v = Real.exp (-(x * r)) := by rw [discount, ite_eq_right hv]
    have hle : ∀ t, ENNReal.ofReal t ≤ v ↔ t ≤ r := fun t ↦
      ENNReal.ofReal_le_iff_le_toReal hv
    have hset : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr0).symm
    rw [hset, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), ← hset]
    have h1 : ∫⁻ t in Ioc 0 r, ENNReal.ofReal (Real.exp (-(x * t))) *
        ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else Y (t - r)) =
        ENNReal.ofReal (s * (1 - Real.exp (-(x * r))) / x) := by
      have h2 : ∫⁻ t in Ioc 0 r, ENNReal.ofReal (Real.exp (-(x * t))) *
          ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else Y (t - r)) =
          ∫⁻ t in Ioc 0 r, ENNReal.ofReal (Real.exp (-(x * t)) * s) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [ite_eq_left ((hle t).2 ht.2), ENNReal.ofReal_mul (Real.exp_pos _).le]
      have h3 : IntegrableOn (fun t ↦ Real.exp (-(x * t))) (Ioc 0 r) :=
        (hexp 0).1.mono_set Ioc_subset_Ioi_self
      have h4 : ∫ t in Ioc 0 r, Real.exp (-(x * t)) = (1 - Real.exp (-(x * r))) / x := by
        have h5 := setIntegral_union (Ioc_disjoint_Ioi (le_refl r)) measurableSet_Ioi h3
          (hexp r).1
        rw [← hset, (hexp 0).2, (hexp r).2] at h5
        rw [sub_div]
        simp only [mul_zero, neg_zero, Real.exp_zero] at h5
        linarith
      rw [h2, ← ofReal_integral_eq_lintegral_ofReal (h3.mul_const s)
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le hs), integral_mul_const, h4]
      congr 1
      ring
    have h2 : ∫⁻ t in Ioi r, ENNReal.ofReal (Real.exp (-(x * t))) *
        ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else Y (t - r)) =
        ENNReal.ofReal (Real.exp (-(x * r)) * ∫ t in Ioi 0, Real.exp (-(x * t)) * Y t) := by
      have h3 : ∫⁻ t in Ioi r, ENNReal.ofReal (Real.exp (-(x * t))) *
          ENNReal.ofReal (if ENNReal.ofReal t ≤ v then s else Y (t - r)) =
          ∫⁻ t in (fun t ↦ t - r) ⁻¹' Ioi 0,
            ENNReal.ofReal (Real.exp (-(x * r)) * (Real.exp (-(x * (t - r))) * Y (t - r))) := by
        have hpre : (fun t : ℝ ↦ t - r) ⁻¹' Ioi 0 = Ioi r := by ext t; simp
        rw [hpre]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [ite_eq_right (fun h ↦ absurd ((hle t).1 h) (not_le.2 ht)),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
        congr 3
        ring
      have hm : Measurable fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (-(x * r)) * (Real.exp (-(x * t)) * Y t)) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-(x * r)) * (Real.exp (-(x * t)) * Y t)).measurable.ennreal_ofReal
      rw [h3, (measurePreserving_sub_right volume r).setLIntegral_comp_preimage
        measurableSet_Ioi hm, ← ofReal_integral_eq_lintegral_ofReal (hYi.const_mul _)
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (hY0 t))), integral_const_mul]
    rw [h1, h2, hd, ← ENNReal.ofReal_add]
    · refine div_nonneg (mul_nonneg hs (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))) hx.le
      nlinarith [mul_nonneg hx.le hr0]
    · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t ↦
        mul_nonneg (Real.exp_pos _).le (hY0 t))

-- The Laplace transform of the exponential of the primitive of the defect.
private lemma integral_exp_neg_mul_exp_defectPrimitive (hPV0 : PV {0} = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : b < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) * Real.exp (defectPrimitive PV hb hν s t))
        (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-(x * t)) * Real.exp (defectPrimitive PV hb hν s t) =
        (1 - s) / laplaceExponent (ENNReal.ofReal b • PV) x + s / x := by
  have hx0 : 0 < x := hb.trans hx
  set φ := defectPrimitive PV hb hν s with hφ
  set p : ℝ → ℝ := fun t ↦ pgf (fun ω ↦ popSize ω t) (measure PV hb hν) s with hp
  have hφc : Continuous φ := continuous_defectPrimitive PV hb hν hs
  have hpm : Measurable p := measurable_pgf_popSize PV hb hν s
  have hp0 : ∀ t, 0 ≤ p t := pgf_popSize_nonneg PV hb hν hs.1
  have hp1 : ∀ t, p t ≤ 1 := pgf_popSize_le_one PV hb hν hs
  obtain ⟨hi, h1⟩ : IntegrableOn (fun t ↦ (x - defect PV hb hν s t) * Real.exp (φ t - x * t))
        (Ioi 0) volume ∧
      ∫ t in Ioi 0, (x - defect PV hb hν s t) * Real.exp (φ t - x * t) = 1 :=
    integral_sub_mul_exp_primitive (measurable_defect PV hb hν s)
      (defect_nonneg PV hb hν hs) (defect_le PV hb hν hs) hx
  have hexp : ∀ t, Real.exp (φ t - x * t) = Real.exp (-(x * t)) * Real.exp (φ t) := fun t ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi' : IntegrableOn (fun t ↦ (x - defect PV hb hν s t) *
      (Real.exp (-(x * t)) * Real.exp (φ t))) (Ioi 0) := by
    simpa only [← hexp] using hi
  have h1' : ∫ t in Ioi 0, (x - defect PV hb hν s t) *
      (Real.exp (-(x * t)) * Real.exp (φ t)) = 1 := by
    simpa only [← hexp] using h1
  have hEc : Continuous fun t ↦ Real.exp (-(x * t)) * Real.exp (φ t) := by fun_prop
  have hE0 : ∀ t, 0 < Real.exp (-(x * t)) * Real.exp (φ t) := fun t ↦ by positivity
  have hEi : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * Real.exp (φ t)) (Ioi 0) := by
    refine (hi'.const_mul (x - b)⁻¹).mono' hEc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hE0 t).le, ← div_eq_inv_mul, le_div_iff₀ (sub_pos.2 hx), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [defect_le PV hb hν hs t]) (hE0 t).le
  have hpEi : IntegrableOn (fun t ↦ p t * (Real.exp (-(x * t)) * Real.exp (φ t))) (Ioi 0) := by
    refine hEi.mono' (hpm.mul hEc.measurable).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp0 t) (hE0 t).le)]
    exact mul_le_of_le_one_left (hE0 t).le (hp1 t)
  refine ⟨hEi, ?_⟩
  set A := ∫ t in Ioi 0, Real.exp (-(x * t)) * Real.exp (φ t) with hA
  set L := ∫ v, discount x v ∂PV with hL
  have hA0 : 0 ≤ A := integral_nonneg fun t ↦ (hE0 t).le
  -- The transform of the product with the generating function, from the derivative.
  have h2 : (x - b) * A + b * ∫ t in Ioi 0, p t * (Real.exp (-(x * t)) * Real.exp (φ t)) = 1 := by
    rw [hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hEi.const_mul _) (hpEi.const_mul _), ← h1']
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [defect, hp]
    ring
  -- The same transform from the renewal equation.
  have h3 : ∫ t in Ioi 0, p t * (Real.exp (-(x * t)) * Real.exp (φ t)) =
      s * (1 - L) / x + L * A := by
    have hK : Measurable (Function.uncurry fun (t : ℝ) (v : ℝ≥0∞) ↦
        ENNReal.ofReal (Real.exp (-(x * t))) * ENNReal.ofReal
          (if ENNReal.ofReal t ≤ v then s else Real.exp (φ (t - v.toReal)))) := by
      refine Measurable.mul ?_ (Measurable.ite ?_ measurable_const ?_).ennreal_ofReal
      · exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).ennreal_ofReal
      · exact measurableSet_le measurable_fst.ennreal_ofReal measurable_snd
      · exact Real.measurable_exp.comp (hφc.measurable.comp
          (measurable_fst.sub (ENNReal.measurable_toReal.comp measurable_snd)))
    have hdi := integrable_discount PV hx0.le
    have hrhs : ∀ v, 0 ≤ s * (1 - discount x v) / x + discount x v * A := fun v ↦
      add_nonneg (div_nonneg (mul_nonneg hs.1 (sub_nonneg.2 (discount_le_one hx0.le v))) hx0.le)
        (mul_nonneg (discount_nonneg x v) hA0)
    have hdi' : Integrable (fun v ↦ s * (1 - discount x v) / x) PV :=
      (((integrable_const 1).sub hdi).const_mul s).div_const x
    have hrhsi : Integrable (fun v ↦ s * (1 - discount x v) / x + discount x v * A) PV :=
      hdi'.add (hdi.mul_const A)
    have hrhs_eq : ∫ v, (s * (1 - discount x v) / x + discount x v * A) ∂PV =
        s * (1 - L) / x + L * A := by
      rw [integral_add hdi' (hdi.mul_const A), integral_div, integral_const_mul, integral_mul_const,
        integral_sub (integrable_const 1) hdi]
      simp [hL]
    rw [← hrhs_eq, ← ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun t ↦ mul_nonneg (hp0 t) (hE0 t).le) (integral_nonneg hrhs),
      ofReal_integral_eq_lintegral_ofReal hpEi
        (ae_of_all _ fun t ↦ mul_nonneg (hp0 t) (hE0 t).le),
      ofReal_integral_eq_lintegral_ofReal hrhsi (ae_of_all _ hrhs)]
    calc ∫⁻ t in Ioi 0, ENNReal.ofReal (p t * (Real.exp (-(x * t)) * Real.exp (φ t)))
        = ∫⁻ t in Ioi 0, ∫⁻ v, ENNReal.ofReal (Real.exp (-(x * t))) * ENNReal.ofReal
            (if ENNReal.ofReal t ≤ v then s else Real.exp (φ (t - v.toReal))) ∂PV := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_pgf_mul_exp PV hb hν hPV0 hs (le_of_lt ht),
            ← ENNReal.ofReal_mul (hp0 t), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          ring
      _ = ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t))) * ENNReal.ofReal
            (if ENNReal.ofReal t ≤ v then s else Real.exp (φ (t - v.toReal)))) ∂PV :=
          lintegral_lintegral_swap hK.aemeasurable
      _ = ∫⁻ v, ENNReal.ofReal (s * (1 - discount x v) / x + discount x v * A) ∂PV :=
          lintegral_congr fun v ↦ lintegral_exp_mul_ite (Y := fun t ↦ Real.exp (φ t))
            (Real.continuous_exp.comp hφc) (fun t ↦ (Real.exp_pos _).le) hx0 hEi hs.1 v
  -- Solve the linear equation.
  have hψ := laplaceExponent_eq PV hb hx0.le
  have hψpos : 0 < laplaceExponent (ENNReal.ofReal b • PV) x :=
    (sub_pos.2 hx).trans_le (sub_le_laplaceExponent PV hb hx0.le)
  rw [h3] at h2
  rw [← hL] at hψ
  set ψ := laplaceExponent (ENNReal.ofReal b • PV) x with hψdef
  have h4 : ψ * A = 1 - s + s * ψ / x := by
    have h5 : b * (1 - L) = x - ψ := by linarith
    have h6 : (x - b * (1 - L)) * A = 1 - s * (b * (1 - L)) / x := by
      have : (x - b) * A + b * (s * (1 - L) / x + L * A) =
          (x - b * (1 - L)) * A + s * (b * (1 - L)) / x := by ring
      linarith
    rw [h5] at h6
    rw [show ψ * A = (x - (x - ψ)) * A by ring, h6]
    field_simp
    ring
  field_simp
  field_simp at h4
  linarith

/-- **Generating functions of the population size through the scale function.** Consider a splitting
tree with lifetime law $P_V$ on $[0, \infty]$ such that $P_V\{0\} = 0$, birth rate $b > 0$ and
mutation rate $\nu > 0$, which the population size does not read. Let $N_u$ be the number of
individuals alive at time $u$, and let $W$ be a scale function of the lifespan measure
$\Lambda = b\, P_V$: $W$ is continuous on $[0, \infty)$ and
$\int_0^\infty e^{-x r}\, W(r)\, dr = 1 / \psi(x)$ for every $x > 0$ such that $\psi > 0$ on
$[x, \infty)$, where $\psi(x) = x - \int_{(0, \infty]} (1 - e^{-x r})\, \Lambda(dr)$ with
$e^{-\infty} = 0$. Then, for every $s \in [0, 1]$ and every $t \ge 0$,
$$\exp\Big(b \int_0^t \big(1 - \mathbb{E}[s^{N_u}]\big)\, du\Big) = (1 - s)\, W(t) + s,$$
with $0^0 = 1$. For $s = 0$ this reads $W(t) = \exp\big(b \int_0^t \mathbb{P}(N_u \ge 1)\, du\big)$.

Source: N. Champagnat and A. Lambert, *Splitting trees with neutral Poissonian mutations I: Small
families*, Stochastic Process. Appl. 122 (2012), 1003–1033, Section 2 in the numbering of
arXiv:1009.0680 (not read; unverified), for the case $s = 0$; the identity for every $s$ is derived
here. -/
theorem exp_integral_one_sub_pgf_popSize (hPV0 : PV {0} = 0) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (b * ∫ u in (0 : ℝ)..t, (1 - pgf (fun ω ↦ popSize ω u) (measure PV hb hν) s)) =
      (1 - s) * W t + s := by
  rw [← intervalIntegral.integral_const_mul]
  change Real.exp (defectPrimitive PV hb hν s t) = _
  have hWx : ∀ x, b < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * W t) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-(x * t)) * W t =
        1 / laplaceExponent (ENNReal.ofReal b • PV) x := by
    intro x hx
    have hx0 : 0 < x := hb.trans hx
    obtain ⟨h1, h2⟩ := hW.2 x hx0 fun y hy ↦
      (sub_pos.2 (hx.trans_le hy)).trans_le (sub_le_laplaceExponent PV hb (hx0.le.trans hy))
    have he : (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * (t : ℂ)) • (W t : ℂ)) =
        fun t ↦ ((Real.exp (-(x * t)) * W t : ℝ) : ℂ) := by
      funext t
      push_cast
      rw [smul_eq_mul, neg_mul]
    unfold LaplaceConvergent at h1
    unfold laplace at h2
    rw [he] at h1 h2
    refine ⟨by simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using h1.re, ?_⟩
    rw [integral_complex_ofReal] at h2
    exact_mod_cast h2
  have hexp : ∀ x, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t))) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-(x * t)) = 1 / x := fun x hx ↦ by
    have h1 := exp_neg_integrableOn_Ioi 0 hx
    have h2 := integral_exp_mul_Ioi (neg_lt_zero.2 hx) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h1 h2
    exact ⟨h1, by rw [h2, neg_div_neg_eq]⟩
  have hsplit : ∀ x : ℝ, (fun t ↦ Real.exp (-(x * t)) * ((1 - s) * W t + s)) =
      fun t ↦ (1 - s) * (Real.exp (-(x * t)) * W t) + s * Real.exp (-(x * t)) := fun x ↦ by
    funext t
    ring
  refine MeasureTheory.eq_of_forall_integral_exp_neg_mul_eq
    (f := fun t ↦ Real.exp (defectPrimitive PV hb hν s t)) (g := fun t ↦ (1 - s) * W t + s)
    (x₀ := b) (Real.continuous_exp.comp (continuous_defectPrimitive PV hb hν hs)).continuousOn
    ((continuousOn_const.mul hW.1).add continuousOn_const)
    (fun x hx ↦ (integral_exp_neg_mul_exp_defectPrimitive PV hb hν hPV0 hs hx).1)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) ht
  · rw [hsplit]
    exact ((hWx x hx).1.const_mul _).add ((hexp x (hb.trans hx)).1.const_mul _)
  · rw [(integral_exp_neg_mul_exp_defectPrimitive PV hb hν hPV0 hs hx).2, hsplit,
      integral_add ((hWx x hx).1.const_mul _) ((hexp x (hb.trans hx)).1.const_mul _),
      integral_const_mul, integral_const_mul, (hWx x hx).2, (hexp x (hb.trans hx)).2]
    ring

end Law

end Domains.Biology.PopulationGenetics.SplittingTree
