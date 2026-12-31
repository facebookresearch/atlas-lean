/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PhyslibExt.EarthScience.WeakDiffusion

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Point evaluation and the Dirichlet energy on the unit interval

We use two copies of `EarthScience.WeakH10` for the real and imaginary parts. Point evaluation
uses their absolutely continuous representatives, whereas the energy depends only on the
almost-everywhere class of the weak derivative.

## 1. Real estimate

For a real function `v : WeakH10` and `c ∈ (0, 1)`, integration by parts of `v` against itself
on `[0, c]` and `[c, 1]` gives `(v c)² ≤ ∫₀¹ |v(t) v'(t)| dt`. Applying the weighted AM–GM
inequality `|a b| ≤ ε b² + ε⁻¹ a²` yields the zero relative form bound for the real part.

## 2. Complex point-evaluation bound

Writing a complex function `u = v + i w` in real and imaginary parts decomposes `|u(c)|²`,
`‖u'‖²_{L²(0,1)}`, and `‖u‖²_{L²(0,1)}` as sums of the corresponding real quantities,
so adding the bounds for `v` and `w` gives `norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq`.
-/

@[expose] public section

namespace EarthScience.WeakH10

open MeasureTheory Set

/-! ## 1. Real estimate -/

private lemma intervalIntegrable_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1))) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable g volume a b := by
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨le_trans (le_min ha.1 hb.1) hx.1, le_trans hx.2 (max_le ha.2 hb.2)⟩
  exact (IntegrableOn.mono_set (hg.integrable one_le_two) hsub).intervalIntegrable

private lemma memLp_toFun (v : WeakH10) :
    MemLp v.toFun 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hInt : IntegrableOn v.weakDeriv (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact v.weakDeriv_memLp.integrable one_le_two
  have hcont : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, v.weakDeriv t) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval hInt
    rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hcont_v : ContinuousOn v.toFun (Icc (0 : ℝ) 1) :=
    hcont.congr fun x hx => v.toFun_eq_integral x hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_v
  exact MemLp.of_bound (hcont_v.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))

private lemma ac_on_subinterval (v : WeakH10) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    AbsolutelyContinuousOnInterval v.toFun a b := by
  have hInt01 := intervalIntegrable_of_memLp_Icc v.weakDeriv_memLp
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hG01 : AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, v.weakDeriv t) 0 1 :=
    hInt01.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    exact ⟨le_trans (le_min ha.1 hb.1) hx.1, le_trans hx.2 (max_le ha.2 hb.2)⟩
  have hGab : AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, v.weakDeriv t) a b :=
    hG01.mono hsub
  exact hGab.congr fun x hx => by
    have hx01 : x ∈ Icc (0 : ℝ) 1 := by
      have := hsub hx
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
    exact (v.toFun_eq_integral x hx01).symm

private lemma deriv_eq_weakDeriv_ae_Ioo (v : WeakH10) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → deriv v.toFun x = v.weakDeriv x := by
  have hInt01 := intervalIntegrable_of_memLp_Icc v.weakDeriv_memLp
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  filter_upwards [hInt01.ae_hasDerivAt_integral] with x hx hxIoo
  have hxIcc : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioo_subset_Icc_self hxIoo
  have hEq : v.toFun =ᶠ[nhds x] (fun y => ∫ t in (0 : ℝ)..y, v.weakDeriv t) := by
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
    exact v.toFun_eq_integral y (Ioo_subset_Icc_self hy)
  exact ((hx hxIcc 0 (by simp)).congr_of_eventuallyEq hEq).deriv

private lemma deriv_eq_weakDeriv_ae_uIoc (v : WeakH10) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂volume, x ∈ uIoc a b → deriv v.toFun x = v.weakDeriv x := by
  have hne : ∀ᵐ x : ℝ, x ≠ b := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ b} = {b} := by ext x; simp
    rw [hset]
    exact Real.volume_singleton
  filter_upwards [deriv_eq_weakDeriv_ae_Ioo v, hne] with x hx hxb hxIoc
  rw [uIoc_of_le hab] at hxIoc
  exact hx ⟨lt_of_le_of_lt ha.1 hxIoc.1, lt_of_lt_of_le (lt_of_le_of_ne hxIoc.2 hxb) hb.2⟩

private lemma sq_eval_le_integral_abs_mul (v : WeakH10) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    v.toFun c ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, |v.toFun t * v.weakDeriv t| := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc' : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hv0 : v.toFun 0 = 0 := by rw [v.toFun_eq_integral 0 h0]; simp
  have hv1 : v.toFun 1 = 0 := by
    rw [v.toFun_eq_integral 1 h1]
    exact v.integral_weakDeriv_eq_zero
  have hint_prod : Integrable (fun t => |v.toFun t * v.weakDeriv t|)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((memLp_toFun v).integrable_mul v.weakDeriv_memLp).abs
  have hleft : v.toFun c ^ 2 = 2 * ∫ t in (0 : ℝ)..c, v.toFun t * v.weakDeriv t := by
    have hAC := ac_on_subinterval v h0 hc'
    have hIbp := hAC.integral_mul_deriv_eq_deriv_mul hAC
    rw [hv0, mul_zero, sub_zero, ← sq] at hIbp
    have hcongr1 : ∫ t in (0 : ℝ)..c, v.toFun t * deriv v.toFun t =
        ∫ t in (0 : ℝ)..c, v.toFun t * v.weakDeriv t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [deriv_eq_weakDeriv_ae_uIoc v hc.1.le h0 hc'] with t ht hmem
      rw [ht hmem]
    have hcongr2 : ∫ t in (0 : ℝ)..c, deriv v.toFun t * v.toFun t =
        ∫ t in (0 : ℝ)..c, v.toFun t * v.weakDeriv t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [deriv_eq_weakDeriv_ae_uIoc v hc.1.le h0 hc'] with t ht hmem
      rw [ht hmem, mul_comm]
    rw [hcongr1, hcongr2] at hIbp
    linarith
  have hright : v.toFun c ^ 2 = -2 * ∫ t in c..1, v.toFun t * v.weakDeriv t := by
    have hAC := ac_on_subinterval v hc' h1
    have hIbp := hAC.integral_mul_deriv_eq_deriv_mul hAC
    rw [hv1, mul_zero, zero_sub, ← sq] at hIbp
    have hcongr1 : ∫ t in c..1, v.toFun t * deriv v.toFun t =
        ∫ t in c..1, v.toFun t * v.weakDeriv t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [deriv_eq_weakDeriv_ae_uIoc v hc.2.le hc' h1] with t ht hmem
      rw [ht hmem]
    have hcongr2 : ∫ t in c..1, deriv v.toFun t * v.toFun t =
        ∫ t in c..1, v.toFun t * v.weakDeriv t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [deriv_eq_weakDeriv_ae_uIoc v hc.2.le hc' h1] with t ht hmem
      rw [ht hmem, mul_comm]
    rw [hcongr1, hcongr2] at hIbp
    linarith
  have hbl : v.toFun c ^ 2 ≤ 2 * ∫ t in Ioc (0 : ℝ) c, |v.toFun t * v.weakDeriv t| := by
    rw [hleft, intervalIntegral.integral_of_le hc.1.le]
    have := abs_integral_le_integral_abs (f := fun t => v.toFun t * v.weakDeriv t)
      (μ := volume.restrict (Ioc (0 : ℝ) c))
    linarith [le_abs_self (∫ t in Ioc (0 : ℝ) c, v.toFun t * v.weakDeriv t)]
  have hbr : v.toFun c ^ 2 ≤ 2 * ∫ t in Ioc c (1 : ℝ), |v.toFun t * v.weakDeriv t| := by
    rw [hright, intervalIntegral.integral_of_le hc.2.le]
    have := abs_integral_le_integral_abs (f := fun t => v.toFun t * v.weakDeriv t)
      (μ := volume.restrict (Ioc c (1 : ℝ)))
    linarith [neg_le_abs (∫ t in Ioc c (1 : ℝ), v.toFun t * v.weakDeriv t)]
  have hsum : (∫ t in Ioc (0 : ℝ) c, |v.toFun t * v.weakDeriv t|) +
      (∫ t in Ioc c (1 : ℝ), |v.toFun t * v.weakDeriv t|) =
      ∫ t in Icc (0 : ℝ) 1, |v.toFun t * v.weakDeriv t| := by
    have hu : Ioc (0 : ℝ) c ∪ Ioc c (1 : ℝ) = Ioc (0 : ℝ) 1 :=
      Ioc_union_Ioc_eq_Ioc hc.1.le hc.2.le
    have hdisj : Disjoint (Ioc (0 : ℝ) c) (Ioc c (1 : ℝ)) := Ioc_disjoint_Ioc_of_le le_rfl
    have h1_int := IntegrableOn.mono_set hint_prod
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hc.2.le))
    have h2_int := IntegrableOn.mono_set hint_prod
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hc.1.le))
    rw [← setIntegral_union hdisj measurableSet_Ioc h1_int h2_int, hu,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  linarith

private lemma sq_eval_le_real {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (v : WeakH10) :
    v.toFun c ^ 2 ≤
      ε * (∫ t in Icc (0 : ℝ) 1, v.weakDeriv t ^ 2) +
        ε⁻¹ * (∫ t in Icc (0 : ℝ) 1, v.toFun t ^ 2) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hprod_int : Integrable (fun t => |v.toFun t * v.weakDeriv t|) μ :=
    ((memLp_toFun v).integrable_mul v.weakDeriv_memLp).abs
  have hd_int : Integrable (fun t => v.weakDeriv t ^ 2) μ :=
    (v.weakDeriv_memLp.integrable_mul v.weakDeriv_memLp).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hv_int : Integrable (fun t => v.toFun t ^ 2) μ :=
    ((memLp_toFun v).integrable_mul (memLp_toFun v)).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hmono : ∫ t, |v.toFun t * v.weakDeriv t| ∂μ ≤
      ∫ t, (ε * v.weakDeriv t ^ 2 + ε⁻¹ * v.toFun t ^ 2) ∂μ := by
    refine integral_mono hprod_int
      ((hd_int.const_mul ε).add (hv_int.const_mul ε⁻¹)) fun t => ?_
    rw [abs_mul]
    have hsq := sq_nonneg (ε * |v.weakDeriv t| - |v.toFun t|)
    have hmul : ε * |v.toFun t| * |v.weakDeriv t| ≤
        ε ^ 2 * v.weakDeriv t ^ 2 + v.toFun t ^ 2 := by
      have ha : |v.weakDeriv t| ^ 2 = v.weakDeriv t ^ 2 := sq_abs _
      have hb : |v.toFun t| ^ 2 = v.toFun t ^ 2 := sq_abs _
      have hpos : 0 ≤ |v.toFun t| ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : |v.toFun t| * |v.weakDeriv t| ≤
        (ε ^ 2 * v.weakDeriv t ^ 2 + v.toFun t ^ 2) / ε := by
      refine (le_div_iff₀ hε).mpr ?_
      linarith
    calc |v.toFun t| * |v.weakDeriv t|
        ≤ (ε ^ 2 * v.weakDeriv t ^ 2 + v.toFun t ^ 2) / ε := hdiv
      _ = ε * v.weakDeriv t ^ 2 + ε⁻¹ * v.toFun t ^ 2 := by field_simp
  rw [integral_add (hd_int.const_mul ε) (hv_int.const_mul ε⁻¹),
    integral_const_mul, integral_const_mul] at hmono
  exact (sq_eval_le_integral_abs_mul v hc).trans hmono

/-! ## 2. Complex point-evaluation bound -/

private lemma lpNorm_sq_eq_integral_sq {f : ℝ → ℂ} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have h1 : lpNorm f 2 μ = (eLpNorm f 2 μ).toReal := rfl
  rw [h1, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hsq : ∀ t, ‖f t‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖f t‖ ^ 2) := fun t => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : Integrable (fun t => ‖f t‖ ^ 2) μ := by
    have hnorm := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hnorm
  calc (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ).toReal
      = (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ).toReal := by
          congr 1; exact lintegral_congr hsq
    _ = ∫ t, ‖f t‖ ^ 2 ∂μ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private lemma norm_sq_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

/-- **Zero relative form bound for point evaluation.** For $0 < c < 1$, let $q_c(u) = |u(c)|^2$
on $H^1(0,1;\mathbb C)$, evaluating the absolutely continuous representative. For every
$\varepsilon > 0$ and every $u \in H^1_0(0,1;\mathbb C)$, so that $u(0) = u(1) = 0$,

$$q_c(u) \le \varepsilon E(u) + \varepsilon^{-1} \|u\|_{L^2(0,1)}^2,$$

where $E(u) = \int_0^1 |u'(x)|^2\,dx$ is the squared Lebesgue $L^2$ norm of the weak derivative.
Thus the coefficient of the energy can be arbitrarily small. Here the real and imaginary parts
of $u$ are primitives starting at $0$ of square-integrable real functions of integral zero on
$[0,1]$.

Note: this proof is derived directly via integration by parts of the real and imaginary parts
against themselves on $[0, c]$ and $[c, 1]$: averaging the two one-endpoint estimates
$v(c)^2 \le 2 \int_0^c |v v'|\,dt$ and $v(c)^2 \le 2 \int_c^1 |v v'|\,dt$ gives
$v(c)^2 \le \int_0^1 |v v'|\,dt$ (halving the factor of $2$ from either one-endpoint bound
alone), followed by the weighted AM–GM inequality.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate
Studies in Mathematics 157 (2014) (§6.5, point-evaluation example on p. 175, between (6.41)
on p. 174 and Theorem 6.24 on p. 175)][teschl2014mathematical] (not read; unverified). -/
public theorem norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq
    {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (v w : WeakH10) :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℝ → ℂ := fun x => ⟨v.toFun x, w.toFun x⟩
    let du : ℝ → ℂ := fun x => ⟨v.weakDeriv x, w.weakDeriv x⟩
    let hdu : MemLp du 2 μ := memLp_re_im_iff.mp ⟨v.weakDeriv_memLp, w.weakDeriv_memLp⟩
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ‖u c‖ ^ 2 ≤ ε * ‖u'‖ ^ 2 + ε⁻¹ * lpNorm u 2 μ ^ 2 := by
  intro μ u du hdu u'
  have hu : MemLp u 2 μ := memLp_re_im_iff.mp ⟨memLp_toFun v, memLp_toFun w⟩
  have hu'_norm : ‖u'‖ ^ 2 = ∫ t, ‖du t‖ ^ 2 ∂μ := by
    have heq : ‖u'‖ = lpNorm du 2 μ := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hdu.coeFn_toLp)
    rw [heq]
    exact lpNorm_sq_eq_integral_sq hdu
  have hu_norm : lpNorm u 2 μ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂μ := lpNorm_sq_eq_integral_sq hu
  have hdv_int : Integrable (fun t => v.weakDeriv t ^ 2) μ :=
    (v.weakDeriv_memLp.integrable_mul v.weakDeriv_memLp).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hdw_int : Integrable (fun t => w.weakDeriv t ^ 2) μ :=
    (w.weakDeriv_memLp.integrable_mul w.weakDeriv_memLp).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hv_int : Integrable (fun t => v.toFun t ^ 2) μ :=
    ((memLp_toFun v).integrable_mul (memLp_toFun v)).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hw_int : Integrable (fun t => w.toFun t ^ 2) μ :=
    ((memLp_toFun w).integrable_mul (memLp_toFun w)).congr
      (Filter.Eventually.of_forall fun _ => by simp [sq])
  have hdu_split : ∫ t, ‖du t‖ ^ 2 ∂μ =
      (∫ t, v.weakDeriv t ^ 2 ∂μ) + (∫ t, w.weakDeriv t ^ 2 ∂μ) := by
    simp_rw [du, norm_sq_complex_mk]
    exact integral_add hdv_int hdw_int
  have hu_split : ∫ t, ‖u t‖ ^ 2 ∂μ =
      (∫ t, v.toFun t ^ 2 ∂μ) + (∫ t, w.toFun t ^ 2 ∂μ) := by
    simp_rw [u, norm_sq_complex_mk]
    exact integral_add hv_int hw_int
  have hbv := sq_eval_le_real hc hε v
  have hbw := sq_eval_le_real hc hε w
  rw [hu'_norm, hu_norm, hdu_split, hu_split]
  dsimp only [u]
  rw [norm_sq_complex_mk]
  linarith

end EarthScience.WeakH10
