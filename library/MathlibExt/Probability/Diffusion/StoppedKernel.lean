/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Diffusion.Smoothing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the stopped Gaussian identities

The path argument does not assume a transition density. At a positive distance from the terminal
time, integrate the expected test identity over destinations. The residual costs at most
the time integral of the reciprocal square root of the remaining time.
-/

noncomputable section

namespace MathlibExt.Probability.Diffusion.Frozen

open MeasureTheory Set Filter Topology Real
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "V" => ι → ℝ
local notation "M" => Matrix ι ι ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ} {Z : Ω → ℝ → ι → ℝ} {T u : ℝ} {S : Set (ι → ℝ)}
  {a : (ι → ℝ) → Matrix ι ι ℝ} {b : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}

omit [DecidableEq ι] [Nonempty ι] in
private theorem integrate_identity (hw : Measurable w) (hw' : ∀ ω, w ω ∈ Icc 0 T)
    (hz : Measurable (Function.uncurry Z)) (hs : IsCompact S)
    (hb : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 (w ω), Z ω t ∈ S) (x : V)
    (k r : ℝ → (V) → (V) → ℝ)
    (ck : Continuous (fun p : ℝ × (V) × (V) => k p.1 p.2.1 p.2.2))
    (cr : Continuous (fun p : ℝ × (V) × (V) => r p.1 p.2.1 p.2.2))
    (he : ∀ y, (∫ ω, (k (w ω) (Z ω (w ω)) y - k 0 x y -
      ∫ t in (0 : ℝ)..w ω, r t (Z ω t) y) ∂μ) = 0)
    {f : (V) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {B : ℝ} (hr : ∀ᵐ ω ∂μ,
      |∫ y, f y * (∫ t in (0 : ℝ)..w ω, r t (Z ω t) y)| ≤ B) :
    let m := fun ω => ∫ y, f y * k (w ω) (Z ω (w ω)) y
    Integrable m μ ∧ |(∫ ω, m ω ∂μ) - ∫ y, f y * k 0 x y| ≤ B := by
  intro m
  let J (ω : Ω) (y : V) := ∫ t in (0 : ℝ)..w ω, r t (Z ω t) y
  let P (ω : Ω) (y : V) := k (w ω) (Z ω (w ω)) y
  let H (ω : Ω) (y : V) := f y * (P ω y - k 0 x y - J ω y)
  have mJ : Measurable (Function.uncurry J) := by
    let R (p : Ω × (V)) (t : ℝ) := (Ioc 0 (w p.1)).indicator (fun s => r s (Z p.1 s) p.2) t
    have e : Function.uncurry J = fun p => ∫ t, R p t := by
      funext p
      simp only [Function.uncurry, J, R, intervalIntegral.integral_of_le (hw' p.1).1,
        integral_indicator measurableSet_Ioc]
    rw [e]
    have hR : Measurable (Function.uncurry R) := by
      have h₁ : MeasurableSet {q : (Ω × (V)) × ℝ | q.2 ∈ Ioc 0 (w q.1.1)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (hw.comp measurable_fst.fst))
      exact (cr.measurable.comp (measurable_snd.prodMk
        ((hz.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
          measurable_fst.snd))).indicator h₁
    exact hR.stronglyMeasurable.integral_prod_right.measurable
  have mP : Measurable (Function.uncurry P) :=
    ck.measurable.comp ((hw.comp measurable_fst).prodMk
      ((hz.comp (measurable_fst.prodMk (hw.comp measurable_fst))).prodMk measurable_snd))
  have m₀ : Continuous (k 0 x) := ck.comp (show Continuous (fun y : V =>
    ((0 : ℝ), x, y)) by fun_prop)
  have mi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have mi' : Integrable (fun p : Ω × (V) => f p.2) (μ.prod volume) := mi.comp_snd μ
  have hc' : IsCompact (tsupport f) := hc
  have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (hs.prod hc')
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (ck.prodMk cr).continuousOn
  have hh (q : Ω → (V) → ℝ) (mq : Measurable (Function.uncurry q)) (c : ℝ)
      (bq : ∀ᵐ ω ∂μ, ∀ y ∈ tsupport f, |q ω y| ≤ c) :
      Integrable (Function.uncurry (fun ω y => f y * q ω y)) (μ.prod volume) := by
    have hmeas := (hf.measurable.comp (measurable_snd (α := Ω))).mul mq
    refine (mi'.abs.mul_const c).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae bq] with p hp
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    by_cases h : f p.2 = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hp _ (subset_tsupport _ h)) (abs_nonneg _)
  have bP : ∀ᵐ ω ∂μ, ∀ y ∈ tsupport f, |P ω y| ≤ C := by
    filter_upwards [hb] with ω hω
    intro y hy
    exact (norm_fst_le _).trans (hC (w ω, Z ω (w ω), y)
      ⟨hw' ω, hω _ ⟨(hw' ω).1, le_rfl⟩, hy⟩)
  have bJ : ∀ᵐ ω ∂μ, ∀ y ∈ tsupport f, |J ω y| ≤ max 0 C * T := by
    filter_upwards [hb] with ω hω
    intro y hy
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max 0 C) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le (hw' ω).1] at ht
      exact (norm_snd_le _).trans ((hC (t, Z ω t, y) ⟨⟨ht.1.le, ht.2.trans (hw' ω).2⟩,
        hω t ⟨ht.1.le, ht.2⟩, hy⟩).trans (le_max_right _ _))
    · rw [sub_zero, abs_of_nonneg (hw' ω).1]
      exact mul_le_mul_of_nonneg_left (hw' ω).2 (le_max_left _ _)
  have iP := hh P mP C bP
  have iJ := hh J mJ _ bJ
  have i₀ : Integrable (fun y => f y * k 0 x y) :=
    (hf.mul m₀).integrable_of_hasCompactSupport (hc.mul_right (f' := k 0 x))
  have i₀' : Integrable (fun p : Ω × (V) => f p.2 * k 0 x p.2) (μ.prod volume) := i₀.comp_snd μ
  have iH : Integrable (Function.uncurry H) (μ.prod volume) := by
    refine ((iP.sub i₀').sub iJ).congr (.of_forall fun p => ?_)
    simp only [H, Function.uncurry, Pi.sub_apply, mul_sub]
  have hH : (∫ ω, (∫ y, H ω y) ∂μ) = 0 := by
    rw [integral_integral_swap iH]
    simp only [H, P, J, integral_const_mul, he, mul_zero, integral_zero]
  have h₁ : Integrable m μ := iP.integral_prod_left
  have h₂ : Integrable (fun ω => ∫ y, f y * J ω y) μ := iJ.integral_prod_left
  have e : (fun ω => ∫ y, H ω y) =ᵐ[μ] fun ω => m ω - (∫ y, f y * k 0 x y) -
      ∫ y, f y * J ω y := by
    filter_upwards [iP.prod_right_ae, iJ.prod_right_ae] with ω hω jω
    change Integrable (fun y => f y * P ω y) at hω
    change Integrable (fun y => f y * J ω y) at jω
    have i : Integrable (fun y => f y * P ω y - f y * k 0 x y) := hω.sub i₀
    simp only [H, mul_sub, integral_sub i jω, integral_sub hω i₀, m, P]
  have i : Integrable (fun ω => m ω - ∫ y, f y * k 0 x y) μ := h₁.sub (integrable_const _)
  rw [integral_congr_ae e, integral_sub i h₂, integral_sub h₁ (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_eq_zero] at hH
  refine ⟨h₁, ?_⟩
  rw [hH, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const B) hr).trans_eq (by simp)

omit [DecidableEq ι] [Nonempty ι] in
private theorem integrate_error {w : ℝ} (hw : 0 ≤ w) (hwu : w < u)
    {r : ℝ → (V) → ℝ} (cr : ContinuousOn (Function.uncurry r) (Icc 0 w ×ˢ univ))
    {C : ℝ} (hc : 0 ≤ C)
    (hr : ∀ t ∈ Icc 0 w, Integrable (r t) ∧ (∫ y, |r t y|) ≤ C / √(u - t))
    {f : (V) → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hb : ∀ y, |f y| ≤ 1) :
    |∫ y, f y * (∫ t in (0 : ℝ)..w, r t y)| ≤ 2 * C * √u := by
  let g (t : ℝ) (y : V) := f y * r t y
  let I := Icc 0 w
  let K := tsupport f
  have cI : IsCompact I := isCompact_Icc
  have cK : IsCompact K := hk
  have cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ) :=
    (hf.comp continuous_snd).continuousOn.mul cr
  have gz (t : ℝ) (y : V) (_ : t ∈ I) (hy : y ∉ K) : g t y = 0 := by
    have h : f y = 0 := Classical.byContradiction fun h => hy (subset_tsupport f h)
    simp [g, h]
  have hI : Integrable (Function.uncurry g) ((volume.restrict (uIoc 0 w)).prod volume) := by
    rw [uIoc_of_le hw]
    have he : (volume.restrict (Ioc 0 w)).prod volume =
        (volume.prod volume).restrict (Ioc 0 w ×ˢ (univ : Set (V))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [he]
    have i : IntegrableOn (Function.uncurry g) (I ×ˢ K) :=
      (cg.mono (prod_mono_right (subset_univ _))).integrableOn_compact (cI.prod cK)
    have j : IntegrableOn (Function.uncurry g) (I ×ˢ univ) := by
      rw [← integrable_indicator_iff (cI.measurableSet.prod MeasurableSet.univ)]
      rw [← integrable_indicator_iff (cI.prod cK).measurableSet] at i
      refine i.congr (.of_forall fun p => ?_)
      by_cases ht : p.1 ∈ I
      · by_cases hy : p.2 ∈ K
        · simp [ht, hy]
        · simp [ht, hy, Function.uncurry, gz _ _ ht hy]
      · simp [ht]
    exact j.mono_set (prod_mono_left Ioc_subset_Icc_self)
  have hi : ContinuousOn (fun t => ∫ y, g t y) I :=
    continuousOn_integral_of_compact_support cK cg gz
  have hs (t : ℝ) (ht : t ∈ I) : 0 < u - t := sub_pos.mpr (ht.2.trans_lt hwu)
  have cd : ContinuousOn (fun t => C / √(u - t)) I := continuousOn_const.div
    (continuousOn_const.sub continuousOn_id).sqrt fun t ht => (sqrt_pos.mpr (hs t ht)).ne'
  have hd (t : ℝ) (ht : t ∈ uIcc 0 w) : HasDerivAt (fun s => -2 * C * √(u - s))
      (C / √(u - t)) t := by
    rw [uIcc_of_le hw] at ht
    convert (((hasDerivAt_id' t).const_sub u).sqrt (hs t ht).ne').const_mul (-2 * C) using 1
    ring
  simp_rw [← intervalIntegral.integral_const_mul]
  change |∫ y, (∫ t in (0 : ℝ)..w, g t y)| ≤ _
  rw [← intervalIntegral_integral_swap hI, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hw).trans
    ((intervalIntegral.integral_mono_on hw (hi.norm.intervalIntegrable_of_Icc hw)
      (cd.intervalIntegrable_of_Icc hw) ?_).trans ?_)
  · intro t ht
    refine (norm_integral_le_of_norm_le (hr t ht).1.abs (.of_forall fun y => ?_)).trans
      (hr t ht).2
    simp only [g, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cd.intervalIntegrable_of_Icc hw),
      sub_zero]
    linarith [mul_nonneg hc (sqrt_nonneg (u - w))]

/-- The time-`u` terminal Gaussian, with covariance frozen at `y`, minus its initial value
and accumulated generator residual along `z` stopped at `w`. Used for `0 ≤ w < u`. -/
@[expose] public def compensated (a : (V) → M) (b : (V) → V) (u : ℝ) (x : V)
    (z : ℝ → V) (w : ℝ) (y : V) : ℝ :=
  density (a y) (√(u - w)) (z w) y - density (a y) (√u) x y -
    ∫ t in (0 : ℝ)..w, residual (a y) (a (z t)) (b (z t)) (√(u - t)) (z t) y

/-- In positive finite dimension let a Lipschitz covariance field range in a compact positive
definite family. Its nonnegative Lipschitz bound `L` also bounds the continuous drift on a
compact set `S`. On a probability space suppose a jointly measurable process has paths that
are almost surely continuous and stay in `S` through a measurable time `w ∈ [0,T]`. If each
Gaussian test with terminal time `u > T` has mean-zero compensated increment, all continuous
compactly supported payoffs of absolute value at most one have integrable stopped averages.
Their means differ from the initial averages by at most `2 C √u`, with `C ≥ 0` uniform in
the times, laws, processes, starts and payoffs. -/
public theorem stopped_bound {K : Set (Matrix ι ι ℝ)} (hK : IsCompact K)
    (hp : ∀ A ∈ K, A.PosDef) (ha : ∀ y, a y ∈ K) {L : ℝ} (hl : 0 ≤ L)
    (hlip : ∀ z y, ‖a z - a y‖ ≤ L * ‖z - y‖) (cb : Continuous b)
    (hs : IsCompact S) (hb : ∀ z ∈ S, ‖b z‖ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (x : V) (T u : ℝ), T < u →
      ∀ (Z : Ω → ℝ → V) (w : Ω → ℝ), Measurable w → (∀ ω, w ω ∈ Icc 0 T) →
      Measurable (Function.uncurry Z) →
      (∀ᵐ ω ∂μ, ContinuousOn (Z ω) (Icc 0 (w ω)) ∧ ∀ t ∈ Icc 0 (w ω), Z ω t ∈ S) →
      (∀ y, (∫ ω, compensated a b u x (Z ω) (w ω) y ∂μ) = 0) →
      ∀ f : (V) → ℝ, Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
      let m := fun ω => average a f (√(u - w ω)) (Z ω (w ω))
      Integrable m μ ∧ |(∫ ω, m ω ∂μ) - average a f (√u) x| ≤ 2 * C * √u := by
  obtain ⟨C, hc, h⟩ := frozen_bounds hK hp ha hl hlip
  refine ⟨C, hc, ?_⟩
  intro μ _ x T u hu Z w hw hw' hz hZ he f hf hk hf'
  have ca : Continuous a := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hl⟩) ?_).continuous
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip z y
  let s (t : ℝ) := √(u - min t T)
  let k := fun t z y => density (a y) (s t) z y
  let r := fun t z y => residual (a y) (a z) (b z) (s t) z y
  have hT : 0 ≤ T := by
    obtain ⟨ω, _⟩ := hZ.exists
    exact (hw' ω).1.trans (hw' ω).2
  have cs : Continuous s := by unfold s; fun_prop
  have ps (t) : 0 < s t := sqrt_pos.mpr (sub_pos.mpr ((min_le_right t T).trans_lt hu))
  have ck : Continuous (fun p : ℝ × (V) × (V) => k p.1 p.2.1 p.2.2) := by
    exact continuousOn_univ.mp (continuous_density (ca.comp continuous_snd.snd).continuousOn
      (fun _ _ => hp _ (ha _)) (cs.comp continuous_fst).continuousOn (fun _ _ => ps _)
      continuous_snd.fst.continuousOn continuous_snd.snd.continuousOn)
  have cr : Continuous (fun p : ℝ × (V) × (V) => r p.1 p.2.1 p.2.2) := by
    exact continuousOn_univ.mp (continuous_residual (ca.comp continuous_snd.snd).continuousOn
      (fun _ _ => hp _ (ha _)) (cs.comp continuous_fst).continuousOn (fun _ _ => ps _)
      continuous_snd.fst.continuousOn continuous_snd.snd.continuousOn
      (ca.comp continuous_snd.fst).continuousOn (cb.comp continuous_snd.fst).continuousOn)
  have eq : ∀ y, (∫ ω, (k (w ω) (Z ω (w ω)) y - k 0 x y -
      ∫ t in (0 : ℝ)..w ω, r t (Z ω t) y) ∂μ) = 0 := by
    intro y
    refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) (he y)
    simp only [k, s, compensated, min_eq_left hT, min_eq_left (hw' ω).2, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (hw' ω).1] at ht
    simp only [r, s, min_eq_left (ht.2.trans (hw' ω).2)]
  have bound : ∀ᵐ ω ∂μ, |∫ y, f y * (∫ t in (0 : ℝ)..w ω, r t (Z ω t) y)| ≤
      2 * C * √u := by
    filter_upwards [hZ] with ω hω
    have hcont : ContinuousOn (Function.uncurry (fun t => r t (Z ω t)))
        (Icc 0 (w ω) ×ˢ univ) := by
      refine cr.comp_continuousOn (f := fun p : ℝ × (V) => (p.1, Z ω p.1, p.2)) ?_
      have hm : MapsTo Prod.fst (Icc 0 (w ω) ×ˢ (univ : Set (V))) (Icc 0 (w ω)) :=
        fun _ h => h.1
      exact continuousOn_fst.prodMk ((hω.1.comp continuousOn_fst hm).prodMk continuousOn_snd)
    refine integrate_error (hw' ω).1 ((hw' ω).2.trans_lt hu) hcont hc ?_ hf hk hf'
    intro t ht
    have d := h _ (ps t) (Z ω t) _ (hb _ (hω.2 t ht))
    simpa only [r, s, min_eq_left (ht.2.trans (hw' ω).2)] using And.intro d.1 d.2.1
  have e := integrate_identity hw hw' hz hs (hZ.mono fun _ h => h.2) x k r ck cr eq hf hk bound
  simpa only [k, s, average, min_eq_left hT, min_eq_left (hw' _).2, sub_zero] using e

end MathlibExt.Probability.Diffusion.Frozen
