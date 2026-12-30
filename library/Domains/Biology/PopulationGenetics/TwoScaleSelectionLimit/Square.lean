/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Martingales
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Correcting a raw second moment

Write `Y = F(p)`, `A = ∫ B(p)` and `M = Y - A`. The correction from the raw to the
compensated square uses `A M - ∫ B M`. Its increment is a past multiple of a martingale
increment plus a time integral of such multiples. The only integration by parts needed
is the ordinary fundamental theorem for `A²`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {F B V : State → ℝ} {μ : Measure CPath} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ≥0 (borel CPath)} (hf : Continuous F) (hb : Continuous B)
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t))
    (hm : Martingale (corrected F B) ℱ μ)

include hf hb in
/-- On each bounded time horizon the corrected observation of continuous `F, B` is
bounded uniformly over time and continuous paths. -/
public theorem corrected_bound (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ≤ T, ∀ p, ‖corrected F B u p‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨|K| + |D| * T, by positivity, fun u hu p => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ((hK _ (mem_univ _)).trans (le_abs_self _)) ?_)
  exact (action_bound (fun x => hD x (mem_univ _)) u p).trans
    (mul_le_mul (le_abs_self _) (NNReal.coe_le_coe.mpr hu) u.property (abs_nonneg _))

private def correction (F B : State → ℝ) (t : ℝ≥0) (p : CPath) :=
  action B t p * corrected F B t p - action (fun x => B x * F x) t p + action B t p ^ 2 / 2

include hb in
private lemma action_square (p : CPath) {s t : ℝ≥0} (hst : s ≤ t) :
    action B t p ^ 2 / 2 - action B s p ^ 2 / 2 =
      ∫ u in Ioc (s : ℝ) t, B (p u.toNNReal) * action B u.toNNReal p := by
  let g := fun u : ℝ => B (p u.toNNReal)
  let a := fun u : ℝ => ∫ v in (0 : ℝ)..u, g v
  have hg : Continuous g := hb.comp (p.continuous.comp continuous_real_toNNReal)
  have hc : Continuous a := intervalIntegral.continuous_primitive hg.intervalIntegrable 0
  have hd (u : ℝ) : HasDerivAt (fun v => a v ^ 2 / 2) (g u * a u) u := by
    have hu : HasDerivAt a (g u) u := (hg.integral_hasStrictDerivAt 0 u).hasDerivAt
    convert (hu.pow 2).div_const 2 using 1
    norm_num
    ring
  change a t ^ 2 / 2 - a s ^ 2 / 2 = _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (s : ℝ)) (b := (t : ℝ))
    (f' := fun u => g u * a u) (fun u _ => hd u) ((hg.mul hc).intervalIntegrable _ _)
  rw [← h, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [g, a, action, Real.coe_toNNReal _ (s.property.trans hu.1.le)]

include hf hb in
private lemma correction_sub (p : CPath) {s t : ℝ≥0} (hst : s ≤ t) :
    correction F B t p - correction F B s p =
      action B s p * (corrected F B t p - corrected F B s p) +
      ∫ u in Ioc (s : ℝ) t, B (p u.toNNReal) *
        (corrected F B t p - corrected F B u.toNNReal p) := by
  let a := fun u : ℝ => action B u.toNNReal p
  let b := fun u : ℝ => B (p u.toNNReal)
  let y := fun u : ℝ => F (p u.toNNReal)
  have hc := p.continuous.comp continuous_real_toNNReal
  have hy : Continuous y := hf.comp hc
  have hb' : Continuous b := hb.comp hc
  have ha' : Continuous a := (action_continuous hb p).comp continuous_real_toNNReal
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g
      (volume.restrict (Ioc (s : ℝ) t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hst)).mp
      (hg.intervalIntegrable _ _)
  have he : (fun u : ℝ => b u * (corrected F B t p - corrected F B u.toNNReal p)) =
      fun u => (b u * corrected F B t p - b u * y u) + b u * a u := by
    funext u
    simp only [corrected, a, b, y]
    ring
  change _ = _ + ∫ u in Ioc (s : ℝ) t, b u * (corrected F B t p - corrected F B u.toNNReal p)
  have h₁ : Continuous (fun u => b u * corrected F B t p) := hb'.mul continuous_const
  have h₂ : Continuous (fun u => b u * y u) := hb'.mul hy
  have h₃ : Continuous (fun u => b u * a u) := hb'.mul ha'
  rw [he, integral_add (f := fun u => b u * corrected F B t p - b u * y u)
    (hi (h₁.sub h₂)) (hi h₃), integral_sub (hi h₁) (hi h₂), integral_mul_const]
  simp only [b, y, a]
  rw [← action_sub hb hst, ← action_sub (F := fun x => B x * F x) (hb.mul hf) hst,
    ← action_square hb p hst]
  unfold correction
  ring

include hm in
private lemma set_weight {s t : ℝ≥0} (hst : s ≤ t) {A : Set CPath} (hA : MeasurableSet[ℱ s] A)
    {W : CPath → ℝ} (hw : Measurable[ℱ s] W) {K : ℝ} (hk : ∀ p, ‖W p‖ ≤ K) :
    (∫ p in A, W p * (corrected F B t p - corrected F B s p) ∂μ) = 0 := by
  rw [← integral_indicator (ℱ.le s _ hA)]
  simp_rw [indicator_mul_left]
  refine martingale_weight hm hst (hw.indicator hA) ?_
  exact ((hm.integrable t).sub (hm.integrable s)).bdd_mul
    ((hw.indicator hA).mono (ℱ.le s) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun p => (norm_indicator_le_norm_self W p).trans (hk p))

include hf hb ha hm in
private lemma correction_martingale : Martingale (correction F B) ℱ μ := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  have hD' (x) : ‖B x‖ ≤ |D| := (hD x (mem_univ _)).trans (le_abs_self _)
  have had := action_adapted hb ha
  have hx : Continuous (fun x => B x * F x) := hb.mul hf
  have hmeas (t) := (had t).mono (ℱ.le t)
  refine martingale_of_increments ?_ ?_ ?_
  · intro t
    exact (((had t).mul (hm.stronglyAdapted t)).sub (action_adapted hx ha t)).add
      (((had t).pow 2).div stronglyMeasurable_const)
  · intro t
    have hi := (hm.integrable t).bdd_mul (hmeas t).aestronglyMeasurable
      (Eventually.of_forall (action_bound hD' t))
    have hj := (action_integrable (μ := μ) hb t).bdd_mul (hmeas t).aestronglyMeasurable
      (Eventually.of_forall (action_bound hD' t))
    unfold correction
    simp only [sq]
    exact (hi.sub (action_integrable hx t)).add (hj.div_const 2)
  intro s t hst A hA
  let M := corrected F B
  let H := fun (u : ℝ) (p : CPath) => B (p u.toNNReal) * (M t p - M u.toNNReal p)
  have hc (p : CPath) : Continuous (fun u => H u p) := by
    have hn : Continuous (fun v => M v p) :=
      (hf.comp p.continuous).sub (action_continuous hb p)
    exact (hb.comp (p.continuous.comp continuous_real_toNNReal)).mul
      (continuous_const.sub (hn.comp continuous_real_toNNReal))
  have hj : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable hc fun u =>
      (hb.measurable.comp (ContinuousMap.measurable_eval _)).mul
        ((hm.stronglyAdapted.stronglyMeasurable (i := t)).measurable.sub
          (hm.stronglyAdapted.stronglyMeasurable (i := u.toNNReal)).measurable)
  obtain ⟨K, _, hk⟩ := corrected_bound hf hb t
  have hI : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc (s : ℝ) t)).prod (μ.restrict A)) := by
    refine Integrable.of_bound hj.aestronglyMeasurable (|D| * (K + K)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    simp only [Function.uncurry, H, norm_mul]
    refine mul_le_mul (hD' _) ((norm_sub_le _ _).trans (add_le_add (hk t le_rfl _)
      (hk _ (Real.toNNReal_le_iff_le_coe.mpr hz.2) _))) (norm_nonneg _) (abs_nonneg _)
  have hzero : (∫ u in Ioc (s : ℝ) t, ∫ p in A, H u p ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hs : s ≤ u.toNNReal := by
      simpa using Real.toNNReal_mono hu.1.le
    exact set_weight hm (Real.toNNReal_le_iff_le_coe.mpr hu.2) (ℱ.mono hs _ hA)
      (W := fun p => B (p u.toNNReal)) (hb.comp_stronglyMeasurable (ha _)).measurable
      (fun _ => hD' _)
  have hleft : Integrable (fun p => action B s p * (M t p - M s p)) (μ.restrict A) :=
    (((hm.integrable t).sub (hm.integrable s)).bdd_mul (hmeas s).aestronglyMeasurable
      (Eventually.of_forall (action_bound hD' s))).integrableOn
  rw [integral_integral_swap hI] at hzero
  simp_rw [correction_sub hf hb _ hst]
  rw [integral_add hleft (g := fun p => ∫ u in Ioc (s : ℝ) t, H u p) hI.integral_prod_right,
    set_weight hm hst hA (had s).measurable (action_bound hD' s), zero_add]
  exact hzero

include hf hb ha hm in
/-- Under a finite path measure and a filtration adapting the coordinate process, suppose
`F, B, V` are continuous state functions and `F` corrected by `B` is a martingale. Then `F²`
corrected by `2 F B + V` is a martingale exactly when the square of the first martingale
minus the integrated `V` is a martingale. -/
public theorem corrected_square_iff (hv : Continuous V) :
    Martingale (corrected (fun x => F x ^ 2) (fun x => 2 * F x * B x + V x)) ℱ μ ↔
      Martingale (fun t p => corrected F B t p ^ 2 - action V t p) ℱ μ := by
  let H := corrected (fun x => F x ^ 2) (fun x => 2 * F x * B x + V x)
  let D := (2 : ℝ) • correction F B
  have hd : Martingale D ℱ μ := (correction_martingale hf hb ha hm).smul 2
  suffices h : (fun t p => corrected F B t p ^ 2 - action V t p) = H - D by
    rw [h]
    refine ⟨fun hh => hh.sub hd, fun hh => ?_⟩
    simpa only [sub_add_cancel] using hh.add hd
  unfold H D
  funext t p
  have he : action (fun x => 2 * F x * B x + V x) t p =
      2 * action (fun x => B x * F x) t p + action V t p := by
    have hc := p.continuous.comp continuous_real_toNNReal
    have hi : Continuous (fun u : ℝ => 2 * F (p u.toNNReal) * B (p u.toNNReal)) :=
      (continuous_const.mul (hf.comp hc)).mul (hb.comp hc)
    have hj : Continuous (fun u : ℝ => V (p u.toNNReal)) := hv.comp hc
    unfold action
    rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, correction, corrected, he]
  ring

end Domains.Biology.PopulationGenetics.TwoScaleSelection
