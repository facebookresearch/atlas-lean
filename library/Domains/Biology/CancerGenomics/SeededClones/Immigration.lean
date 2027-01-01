/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.CloneFiltration
public import Domains.Biology.CancerGenomics.SeededClones.SeededMoments

/-!
# The compensated population is a martingale

Let the source `f` be nonnegative on `[0, ∞)` and integrable on every `[0, t]` with `t ≥ 0`.
For birth and death rates `b, d ≥ 0` and seeded count `Z(t)`, the process
`exp(-(b - d)t) (Z(t) - E[Z(t)])` is a martingale in the natural filtration of the observed
population counts.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive ProbabilityTheory.PoissonFutureReward

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

private lemma primitive_mono {f : ℝ → ℝ} (hp : ∀ u, 0 ≤ u → 0 ≤ f u) (hi :
    LocallyIntervalIntegrable f) : MonotoneOn (prim f) (Ici 0) := by
  intro s hs t ht hst
  exact intervalIntegral.integral_mono_interval le_rfl hs hst
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hp x hx.1.le) (hi t ht)

private abbrev seedHist (f : ℝ → ℝ) (b d : ℝ≥0) (s : ℝ≥0) (w : SeedInput) (u : Iic s) :=
    populationSum f b d (u.val : ℝ) w
private lemma measurable_hist {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (b d : ℝ≥0) (s : ℝ≥0) :
    Measurable (seedHist f b d s) :=
  Measurable.of_eval fun u => Measurable.tsum (measurable_obs (meas_clipped u.val.coe_nonneg
    (hi u.val u.val.coe_nonneg) (meas_countMark ..)))

/-- Initial count vector of a single founder. -/
abbrev origin := initialState 1
private abbrev birthTime (f : ℝ → ℝ) (s v : ℝ) := cutInv (prim f) s v
private lemma time_nonneg_age {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hi : LocallyIntervalIntegrable f)
    (v : ℝ) : 0 ≤ s - birthTime f s v :=
  sub_nonneg.mpr (cutLeast hs (cont_prim hs (hi s hs)) v).1.1.2

private lemma clipped_at {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0)
    {u s v : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hv : v ≤ prim f u) (y : Steps 1) :
    populationMark f b d u (v, y) = yc b d origin ⟨u - birthTime f s v, by
      unfold birthTime
      rw [← cut_coherent hu hus (hi u hu) (hi s (hu.trans hus))
        (primitive_mono hp hi hu (hu.trans hus) hus) hv]
      exact time_nonneg_age hu hi v⟩ y := by
  have he := cut_coherent hu hus (hi u hu) (hi s (hu.trans hus))
    (primitive_mono hp hi hu (hu.trans hus) hus) hv
  simp only [populationMark, clipped, countMark, ite_eq_left hv, he]; rfl

private lemma measurable_seen_clone {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤
    u → 0 ≤ f u) (b d : ℝ≥0)
    (s : ℝ≥0) (e : ℕ → ℝ) (k : ℕ) (p : {j : ℕ // j ≠ k} → Steps 1) : let v := epoch k e
    let a : ℝ≥0 := ⟨s - birthTime f s v, time_nonneg_age s.coe_nonneg hi v⟩
    Measurable[historyFiltration b d origin a] (fun y => seedHist f b d s (e, plug k p y)) := by
  intro v a
  let pastSpace : MeasurableSpace (Steps 1) := historyFiltration b d origin a
  apply Measurable.of_eval; intro u
  change Measurable[historyFiltration b d origin a] (fun y => ∑' j, populationMark f b d (u.val : ℝ)
    (epoch j e, plug k p y j))
  apply Measurable.tsum
  intro j
  by_cases hj : j = k
  · subst j; simp only [plug]
    by_cases hv : epoch k e ≤ prim f u.val
    · have hle : (u.val : ℝ) ≤ s := u.property
      simp_rw [clipped_at hi hp b d u.val.coe_nonneg hle hv]
      apply (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      apply (measurable_pi_apply (1 : Fin 2)).comp
      apply StronglyMeasurable.measurable
      apply ((Filtration.stronglyAdapted_natural (u := trajectory b d origin)
        (fun t => (measurable_traj b d origin t).stronglyMeasurable)) _).mono
      apply (historyFiltration b d origin).mono
      exact (sub_le_sub_right hle _ : (u.val : ℝ) - birthTime f s v ≤ s - birthTime f s v)
    · simp only [populationMark, clipped, ite_eq_right hv]; exact measurable_const
  · simp only [plug, dite_eq_right hj]; exact measurable_const

private lemma unseen_clone {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤
    f u) (b d : ℝ≥0)
    (s : ℝ≥0) (e : ℕ → ℝ) (k : ℕ) (p : {j : ℕ // j ≠ k} → Steps 1) {v z : Steps 1} (hk :
      prim f s < epoch k e) :
    seedHist f b d s (e, plug k p v) = seedHist f b d s (e, plug k p z) := by
  funext u
  apply tsum_congr
  intro j
  by_cases hj : j = k
  · subst j
    have hn := (lt_of_le_of_lt (primitive_mono hp hi u.val.coe_nonneg s.coe_nonneg
      (show (u.val : ℝ) ≤ s from u.property)) hk).not_ge
    simp only [obs, populationMark, clipped, ite_eq_right hn]
  · simp [obs, plug, hj]

private abbrev older (f : ℝ → ℝ) (s v : ℝ) := v ≤ prim f s
private abbrev growth (b d : ℝ≥0) (s t : ℝ) := ENNReal.ofReal (exp (((b : ℝ) - d) * (t - s)))

private lemma one_mark (f : ℝ → ℝ) (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0) {s t : ℝ≥0}
    (hst : s ≤ t) (H : (Iic s → ℝ≥0∞) → ℝ≥0∞) (hH : Measurable H) (k : ℕ) (e : ℕ → ℝ) (p :
      {j : ℕ // j ≠ k} → Steps 1) :
    let Q := cloneLaw b d
    let v := epoch k e
    let W y := H (seedHist f b d s (e, plug k p y))
    (∫⁻ y, populationMark f b d t (v, y) * W y ∂Q) = growth b d s t *
      (∫⁻ y, populationMark f b d s (v, y) * W y ∂Q) +
      (if older f s v then 0 else markMean Q (populationMark f b d t) v) * ∫⁻ y, W y ∂Q := by
  intro Q v W
  have hst' : (s : ℝ) ≤ t := hst
  have hA := primitive_mono hp hi s.coe_nonneg t.coe_nonneg hst'
  by_cases h : older f s v
  · rw [ite_eq_left h, zero_mul, add_zero]
    let a : ℝ≥0 := ⟨s - birthTime f s v, time_nonneg_age s.coe_nonneg hi v⟩
    let b' : ℝ≥0 := ⟨t - birthTime f t v, time_nonneg_age t.coe_nonneg hi v⟩
    have he := cut_coherent s.coe_nonneg hst' (hi _ s.coe_nonneg) (hi _ t.coe_nonneg) hA h
    have hab : a ≤ b' := by
      change (s : ℝ) - cutInv (prim f) s v ≤ t - cutInv (prim f) t v
      rw [he]
      linarith only [hst']
    have hw : Measurable[historyFiltration b d origin a] W :=
      hH.comp (measurable_seen_clone hi hp b d s e k p)
    have ht' (y) : populationMark f b d t (v, y) = yc b d origin b' y :=
      clipped_at hi hp b d t.coe_nonneg le_rfl (h.trans hA) _
    have hs' (y) : populationMark f b d s (v, y) = yc b d origin a y :=
      clipped_at hi hp b d s.coe_nonneg le_rfl h _
    simp_rw [ht', hs']
    have he' : (b' : ℝ) - a = t - (s : ℝ) := by
      change ((t : ℝ) - cutInv (prim f) t v) - (s - cutInv (prim f) s v) = _
      rw [he]
      ring
    simpa only [growth, he'] using clone_history_weight b d origin hab hw
  · rw [ite_eq_right h]
    have hzero (y : Steps 1) : populationMark f b d s (v, y) = 0 := ite_eq_right h
    simp_rw [hzero, zero_mul, lintegral_zero, mul_zero, zero_add]
    let y₀ : Steps 1 := fun _ => (id, 0)
    have hW (y : Steps 1) : W y = W y₀ := congrArg H (unseen_clone hi hp b d s e k p
      (lt_of_not_ge h))
    have hfun : W = fun _ => W y₀ := funext hW
    conv_lhs => enter [2, y]; rw [hW y]
    rw [lintegral_mul_const (f := fun y => populationMark f b d t (v, y)) (W y₀)
      ((meas_clipped t.coe_nonneg (hi _ t.coe_nonneg) (meas_countMark b d t)).comp
      (measurable_const.prodMk measurable_id))]
    have hI : (∫⁻ y, W y ∂Q) = W y₀ := by rw [hfun, lintegral_const]; simp
    rw [hI]

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- The exponential gap law at rate one is a probability measure. -/
local instance expGapLaw : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos

private lemma integrate_mark_eq {P E Z : Type*} [MeasurableSpace P] [MeasurableSpace E]
    [MeasurableSpace Z]
    {μ : Measure P} {ν : Measure E} [SFinite ν] {R : Measure Z} {J : P × E → Z} (mp :
      MeasurePreserving J (μ.prod ν) R)
    {F G H : Z → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) (c a : ℝ≥0∞)
    (h : ∀ p, (∫⁻ y, F (J (p, y)) ∂ν) = c * (∫⁻ y, G (J (p, y)) ∂ν) + a * ∫⁻ y, H (J (p, y)) ∂ν) :
    (∫⁻ z, F z ∂R) = c * (∫⁻ z, G z ∂R) + a * ∫⁻ z, H z ∂R := by
  have hlin (V : Z → ℝ≥0∞) (hm : Measurable V) : (∫⁻ z, V z ∂R) = ∫⁻ p, ∫⁻ y, V (J (p, y)) ∂ν ∂μ :=
    (mp.lintegral_comp hm).symm.trans (lintegral_prod (fun p => V (J p))
      (hm.comp mp.measurable).aemeasurable)
  rw [hlin F hF, hlin G hG, hlin H hH,
    ← lintegral_const_mul (f := fun p => ∫⁻ y, G (J (p, y)) ∂ν) c
      (hG.comp mp.measurable).lintegral_prod_right',
    ← lintegral_const_mul (f := fun p => ∫⁻ y, H (J (p, y)) ∂ν) a
      (hH.comp mp.measurable).lintegral_prod_right',
    ← lintegral_add_left (f := fun p => c * ∫⁻ y, G (J (p, y)) ∂ν)
      (measurable_const.mul (hG.comp mp.measurable).lintegral_prod_right')]
  exact lintegral_congr h

private abbrev histTest (f : ℝ → ℝ) (b d : ℝ≥0) (s : ℝ≥0) (H :
    (Iic s → ℝ≥0∞) → ℝ≥0∞) (w : SeedInput) := H (seedHist f b d s w)
private lemma test_past {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0)
    (s : ℝ≥0) (H : (Iic s → ℝ≥0∞) → ℝ≥0∞) (Y : ℕ → Steps 1) :
    ReadsPast (prim f s) (fun e => histTest f b d s H (e, Y)) := by
  intro e e' h
  apply congrArg H
  funext u; apply tsum_congr; intro k
  have hr := primitive_mono hp hi u.val.coe_nonneg s.coe_nonneg (show (u.val : ℝ) ≤
    s from u.property)
  specialize h k
  by_cases h1 : epoch k e ≤ prim f s <;> by_cases h2 : epoch k e' ≤ prim f s <;> simp only [cens,
    h1, h2, ↓reduceIte, Option.some.injEq] at h
  · change populationMark f b d u.val (epoch k e, _) = populationMark f b d u.val (epoch k e',
    _); rw [h]
  · contradiction
  · contradiction
  · simp only [obs, populationMark, clipped, ite_eq_right (fun p : epoch k e ≤
    prim f u.val => h1 (p.trans hr)), ite_eq_right (fun p : epoch k e' ≤
    prim f u.val => h2 (p.trans hr))]

private lemma all_marks (f : ℝ → ℝ) (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) (H : (Iic s → ℝ≥0∞) → ℝ≥0∞) (hH : Measurable H) (e : ℕ → ℝ) :
    let Q := cloneLaw b d; let R := seqLaw Q; let W (Y : ℕ → Steps 1) := histTest f b d s H (e, Y)
    (∫⁻ Y, populationSum f b d t (e, Y) * W Y ∂R) = growth b d s t *
      (∫⁻ Y, populationSum f b d s (e, Y) * W Y ∂R) +
      afterSum (markMean Q (populationMark f b d t)) (prim f s) e * ∫⁻ Y, W Y ∂R := by
  intro Q R W
  let G (r : ℝ≥0) (k : ℕ) (Y : ℕ → Steps 1) := populationMark f b d r (epoch k e, Y k)
  let g := markMean Q (populationMark f b d t)
  let h (k : ℕ) := if older f s (epoch k e) then 0 else g (epoch k e)
  let c := growth b d s t
  have hw : Measurable W := (hH.comp (measurable_hist hi b d s)).comp
    (measurable_const.prodMk measurable_id)
  have hm (r : ℝ≥0) (k : ℕ) : Measurable (G r k) :=
    (meas_clipped r.coe_nonneg (hi _ r.coe_nonneg) (meas_countMark b d r)).comp
    (measurable_const.prodMk (measurable_pi_apply k))
  have hterm (k : ℕ) : (∫⁻ Y, G t k Y * W Y ∂R) = c * (∫⁻ Y, G s k Y * W Y ∂R) + h k * ∫⁻ Y,
    W Y ∂R := by
    apply integrate_mark_eq (split_plug_law Q k) ((hm t k).mul hw) ((hm s k).mul hw) hw
    intro p
    simp only [G, Pi.mul_apply, show ∀ y, plug k p y k = y from fun y => dite_eq_left rfl]
    exact one_mark f hi hp b d hst H hH k e p
  have hsum (r : ℝ≥0) : (∫⁻ Y, populationSum f b d r (e, Y) * W Y ∂R) = ∑' k, ∫⁻ Y, G r k Y *
    W Y ∂R := by
    change (∫⁻ Y, (∑' k, G r k Y) * W Y ∂R) = _
    simp_rw [← ENNReal.tsum_mul_right]
    exact lintegral_tsum (f := fun k Y => G r k Y * W Y) (fun k => ((hm r k).mul hw).aemeasurable)
  rw [hsum t, hsum s]
  simp_rw [hterm, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  congr 2
  apply tsum_congr; intro k
  simp only [h, g, older, ← not_le, ite_not]

private abbrev futureMean (f : ℝ → ℝ) (b d : ℝ≥0) (s t : ℝ≥0) :=
  ∫⁻ e, reward (markMean (cloneLaw b d) (populationMark f b d t)) (prim f s) e ∂gaps

private lemma aggregate_history (f : ℝ → ℝ) (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u →
    0 ≤ f u) (b d : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) (H : (Iic s → ℝ≥0∞) → ℝ≥0∞) (hH : Measurable H) :
    let μ := seedInputMeasure b d; let W := histTest f b d s H
    (∫⁻ w, populationSum f b d t w * W w ∂μ) = growth b d s t *
      (∫⁻ w, populationSum f b d s w * W w ∂μ) + futureMean f b d s t * ∫⁻ w, W w ∂μ := by
  intro μ W
  let Q := cloneLaw b d; let R := seqLaw Q; let A := prim f s
  let c := growth b d s t; let g := markMean Q (populationMark f b d t)
  let m (e : ℕ → ℝ) := ∫⁻ Y, W (e, Y) ∂R
  let G (r : ℝ≥0) (e : ℕ → ℝ) := ∫⁻ Y, populationSum f b d r (e, Y) * W (e, Y) ∂R
  have hW : Measurable W := hH.comp (measurable_hist hi b d s)
  have hm : Measurable m := hW.lintegral_prod_right'
  have hg : Measurable g := (meas_clipped t.coe_nonneg (hi _ t.coe_nonneg)
    (meas_countMark b d t)).lintegral_prod_right'
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg s.coe_nonneg fun u hu => hp u hu.1
  have hK (r : ℝ≥0) : Measurable (fun w => populationSum f b d r w * W w) :=
    (Measurable.tsum (measurable_obs (meas_clipped r.coe_nonneg (hi _ r.coe_nonneg)
      (meas_countMark ..)))).mul hW
  have hG (r) : Measurable (G r) := (hK r).lintegral_prod_right'
  have hprod (r : ℝ≥0) : (∫⁻ w, populationSum f b d r w * W w ∂μ) = ∫⁻ e, G r e ∂gaps :=
    lintegral_prod _ (hK r).aemeasurable
  have hprodW : (∫⁻ w, W w ∂μ) = ∫⁻ e, m e ∂gaps := lintegral_prod W hW.aemeasurable
  have hpW : ReadsPast A m := fun e e' he => lintegral_congr
    (fun Y => test_past hi hp b d s H Y e e' he)
  have hsplit (e) : G t e = c * G s e + afterSum g A e * m e := all_marks f hi hp b d hst H hH e
  rw [hprod t, hprod s, hprodW]
  calc
    _ = ∫⁻ e, (c * G s e + afterSum g A e * m e) ∂gaps := lintegral_congr hsplit
    _ = _ := by rw [lintegral_add_left (f := fun e => c * G s e) (measurable_const.mul (hG s)),
      lintegral_const_mul c (hG s), poisson_future A hA hg hm hpW]

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- The nonnegative count summed over all arrivals is measurable at each fixed time. -/
lemma meas_ensum {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (b d : ℝ≥0) (t : ℝ≥0) :
    Measurable (populationSum f b d t) :=
  Measurable.tsum (measurable_obs (meas_clipped t.coe_nonneg (hi _ t.coe_nonneg)
    (meas_countMark b d t)))
/-- Natural filtration of the total marked count observed at nonnegative times. -/
abbrev seedFil {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (b d : ℝ≥0) :=
  Filtration.natural (fun t : ℝ≥0 => populationSum f b d t)
    (fun t => (meas_ensum hi b d t).stronglyMeasurable)

/-- Expectation of the seeded population at the observation time. -/
def meanZ (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ) := ∫ w, seededClones f b d w t ∂seedInputMeasure b d
/-- Discounted difference between the population and its fixed-time mean. -/
def centered (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ≥0) (w : SeedInput) := exp (-(((b : ℝ) - d) * t)) *
    (seededClones f b d w t - meanZ f b d t)

private lemma setIntegral_population_eq_toReal {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp :
    ∀ u, 0 ≤ u → 0 ≤ f u) (b d : ℝ≥0)
    (t : ℝ≥0) (A : Set SeedInput) :
    (∫ w in A, seededClones f b d w t ∂seedInputMeasure b d) =
      (∫⁻ w in A, populationSum f b d t w ∂seedInputMeasure b d).toReal ∧
      (∫⁻ w in A, populationSum f b d t w ∂seedInputMeasure b d) ≠ ⊤ := by
  have hl := (mark_integrals f b d t.coe_nonneg (hi _ t.coe_nonneg) hp).1
  have hf : (∫⁻ w, populationSum f b d t w ∂seedInputMeasure b d) < ⊤ :=
    hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, ((setLIntegral_le_lintegral A _).trans_lt hf).ne⟩
  have heq (w) := count_sum t.coe_nonneg (hi _ t.coe_nonneg) b d w
  have h := integral_toReal (μ := (seedInputMeasure b d).restrict A)
    (meas_ensum hi b d t).aemeasurable
    (ae_restrict_of_ae (ae_lt_top (meas_ensum hi b d t) hf.ne))
  simpa only [populationSum, populationMark, heq] using h

private lemma set_cond_mean {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤
    f u) (b d : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set SeedInput) (hA : MeasurableSet[seedFil hi b d s] A) :
    let μ := seedInputMeasure b d
    (∫ w in A, populationAt f b d t w ∂μ) = exp (((b : ℝ) - d) * ((t : ℝ) - s)) *
      (∫ w in A, populationAt f b d s w ∂μ) +
      (futureMean f b d s t).toReal * μ.real A := by
  classical
  intro μ
  have hAm := (seedFil hi b d).le s A hA
  have ha : MeasurableSet[MeasurableSpace.comap (seedHist f b d s) inferInstance] A := by
    have heq : (seedFil hi b d) s = MeasurableSpace.comap (seedHist f b d s) inferInstance :=
      Filtration.natural_eq_comap (fun r : ℝ≥0 => populationSum f b d r)
        (fun r => (meas_ensum hi b d r).stronglyMeasurable) s
    exact heq ▸ hA
  obtain ⟨B, hB, he⟩ := MeasurableSpace.measurableSet_comap.mp ha
  have h := aggregate_history f hi hp b d hst (B.indicator (fun _ => 1))
    (measurable_const.indicator hB)
  have hw (w : SeedInput) : histTest f b d s (B.indicator (fun _ => 1)) w =
    A.indicator (fun _ => (1 : ℝ≥0∞)) w := by
    rw [←he]; rfl
  dsimp only at h
  simp_rw [hw] at h
  have hmul (r : ℝ≥0) (w) : populationSum f b d r w * A.indicator (fun _ => 1) w =
    A.indicator (populationSum f b d r) w := by
    by_cases h : w ∈ A <;> simp [h]
  simp_rw [hmul] at h
  simp_rw [lintegral_indicator hAm] at h
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  have eT := setIntegral_population_eq_toReal hi hp b d t A
  have eS := setIntegral_population_eq_toReal hi hp b d s A
  have hne := h ▸ eT.2
  rw [eT.1, h, ENNReal.toReal_add (ENNReal.add_ne_top.mp hne).1 (ENNReal.add_ne_top.mp hne).2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ←eS.1, growth, ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

/-- The exponentially discounted, centered seeded population is a martingale in the filtration of
its total counts. -/
lemma centered_martingale {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0) :
    Martingale (centered f b d) (seedFil hi b d) (seedInputMeasure b d) := by
  let μ := seedInputMeasure b d
  let X (t : ℝ≥0) := populationAt f b d t
  let e (t : ℝ≥0) := exp (-(((b : ℝ) - d) * t))
  have hint (t : ℝ≥0) : Integrable (X t) μ :=
    (seeded_mean t.coe_nonneg (hi _ t.coe_nonneg) (fun x hx => hp x hx.1) b d).1
  have hM (t : ℝ≥0) : Integrable (centered f b d t) μ :=
    ((hint t).sub (integrable_const (meanZ f b d t))).const_mul _
  have had : StronglyAdapted (seedFil hi b d) (centered f b d) := by
    intro t
    have hS := Filtration.stronglyAdapted_natural (u := fun t : ℝ≥0 => populationSum f b d t)
      (fun t => (meas_ensum hi b d t).stronglyMeasurable) t
    have hZ : StronglyMeasurable[seedFil hi b d t] (X t) := by
      have he : X t = fun w => (populationSum f b d t w).toReal := funext fun w =>
        (count_sum t.coe_nonneg (hi _ t.coe_nonneg) b d w).symm
      rw [he]; exact hS.measurable.ennreal_toReal.stronglyMeasurable
    exact (hZ.sub stronglyMeasurable_const).const_mul _
  refine ⟨had, fun s t hst => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
    ((seedFil hi b d).le s)
    (hM t) (fun _ _ _ => (hM s).integrableOn) (fun A hA _ => ?_) (had s).aestronglyMeasurable)⟩
  let c := exp (((b : ℝ) - d) * ((t : ℝ) - s))
  let L := (futureMean f b d s t).toReal
  have huniv : meanZ f b d t = c * meanZ f b d s + L := by
    simpa only [setIntegral_univ, probReal_univ, mul_one, meanZ, c, L] using set_cond_mean hi hp b d
      hst univ MeasurableSet.univ
  have hA' : (∫ w in A, X t w ∂μ) = c * (∫ w in A, X s w ∂μ) + L * μ.real A :=
    set_cond_mean hi hp b d hst A hA
  have hc : e t * c = e s := by unfold e c; rw [← exp_add]; congr 1; ring
  have hset (r : ℝ≥0) : (∫ w in A, centered f b d r w ∂μ) = e r *
    ((∫ w in A, X r w ∂μ) - μ.real A * meanZ f b d r) := by
    unfold centered; rw [integral_const_mul, integral_sub (hint r).integrableOn
      (integrable_const _), setIntegral_const, smul_eq_mul]
  rw [hset, hset, hA', huniv, ←hc]; ring

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
