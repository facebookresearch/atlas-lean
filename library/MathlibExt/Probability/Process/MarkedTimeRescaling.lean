/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.Density.DistributionFunction

/-!
# Time rescaling for a finite marked Poisson law

A deterministic density on a bounded time interval and a mark space gives a separate
clock for each mark. The image of the finite Poisson law under these clocks is the
Poisson law of unit density on the region under their terminal values. A single fixed
spike shows that deterministic right-hand rates alone do not imply this count law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.PoissonPointProcess

-- The unnormalised probability integral transform includes zero-mass fibres.
private lemma map_cumulative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) :
    μ.map (fun x ↦ μ.real (Iic x)) = volume.restrict (Icc 0 (μ.real univ)) := by
  by_cases hz : μ univ = 0
  · have hzero : μ = 0 := by
      ext s _
      exact le_zero_iff.mp ((measure_mono (subset_univ s)).trans_eq hz)
    simp [hzero]
  have ht := measure_ne_top μ univ
  let ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz ht]⟩
  have hc : Continuous (cdf ν) :=
    CDIS.continuous_cdf_of_measure_singleton fun x ↦ by simp [ν, hμ x]
  let c := μ.real univ
  have hp : 0 < c := ENNReal.toReal_pos hz ht
  have he : (fun x ↦ μ.real (Iic x)) = (c * ·) ∘ cdf ν := by
    funext x
    simp only [Function.comp_apply, cdf_eq_real, ν, measureReal_def, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact (mul_inv_cancel_left₀ hp.ne' _).symm
  have hs : μ univ • ν = μ := by
    ext s _
    exact ENNReal.mul_inv_cancel_left hz ht
  have hm : Measurable (c * ·) := measurable_const.mul measurable_id
  have hpre : (c * ·) ⁻¹' Icc 0 c = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc, mul_nonneg_iff_of_pos_left hp]
    exact and_congr_right fun _ ↦ by
      simpa using (show c * x ≤ c * 1 ↔ x ≤ 1 from mul_le_mul_iff_right₀ hp)
  rw [he, ← Measure.map_map hm hc.measurable]
  have hmν : μ.map (cdf ν) = μ univ • volume.restrict (Icc (0 : ℝ) 1) := by
    calc
      _ = (μ univ • ν).map (cdf ν) := by rw [hs]
      _ = _ := by rw [Measure.map_smul _ hc.measurable.aemeasurable, map_cdf_eq_uniform ν hc]
  rw [hmν, Measure.map_smul _ hm.aemeasurable]
  ext s h
  rw [smul_apply, smul_eq_mul, Measure.map_apply hm h, Measure.restrict_apply (hm h),
    Measure.restrict_apply h, ← hpre, ← preimage_inter, Real.volume_preimage_mul_left hp.ne',
    abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp,
    show ENNReal.ofReal c = μ univ from ENNReal.ofReal_toReal ht,
    ENNReal.mul_inv_cancel_left hz ht]

variable {M : Type*} [MeasurableSpace M]

/-- For a time horizon $T$ and nonnegative joint density $f$, replace the time of a
point $(s,m)$ by the integral of $f(t,m)$ over $[0,T]∩(-∞,s]$, keeping its mark.
An infinite integral is represented by zero. -/
@[expose] public noncomputable def markedTime (T : ℝ) (f : ℝ × M → ℝ≥0∞) (p : ℝ × M) : ℝ × M :=
  (((volume.restrict (Icc 0 T)).withDensity (fun t ↦ f (t, p.2))).real (Iic p.1), p.2)

/-- The closed time section at mark $m$ runs from zero to the value of its clock at $T$.
The section is a singleton for a zero or infinite integral. -/
@[expose] public def markedRegion (T : ℝ) (f : ℝ × M → ℝ≥0∞) : Set (ℝ × M) :=
  {p | p.1 ∈ Icc 0 (markedTime T f (T, p.2)).1}

variable (T : ℝ) {f : ℝ × M → ℝ≥0∞}

private lemma measurable_markedTime (hf : Measurable f) : Measurable (markedTime T f) := by
  let g : ℝ × (ℝ × M) → ℝ≥0∞ := fun z ↦ f (z.1, z.2.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk measurable_snd.snd)
  have hi := hg.indicator (measurableSet_le measurable_fst measurable_snd.fst)
  refine Measurable.prodMk ?_ measurable_snd
  have h := (hi.lintegral_prod_left' (μ := volume.restrict (Icc 0 T))).ennreal_toReal
  convert h using 1
  funext p
  simp only [measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← lintegral_indicator measurableSet_Iic]
  congr 1

private lemma measurableSet_markedRegion (hf : Measurable f) : MeasurableSet (markedRegion T f) :=
  (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst
    ((measurable_markedTime T hf).comp (measurable_const.prodMk measurable_snd)).fst)

variable (κ : Measure M) [SFinite κ]

/-- Let the mark measure $κ$ be s-finite. For measurable nonnegative $f$ with finite
integral against $dt\,dκ$ on $[0,T]$ times the mark space, rescaling each time by its
own mark's integrated density sends $f\,dt\,dκ$ there to $dτ\,dκ$ restricted to the
region below the terminal clocks. No strict increase of the clocks is required.
An empty time interval gives zero measures. -/
public theorem map_markedTime (hf : Measurable f)
    [IsFiniteMeasure (((volume.restrict (Icc 0 T)).prod κ).withDensity f)] :
    (((volume.restrict (Icc 0 T)).prod κ).withDensity f).map (markedTime T f) =
      (volume.prod κ).restrict (markedRegion T f) := by
  let ρ := volume.restrict (Icc 0 T)
  have hfin : ∀ᵐ m ∂κ, (∫⁻ t, f (t, m) ∂ρ) < ∞ := by
    apply ae_lt_top hf.lintegral_prod_left'
    rw [← lintegral_prod_symm' f hf, ← setLIntegral_univ, ← withDensity_apply f .univ]
    exact measure_ne_top _ _
  ext s hs
  have hpre := measurable_markedTime T hf hs
  rw [Measure.map_apply (measurable_markedTime T hf) hs, withDensity_apply f hpre,
    ← lintegral_indicator hpre, lintegral_prod_symm' _ (hf.indicator hpre),
    Measure.restrict_apply hs, Measure.prod_apply_symm (hs.inter (measurableSet_markedRegion T hf))]
  apply lintegral_congr_ae
  filter_upwards [hfin] with m hm
  let μ := ρ.withDensity (fun t ↦ f (t, m))
  have : IsFiniteMeasure μ := ⟨by rwa [show μ = _ from rfl, withDensity_apply _ .univ,
    setLIntegral_univ]⟩
  have he : μ.real (Iic T) = μ.real univ := by
    simp only [measureReal_def, μ, withDensity_apply _ measurableSet_Iic, withDensity_apply _ .univ,
      setLIntegral_univ, ρ, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_right.mpr (show Icc 0 T ⊆ Iic T from fun _ h ↦ h.2)]
  let j : ℝ → ℝ × M := fun t ↦ (t, m)
  have hj : Measurable j := measurable_id.prodMk measurable_const
  have hmono : Monotone (fun x ↦ μ.real (Iic x)) := fun _ _ h ↦
    measureReal_mono (Iic_subset_Iic.mpr h)
  calc
    _ = μ (j ⁻¹' (markedTime T f ⁻¹' s)) := by
      rw [show μ = ρ.withDensity (fun t ↦ f (t, m)) from rfl, withDensity_apply _ (hj hpre),
        ← lintegral_indicator (hj hpre)]
      exact lintegral_congr fun t ↦ (indicator_comp_right j (g := f) (s := markedTime T f ⁻¹' s)
        (x := t)).symm
    _ = (μ.map (fun x ↦ μ.real (Iic x))) (j ⁻¹' s) := by
      rw [Measure.map_apply hmono.measurable (hj hs)]
      rfl
    _ = _ := by
      rw [map_cumulative μ (fun x ↦ withDensity_absolutelyContinuous ρ _ (measure_singleton x)),
        Measure.restrict_apply (hj hs), ← he]
      rfl

-- Projection onto the time coordinate integrates the indicator over each mark section.
private lemma map_fst_region {R : Set (ℝ × M)} (hR : MeasurableSet R) :
    ((volume.prod κ).restrict R).map Prod.fst =
      volume.withDensity (fun t ↦ κ (Prod.mk t ⁻¹' R)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    Measure.prod_apply ((measurable_fst hs).inter hR), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht]
    congr 1
    ext m
    simp [ht]
  · rw [indicator_of_notMem ht]
    have he : Prod.mk t ⁻¹' (Prod.fst ⁻¹' s ∩ R) = ∅ := by ext m; simp [ht]
    rw [he, measure_empty]

-- Restriction to the count event picks out one term in the finite Poisson law.
private lemma restrict_count {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (hp : μ univ ≠ 0) (n : ℕ) :
    let A := {η : Measure E | η univ = n}
    (poissonPointProcess μ).restrict A = poissonPointProcess μ A •
      (Measure.pi fun _ : Fin n ↦ (μ univ)⁻¹ • μ).map countingMeasure := by
  intro A
  have hA : MeasurableSet A := (Measure.measurable_coe .univ) (measurableSet_singleton _)
  let c := ENNReal.ofReal (Real.exp (-μ.real univ) / n.factorial)
  let π := Measure.pi fun _ : Fin n ↦ μ
  have he : (poissonPointProcess μ).restrict A = c • π.map countingMeasure := by
    ext s hs
    rw [Measure.restrict_apply hs, poissonPointProcess, Measure.sum_apply _ (hs.inter hA),
      tsum_eq_single n]
    · rw [smul_apply, smul_apply, Measure.map_apply (measurable_countingMeasure n) (hs.inter hA),
        Measure.map_apply (measurable_countingMeasure n) hs]
      congr 1
      congr 1
      ext x
      simp [A, countingMeasure_apply _ .univ]
    · intro k hk
      rw [smul_apply, Measure.map_apply (measurable_countingMeasure k) (hs.inter hA)]
      have hempty : (countingMeasure : (Fin k → E) → Measure E) ⁻¹' (s ∩ A) = ∅ := by
        ext x
        simp [A, countingMeasure_apply _ .univ, hk]
      rw [hempty, measure_empty, smul_zero]
  have hmass := congrArg (fun ν ↦ ν univ) he
  simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_countingMeasure n) .univ, preimage_univ, π,
    Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmass
  have hπ : (Measure.pi fun _ : Fin n ↦ (μ univ)⁻¹ • μ) = (μ univ)⁻¹ ^ n • π := by
    have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]⟩
    apply Measure.pi_eq
    intro s _
    simp only [π, smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, hmass, hπ, Measure.map_smul _ (measurable_countingMeasure n).aemeasurable,
    smul_smul, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hp (measure_ne_top _ _),
    one_pow, mul_one]

/-- **Rescaling the finite Poisson model.** On $[0,T]$ with s-finite mark measure $κ$,
let $f$ be a measurable nonnegative density of finite total mass. Start from the Poisson
law of intensity $f(t,m)\,dt\,dκ(m)$, not merely a limit of short-interval probabilities.
The new counting measure has the finite Poisson law on the region $R$ under the terminal
clocks, with intensity $dτ\,dκ(m)$. This law uses unordered independent uniform points
given their count when the region has positive mass. The count is Poisson with mean the
integral of the terminal clocks, and is zero almost surely for a null region. Projecting
to time gives the Poisson law whose density is the mark measure of each section of $R$.
Infinite clock values are represented by zero on the exceptional null set of marks.

Derived here for the explicit joint density model in the ATLAS page
*Time-rescaling theorem for marked point processes*, Expansion. -/
public theorem poissonPointProcess_markedTime (hf : Measurable f)
    [IsFiniteMeasure (((volume.restrict (Icc 0 T)).prod κ).withDensity f)] :
    let Q := (poissonPointProcess (((volume.restrict (Icc 0 T)).prod κ).withDensity f)).map
      (fun η ↦ η.map (markedTime T f))
    let ν := (volume.prod κ).restrict (markedRegion T f)
    ∃ _ : IsFiniteMeasure ν,
      Q = poissonPointProcess ν ∧
      Q.map (fun η ↦ η univ) =
        (poissonMeasure (∫⁻ m, ENNReal.ofReal (markedTime T f (T, m)).1 ∂κ).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) ∧
      (ν univ ≠ 0 → ∀ n : ℕ, let A := {η : Measure (ℝ × M) | η univ = n}
        Q.restrict A = Q A • (Measure.pi fun _ : Fin n ↦ (ν univ)⁻¹ • ν).map countingMeasure) ∧
      Q.map (fun η ↦ η.map Prod.fst) = poissonPointProcess (ν.map Prod.fst) ∧
      ν.map Prod.fst = volume.withDensity (fun t ↦ κ (Prod.mk t ⁻¹' markedRegion T f)) := by
  intro Q ν
  have hR := measurableSet_markedRegion T hf
  have he := map_markedTime T κ hf
  have hν : IsFiniteMeasure ν := by unfold ν; rw [← he]; infer_instance
  have hQ : Q = poissonPointProcess ν := by
    unfold Q
    rw [map_map _ (measurable_markedTime T hf)]
    congr 1
  refine ⟨hν, hQ, ?_, ?_, ?_, map_fst_region κ hR⟩
  · rw [hQ, map_apply_eq_poissonMeasure ν .univ]
    have hmass : ν univ = ∫⁻ m, ENNReal.ofReal (markedTime T f (T, m)).1 ∂κ := by
      rw [show ν = _ from rfl, Measure.restrict_apply_univ, Measure.prod_apply_symm hR]
      exact lintegral_congr fun m ↦ by
        change volume (Icc 0 (markedTime T f (T, m)).1) = _
        rw [Real.volume_Icc, sub_zero]
    rw [hmass]
  · rw [hQ]
    exact restrict_count ν
  · rw [hQ, map_map ν measurable_fst]

open Filter Topology in
/-- **A fixed spike is invisible to right-hand rates.** Take one outcome, one mark and
one spike at time $1$ in $[0,2]$. For every time $t$ and mark set $B$, the probability
of a spike in $(t,t+d]$ with mark in $B$, divided by $d$, tends to zero as $d$ decreases
to zero. The history is trivial. With this zero density the rescaled count is one with
probability one, whereas a Poisson variable of mean the integrated terminal clock has
probability zero of being one. -/
public theorem fixedSpike_zero_rate :
    (∀ (t : ℝ) (B : Set Unit), Tendsto (fun d : ℝ ↦ (Measure.dirac ()).real
      {ω : Unit | (1 : ℝ) ∈ Ioc t (t + d) ∧ ω ∈ B} / d) (𝓝[>] 0) (𝓝 0)) ∧
    (Measure.dirac ()) {ω : Unit |
      ((Measure.dirac ((1 : ℝ), ω)).map (markedTime 2 (fun _ ↦ 0))) univ = 1} = 1 ∧
    (poissonMeasure (∫⁻ m, ENNReal.ofReal (markedTime 2 (fun _ ↦ 0) (2, m)).1
      ∂Measure.dirac ()).toNNReal) {1} = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t B
    apply tendsto_const_nhds.congr'
    by_cases ht : t < 1
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with d hd
      have h : t + d < 1 := by linarith [hd.2]
      simp [not_le.mpr h]
    · exact Eventually.of_forall fun d ↦ by simp [ht]
  · simp
  · simp [markedTime, poissonMeasure_singleton]

end MathlibExt.Probability.PoissonPointProcess
