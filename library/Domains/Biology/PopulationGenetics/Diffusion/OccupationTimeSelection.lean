/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.SelectionAbsorptionProcess
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.ProjIcc

/-! # Occupation times up to absorption in the Wright–Fisher diffusion with selection

The occupation measure lives on the open interval. Weighting by the variance times the
derivative of the fixation probability gives a continuous kernel and permits globally
twice continuously differentiable tests of the martingale problem. -/

public section

namespace MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess

open MeasureTheory Filter Set Topology ProbabilityTheory Real
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {σ p : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}

-- Push forward the region between zero and a measurable version of the absorption time.
private theorem occupation_measure (hX : IsWrightFisherSolution σ ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ‖g x‖ ≤ C) →
        Integrable (fun ω => ∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ),
          g (X t.toNNReal ω)) μ ∧
        (∫ ω, (∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ), g (X t.toNNReal ω)) ∂μ) =
          ∫ x, g x ∂ν := by
  let τ := fun ω => (absorptionTime X ω : ℝ)
  have hτ : Integrable τ μ := (integral_absorptionTime_selection hX h0).1
  let T := hτ.aestronglyMeasurable.mk τ
  have hm : Measurable T := hτ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : τ =ᵐ[μ] T := hτ.aestronglyMeasurable.ae_eq_mk
  let S := regionBetween (fun _ => 0) T univ
  have hs : MeasurableSet S := measurableSet_regionBetween measurable_const hm MeasurableSet.univ
  have hsfin : (μ.prod volume) S < ∞ := by
    have hpos : (fun _ => (0 : ℝ)) ≤ᵐ[μ.restrict univ] T := by
      rw [Measure.restrict_univ]
      exact he.mono fun ω h => h ▸ NNReal.coe_nonneg (absorptionTime X ω)
    rw [volume_regionBetween_eq_integral' (integrable_const _).integrableOn
      (hτ.congr he).integrableOn MeasurableSet.univ hpos]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((μ.prod volume).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hsfin⟩
  let Y := fun z : Ω × ℝ => X z.2.toNNReal z.1
  have hy : Measurable Y := by
    have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := X)
      hX.2.1 (fun t => (hX.2.2.1 t).mono (ℱ.le t))
    exact h.measurable.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
  refine ⟨((μ.prod volume).restrict S).map Y, inferInstance, ?_, ?_⟩
  · rw [ae_map_iff (p := fun x => x ∈ Ioo (0 : ℝ) 1) hy.aemeasurable measurableSet_Ioo,
      ae_restrict_iff' hs]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz hS
    have ht : z.2.toNNReal < absorptionTime X z.1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hS.2.1.le]
      exact hS.2.2.trans_eq hz.symm
    have hn : ¬(Y z = 0 ∨ Y z = 1) :=
      fun hb => ht.not_ge (csInf_le (OrderBot.bddBelow _) hb)
    exact ⟨lt_of_le_of_ne (hX.1 _ _).1 fun h => hn (.inl h.symm),
      lt_of_le_of_ne (hX.1 _ _).2 fun h => hn (.inr h)⟩
  · rintro g hg ⟨C, hC⟩
    have hi : IntegrableOn (g ∘ Y) S (μ.prod volume) :=
      Integrable.of_bound (hg.comp hy).aestronglyMeasurable C
        (ae_of_all _ fun z => hC _ (hX.1 _ _))
    have hind := (integrable_indicator_iff hs).mpr hi
    have heq : (fun ω => ∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ), g (X t.toNNReal ω)) =ᵐ[μ]
        fun ω => ∫ t : ℝ, S.indicator (g ∘ Y) (ω, t) := by
      filter_upwards [he] with ω hω
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      change (∫ t, (Ioo 0 (τ ω)).indicator _ t) = _
      rw [hω]
      simp [S, regionBetween, Set.indicator, Y]
    refine ⟨hind.integral_prod_left.congr heq.symm, ?_⟩
    rw [integral_congr_ae heq, ← integral_prod _ hind, integral_indicator hs,
      integral_map hy.aemeasurable hg.aestronglyMeasurable]
    rfl

private noncomputable def occupationWeight (σ x : ℝ) :=
  x * (1 - x) * (kimuraSlope σ * exp (-2 * σ * x))

private noncomputable def weightedKernel (σ p x : ℝ) :=
  2 * kimuraFixation σ (min p x) * (1 - kimuraFixation σ (max p x))

private theorem weight_pos (σ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < occupationWeight σ x :=
  mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (mul_pos (kimuraSlope_pos σ) (exp_pos _))

private theorem kernel_continuous (σ p : ℝ) : Continuous (weightedKernel σ p) := by
  unfold weightedKernel
  have := continuous_kimuraFixation σ
  fun_prop

-- Cancelling the denominator in the Green kernel removes both endpoint singularities.
private theorem weighted_test (σ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ q ∈ Icc (0 : ℝ) 1, u q = ∫ x in (0 : ℝ)..1, weightedKernel σ q x * h x) ∧
      ∀ q, generator σ u q = -(occupationWeight σ q * h q) := by
  let z := kimuraFixation σ
  let c := fun x => kimuraSlope σ * exp (-2 * σ * x)
  let a := fun x => 2 * z x * h x
  let b := fun x => 2 * (1 - z x) * h x
  let A := fun q => ∫ x in (0 : ℝ)..q, a x
  let B := fun q => ∫ x in q..(1 : ℝ), b x
  let u := fun q => (1 - z q) * A q + z q * B q
  have hz : Continuous z := continuous_kimuraFixation σ
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hA (q : ℝ) : HasDerivAt A (a q) q :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hB (q : ℝ) : HasDerivAt B (-b q) q :=
    intervalIntegral.integral_hasDerivAt_left (hb.intervalIntegrable _ _)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hd (q : ℝ) : HasDerivAt u (c q * (B q - A q)) q := by
    have hq : HasDerivAt z (c q) q := hasDerivAt_kimuraFixation σ q
    convert (((hq.const_sub 1).mul (hA q)).add (hq.mul (hB q))) using 1
    dsimp only [a, b]
    ring
  have hder : deriv u = fun q => c q * (B q - A q) := funext fun q => (hd q).deriv
  refine ⟨u, ?_, by simp [u, A, z], by simp [u, B, z], ?_, ?_⟩
  · have hAc : ContDiff ℝ 1 A := contDiff_one_iff_deriv.mpr
      ⟨fun q => (hA q).differentiableAt, by rwa [show deriv A = a from
        funext fun q => (hA q).deriv]⟩
    have hBc : ContDiff ℝ 1 B := contDiff_one_iff_deriv.mpr
      ⟨fun q => (hB q).differentiableAt, by
        rw [show deriv B = -b from funext fun q => (hB q).deriv]
        exact hb.neg⟩
    refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun q => (hd q).differentiableAt, by simp, ?_⟩
    rw [hder]
    exact (by unfold c; fun_prop : ContDiff ℝ 1 c).mul (hBc.sub hAc)
  · intro q hq
    have hi : Continuous (fun x => weightedKernel σ q x * h x) := (kernel_continuous σ q).mul hh
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable 0 q) (hi.intervalIntegrable q 1)]
    unfold u
    congr 1
    · unfold A
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le hq.1 fun x hx => ?_
      dsimp only [weightedKernel, a, z]
      rw [min_eq_right hx.2.le, max_eq_left hx.2.le]
      ring
    · unfold B
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le hq.2 fun x hx => ?_
      dsimp only [weightedKernel, b, z]
      rw [min_eq_left hx.1.le, max_eq_right hx.1.le]
      ring
  · intro q
    have hc : HasDerivAt c (kimuraSlope σ * (exp (-2 * σ * q) * (-2 * σ))) q :=
      (hasDerivAt_exp_mul (-2 * σ) q).const_mul _
    have hd2 := (hc.mul ((hB q).sub (hA q))).deriv
    simp only [Pi.mul_def, Pi.sub_def] at hd2
    rw [generator, hder, hd2]
    dsimp only [a, b, c, occupationWeight]
    ring

-- Dynkin's identity passes to absorption because the generator vanishes at both endpoints.
private theorem stopped_generator (hX : IsWrightFisherSolution σ ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    (∫ ω, (∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ),
      generator σ u (X t.toNNReal ω)) ∂μ) = -u p := by
  let τ := fun ω => (absorptionTime X ω : ℝ)
  let I := fun ω b => ∫ t in (0 : ℝ)..b, generator σ u (X t.toNNReal ω)
  have hτ : Integrable τ μ := (integral_absorptionTime_selection hX h0).1
  have habs : ∀ᵐ ω ∂μ, ∀ t ≥ absorptionTime X ω, X t ω = 0 ∨ X t ω = 1 := by
    filter_upwards [ae_exists_absorbed hX, hX.ae_stay_zero, hX.ae_stay_one]
      with ω ⟨t, ht⟩ hz ho
    have hc : IsClosed {s | X s ω = 0 ∨ X s ω = 1} :=
      (isClosed_eq (hX.2.1 ω) continuous_const).union (isClosed_eq (hX.2.1 ω) continuous_const)
    have hn : {s | X s ω = 0 ∨ X s ω = 1}.Nonempty :=
      ⟨t, ht.imp (· t le_rfl) (· t le_rfl)⟩
    intro s hs
    exact Or.imp (hz _ s hs) (ho _ s hs) (hc.csInf_mem hn (OrderBot.bddBelow _))
  have htail : ∀ᵐ ω ∂μ, ∀ b ≥ τ ω, I ω b = I ω (τ ω) := by
    filter_upwards [habs] with ω hω b hb
    have hc : Continuous fun t : ℝ => generator σ u (X t.toNNReal ω) :=
      (continuous_generator σ hu).comp ((hX.2.1 ω).comp continuous_real_toNNReal)
    unfold I
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (τ ω)) (hc.intervalIntegrable (τ ω) b)]
    refine add_eq_left.mpr ?_
    rw [intervalIntegral.integral_congr_Ioo_of_le hb (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro t ht
    have hs : absorptionTime X ω ≤ t.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg _).trans ht.1.le)]
      exact ht.1.le
    rcases hω _ hs with h | h <;> simp [h, generator]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_generator σ hu).continuousOn (s := Icc (0 : ℝ) 1))
  have hi : Tendsto (fun n : ℕ => ∫ ω, I ω ((n : ℝ≥0) : ℝ) ∂μ) atTop
      (𝓝 (∫ ω, I ω (τ ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |C| * τ ω)
      (fun n => (hX.integral_generator hu n).1.aestronglyMeasurable)
      (hτ.const_mul _) (fun n => ?_) ?_
    · filter_upwards [htail] with ω hω
      have hbound (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ τ ω) : ‖I ω b‖ ≤ |C| * τ ω := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C|)
          fun t _ => (hC _ (hX.1 _ ω)).trans (le_abs_self _)).trans ?_
        rw [sub_zero, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left hb' (abs_nonneg C)
      rcases le_total ((n : ℝ≥0) : ℝ) (τ ω) with h | h
      · exact hbound _ (NNReal.coe_nonneg _) h
      · rw [hω _ h]
        exact hbound _ (NNReal.coe_nonneg _) le_rfl
    · filter_upwards [htail] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ ω))]
        with n hn
      exact (hω _ (by simpa only [NNReal.coe_natCast] using hn)).symm
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have ht : Tendsto (fun n : ℕ => ∫ ω, u (X n ω) ∂μ) atTop (𝓝 0) := by
    have lim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => u (X n ω)) atTop (𝓝 0) := by
      filter_upwards [habs] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (absorptionTime X ω))] with n hn
      rcases hω _ hn with h | h <;> simp [h, hu0, hu1]
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => D)
      (F := fun n : ℕ => fun ω => u (X n ω)) (f := fun _ => 0)
      (fun n => (hu.continuous.measurable.comp
        ((hX.2.2.1 n).mono (ℱ.le n)).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => hD _ (hX.1 n ω)) lim
  have hp : ∫ ω, u (X 0 ω) ∂μ = u p := by
    rw [integral_congr_ae (h0.mono fun _ h => congrArg u h)]
    simp
  apply tendsto_nhds_unique hi
  rw [← zero_sub, ← hp]
  exact (ht.sub_const _).congr fun n => (hX.integral_generator hu n).2.symm

private theorem integrate_density {ν : Measure ℝ} {a : ℝ → ℝ} (ha : Continuous a)
    (hn : ∀ᵐ x ∂ν, 0 ≤ a x) (g : ℝ → ℝ) :
    let ρ := ν.withDensity (fun x => ENNReal.ofReal (a x))
    (∫ x, g x ∂ρ) = (∫ x, a x * g x ∂ν) ∧
      (Integrable g ρ ↔ Integrable (fun x => a x * g x) ν) := by
  have he : (fun x => (ENNReal.ofReal (a x)).toReal • g x) =ᵐ[ν] fun x => a x * g x := by
    filter_upwards [hn] with x hx
    simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul ha.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integrable_withDensity_iff_integrable_smul' ha.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨integral_congr_ae he, integrable_congr he⟩

-- Equality of the weighted measures allows a possibly unbounded quotient as the final test.
private theorem remove_weight {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hw : ∀ h : ℝ → ℝ, Continuous h →
      (∫ x, occupationWeight σ x * h x ∂ν) = ∫ x in (0 : ℝ)..1, weightedKernel σ p x * h x)
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    IntervalIntegrable (fun x => selectionGreen σ p x * g x) volume 0 1 ∧
      (∫ x, g x ∂ν) = ∫ x in (0 : ℝ)..1, selectionGreen σ p x * g x := by
  let m : Measure ℝ := volume.restrict (Ioo 0 1)
  have hm : ∀ᵐ x ∂m, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hc : Continuous (occupationWeight σ) := by unfold occupationWeight; fun_prop
  have hk := kernel_continuous σ p
  have hpos : ∀ᵐ x ∂ν, 0 ≤ occupationWeight σ x := hν.mono fun x hx => (weight_pos σ hx).le
  have hkp : ∀ᵐ x ∂m, 0 ≤ weightedKernel σ p x := by
    filter_upwards [hm] with x hx
    exact mul_nonneg (mul_nonneg zero_le_two (kimuraFixation_nonneg σ (le_min hp.1 hx.1.le)))
      (sub_nonneg.mpr (kimuraFixation_le_one σ (max_le hp.2 hx.2.le)))
  have hi : Integrable (occupationWeight σ) ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc (0 : ℝ) 1))
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (hν.mono fun x hx => hC x (Ioo_subset_Icc_self hx))
  have hj : Integrable (weightedKernel σ p) m :=
    hk.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have heq : ν.withDensity (fun x => ENNReal.ofReal (occupationWeight σ x)) =
      m.withDensity (fun x => ENNReal.ofReal (weightedKernel σ p x)) := by
    have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    have := isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro h
    rw [(integrate_density hc hpos h).1, (integrate_density hk hkp h).1, hw h h.continuous,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let f := fun x => g x / occupationWeight σ x
  have hr := integrate_density hc hpos f
  rw [heq] at hr
  have hl := integrate_density hk hkp f
  have hcanc : g =ᵐ[ν] fun x => occupationWeight σ x * f x := by
    filter_upwards [hν] with x hx
    exact (mul_div_cancel₀ (g x) (weight_pos σ hx).ne').symm
  have hker : (fun x => weightedKernel σ p x * f x) =ᵐ[m]
      fun x => selectionGreen σ p x * g x := by
    exact ae_of_all m fun x => by
      change weightedKernel σ p x * (g x / occupationWeight σ x) =
        weightedKernel σ p x / occupationWeight σ x * g x
      rw [← mul_div_assoc, div_mul_eq_mul_div]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hl.2.mp (hr.2.mpr (hg.congr hcanc))).congr hker
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hcanc, ← hr.1, hl.1]
    exact integral_congr_ae hker

/-- For a Wright–Fisher martingale-problem solution with selection `σ` under a probability
measure, started almost surely at `p`, every bounded Borel function on `[0,1]` has an integrable
time integral up to absorption. Its expectation is the integral against `selectionGreen σ p`
in units of `2N` generations. The density times the test is interval integrable. The starting
point belongs to `[0,1]` and either endpoint gives zero on both sides. Projection extends the
test to the real line for the density integral.

Source: [R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed.
(§7.6, Theorem 7.12, §7.7, Theorem 7.16, (7.34), §7.8, Example 7.26, (7.48),
and Example 7.23, (7.43), §7.2, (7.5)–(7.6), p. 256)][durrett2008dna] (not read; unverified) -/
theorem integral_occupationTime_selection (hX : IsWrightFisherSolution σ ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) {g : Icc (0 : ℝ) 1 → ℝ} (hg : Measurable g)
    (hbound : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    let G := fun x => g (projIcc 0 1 zero_le_one x)
    let I := fun ω => ∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ),
      g ⟨X t.toNNReal ω, hX.1 _ _⟩
    p ∈ Icc (0 : ℝ) 1 ∧ Integrable I μ ∧
      IntervalIntegrable (fun x => selectionGreen σ p x * G x) volume 0 1 ∧
      (∫ ω, I ω ∂μ) = (∫ x in (0 : ℝ)..1, selectionGreen σ p x * G x) ∧
      (p = 0 ∨ p = 1 → (∫ x in (0 : ℝ)..1, selectionGreen σ p x * G x) = 0) := by
  intro G I
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ω, hω⟩ := h0.exists
    exact hω ▸ hX.1 0 ω
  obtain ⟨ν, hfin, hν, hocc⟩ := occupation_measure hX h0
  have hw (h : ℝ → ℝ) (hh : Continuous h) :
      (∫ x, occupationWeight σ x * h x ∂ν) = ∫ x in (0 : ℝ)..1, weightedKernel σ p x * h x := by
    obtain ⟨u, hu, hu0, hu1, heq, hgen⟩ := weighted_test σ hh
    have hc : Continuous (fun x => occupationWeight σ x * h x) := by
      unfold occupationWeight
      fun_prop
    have hs := stopped_generator hX h0 hu hu0 hu1
    simp only [hgen, intervalIntegral.integral_neg, integral_neg, neg_inj] at hs
    rw [← (hocc _ hc.measurable (isCompact_Icc.exists_bound_of_continuousOn
      hc.continuousOn)).2, hs, heq p hp]
  obtain ⟨C, hC⟩ := hbound
  have hm : Measurable G := hg.comp continuous_projIcc.measurable
  have hG : Integrable G ν :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  obtain ⟨hi, he⟩ := hocc G hm ⟨C, fun x _ => hC _⟩
  have hI : I = fun ω => ∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ), G (X t.toNNReal ω) := by
    simp only [I, G, projIcc_of_mem zero_le_one (hX.1 _ _)]
  obtain ⟨hk, heq⟩ := remove_weight hν hp hw hG
  rw [hI]
  refine ⟨hp, hi, hk, he.trans heq, ?_⟩
  rintro (rfl | rfl)
  · exact integral_selectionGreen_left σ G
  · exact integral_selectionGreen_right σ G

end MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
