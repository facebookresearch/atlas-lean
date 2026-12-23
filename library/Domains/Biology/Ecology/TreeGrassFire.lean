/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.TreeGrassFire.Process
import MathlibExt.Probability.Process.JumpFlow.Construction
import MathlibExt.Probability.Process.JumpFlow.Densities
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Tree–grass biomass under random fires: the process, its densities and its grass-free states

For the piecewise-deterministic model of `Domains.Biology.Ecology.TreeGrassFire.Model`, this module
proves `Params.tree_grass_fire`:

1. The process `ξ(t) = (w(t), g(t))` exists for every initial state in `[0,1]^2` and for every
   initial density on `(0,1]^2`: between fires it follows the competition flow, at fires it jumps by
   `S`, and each waiting time has the survival function of the model conditionally on the full
   pre-fire history (initial state, fire times and post-fire positions), depending only on the
   current position. It induces a stochastic semigroup `{P(t)}` on `L^1` of `(0,1]^2` with
   two-dimensional Lebesgue measure, and for an initial probability density `f` the density
   `p(t,·) = P(t)f` solves the Fokker–Planck equation (7) in the weak (integral) sense against `C^1`
   compactly supported test functions vanishing outside `(0,1)^2`.
2. If `g(0) = 0` then `g(t) = 0` for all `t ≥ 0` and no fire ever occurs, with `w(t) → 1` when also
   `w(0) > 0`, so the point masses `δ_{(1,0)}` and `δ_{(0,0)}` are invariant measures; if `w(0) = 0`
   and `g(0) > 0` then `w(t) = 0` and `g(t) > 0` for all `t ≥ 0`.

The growth rates are taken positive, as in the source. The Fokker–Planck equation is stated in the
semigroup (mild/weak) sense of the source's Section 3, which holds for every `L^1` density.

## Main definitions

* `Params.savannaSemigroup`: the semigroup of the savanna model on integrable densities.

## Main results

* `Params.exists_isSavannaPDMP`: every initial law on `[0,1]^2` admits a process of the model.
* `Params.map_eq_withDensity_savannaSemigroup`: the law at time `t` for an initial density.
* `Params.tree_grass_fire`: the statement above.

Sources: Paweł Klimasara, Marta Tyran-Kamińska, "A model for random fire induced
tree-grass coexistence in savannas", Mathematica Applicanda 46 (2018),
doi:10.14708/ma.v46i1.6382; arXiv:1806.03533, doi:10.48550/arXiv.1806.03533, Section 2
(model, equation (7), Theorem 1 and Remark 1) and Section 3 (the stochastic semigroup,
conditions (K), (WI), (WT) and the proof of Theorem 1).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TreeGrassFireWanted

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

instance instIsFiniteMeasureDensityMeasure : IsFiniteMeasure densityMeasure := by
  refine ⟨?_⟩
  rw [densityMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, densitySpace,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

namespace Params

variable (p : Params)

/-! ### Existence of the process -/

/-- **Existence of the savanna process.** Every probability measure carried by the state square
`[0,1]^2` is the initial law of a process of the savanna model with the competition flow
`savannaFlow`. -/
theorem exists_isSavannaPDMP (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀]
    (hμ₀ : ∀ᵐ z ∂μ₀, z ∈ stateSpace) :
    ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
      p.IsSavannaPDMP P ξ fire p.savannaFlow μ₀ := by
  obtain ⟨Ω, mΩ, P, 𝓕, ξ, fire, hP, hR, hmono, hinit, hlaw, hmem⟩ :=
    p.jumpFlow.exists_isRealization μ₀ (S := stateSpace)
      (fun z hz t ht => p.savannaFlow_mem ht hz) (fun z hz => p.jump_mem_stateSpace hz) hμ₀
  exact ⟨Ω, mΩ, P, hP, ξ, fire, p.isSavannaPDMP_of_isRealization hR hmono hinit hlaw hmem⟩

private lemma isProbabilityMeasure_of_isDensity {f : Lp ℝ 1 densityMeasure}
    (hf : IsDensity densityMeasure f) :
    IsProbabilityMeasure (densityMeasure.withDensity fun z => ENNReal.ofReal (f z)) := by
  have h1 : ∫ z, f z ∂densityMeasure = 1 := by
    rw [← hf.2, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hf.1] with z hz
    exact (Real.norm_of_nonneg hz).symm
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn f) hf.1, h1, ENNReal.ofReal_one]

/-! ### The semigroup on densities -/

private lemma nonsingular_jumpFlow : p.jumpFlow.Nonsingular densityMeasure :=
  ⟨fun _ ht => p.quasiMeasurePreserving_savannaFlow ht, p.quasiMeasurePreserving_jump⟩

/-- **Semigroup of the savanna model on densities.** The linear map at time `t` on the integrable
functions on `(0,1]^2` that maps an initial density to the density at time `t`. -/
@[no_expose] noncomputable def savannaSemigroup (t : ℝ≥0) :
    Lp ℝ 1 densityMeasure →ₗ[ℝ] Lp ℝ 1 densityMeasure :=
  JumpFlow.semigroup p.nonsingular_jumpFlow t

private theorem isStochasticSemigroup_savannaSemigroup :
    IsStochasticSemigroup densityMeasure p.savannaSemigroup := by
  refine ⟨fun t f hf => ⟨JumpFlow.semigroup_nonneg p.nonsingular_jumpFlow t hf.1,
    (JumpFlow.norm_semigroup_of_nonneg p.nonsingular_jumpFlow t hf.1).trans hf.2⟩,
    JumpFlow.semigroup_zero p.nonsingular_jumpFlow,
    JumpFlow.semigroup_add p.nonsingular_jumpFlow, fun f => ?_⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨Ψ, Θ, hΨ, hΘ, hac, hinv, hflow⟩ := p.exists_translation_coordinates
  exact JumpFlow.continuous_semigroup p.nonsingular_jumpFlow volume hΨ hΘ _ hac hinv hflow f

private theorem isWeakFokkerPlanckSolution_savannaSemigroup (f : Lp ℝ 1 densityMeasure) :
    p.IsWeakFokkerPlanckSolution p.savannaSemigroup f := by
  intro φ hφ t
  have hφc : Continuous φ := hφ.1.continuous
  have hgrad : Continuous fun z => fderiv ℝ φ z (p.field z) :=
    (hφ.1.continuous_fderiv one_ne_zero).clm_apply (by unfold field; fun_prop)
  have hcompact : IsCompact stateSpace := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hφ.2.1.exists_bound_of_continuous hφc
  obtain ⟨M₂, hM₂⟩ := hcompact.exists_bound_of_continuousOn hgrad.continuousOn
  -- the derivative of `φ` along the flow, which vanishes outside the state square
  have hD : ∀ z, |stateSpace.indicator (fun z => fderiv ℝ φ z (p.field z)) z| ≤ max M₁ M₂ :=
    fun z => by
      by_cases hz : z ∈ stateSpace
      · rw [indicator_of_mem hz]
        exact (hM₂ z hz).trans (le_max_right _ _)
      · rw [indicator_of_notMem hz, abs_zero]
        exact ((norm_nonneg _).trans (hM₁ z)).trans (le_max_left _ _)
  have hout : ∀ z ∉ stateSpace, (fun s => φ (p.jumpFlow.flow s z)) = fun _ => φ z := fun z hz =>
    funext fun s => congrArg φ (p.savannaFlow_of_notMem s hz)
  have h := JumpFlow.integral_mul_semigroup_sub p.nonsingular_jumpFlow f (φ := φ)
    (D := stateSpace.indicator fun z => fderiv ℝ φ z (p.field z)) hφc.measurable
    (hgrad.measurable.indicator measurableSet_stateSpace)
    (fun z => (hM₁ z).trans (le_max_left M₁ M₂)) hD (fun z => ?_) (fun z t ht => ?_) t
  · refine h.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ => integral_congr_ae ?_)
    filter_upwards [ae_densityMeasure_mem_stateSpace] with z hz
    have h1 : p.jumpFlow.rate z = p.lam z := p.intensity_of_mem hz
    rw [indicator_of_mem hz, h1]
    rfl
  · by_cases hz : z ∈ stateSpace
    · exact hφc.comp_continuousOn (p.continuousOn_savannaFlow hz)
    · rw [hout z hz]
      exact continuousOn_const
  · by_cases hz : z ∈ stateSpace
    · have h1 : p.jumpFlow.flow t z ∈ stateSpace := p.savannaFlow_mem ht.le hz
      rw [indicator_of_mem h1]
      exact ((hφ.1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (p.isFlow_savannaFlow.2.2.1 z hz t ht.le)
    · have h1 : p.jumpFlow.flow t z = z := p.savannaFlow_of_notMem t hz
      rw [hout z hz, h1, indicator_of_notMem hz]
      exact hasDerivAt_const _ _

/-- **Law of the savanna process for an initial density.** For a process of the savanna model whose
initial law has the probability density `f` on `(0,1]^2`, the law at time `t` has the density given
by the semigroup of the model applied to `f`. -/
theorem map_eq_withDensity_savannaSemigroup {f : Lp ℝ 1 densityMeasure}
    (hf : IsDensity densityMeasure f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℝ≥0 → Ω → ℝ × ℝ} {fire : ℕ → Ω → ℝ≥0∞}
    (h : p.IsSavannaPDMP P ξ fire p.savannaFlow
      (densityMeasure.withDensity fun z => ENNReal.ofReal (f z))) (t : ℝ≥0) :
    P.map (ξ t) =
      densityMeasure.withDensity fun z => ENNReal.ofReal (p.savannaSemigroup t f z) := by
  rw [(p.isRealization_of_isSavannaPDMP h).map_eval_eq t, h.2.2.2.2.1]
  exact JumpFlow.kernelAt_comp_withDensity p.nonsingular_jumpFlow t hf.1

/-! ### Grass-free and tree-free initial states -/

private lemma ae_init_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℝ≥0 → Ω → ℝ × ℝ} {fire : ℕ → Ω → ℝ≥0∞} {z : ℝ × ℝ}
    (h : p.IsSavannaPDMP P ξ fire p.savannaFlow (Measure.dirac z)) : ∀ᵐ ω ∂P, ξ 0 ω = z := by
  have h1 : ∀ᵐ x ∂(P.map (ξ 0)), x = z := by
    rw [h.2.2.2.2.1]
    exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
  exact ae_of_ae_map (h.2.1 0) h1

private lemma savannaFlow_grassFree (t : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    p.savannaFlow t (w, 0) = (p.tree t w, 0) := by
  rw [p.savannaFlow_of_mem t ⟨hw, by simp⟩]
  simp [grass]

private lemma hazard_grassFree {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) :
    p.jumpFlow.hazard (w, 0) t = 0 := by
  rw [p.hazard_jumpFlow ⟨hw, by simp⟩]
  have h1 : ∀ s, p.lam (p.savannaFlow s (w, 0)) = 0 := fun s => by
    rw [p.savannaFlow_grassFree s hw]
    exact p.lam_zero _ (p.tree_mem s hw).1 (p.tree_mem s hw).2
  simp [h1]

private lemma ae_eq_grassFree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℝ≥0 → Ω → ℝ × ℝ} {fire : ℕ → Ω → ℝ≥0∞} {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1)
    (h : p.IsSavannaPDMP P ξ fire p.savannaFlow (Measure.dirac (w, 0))) :
    (∀ᵐ ω ∂P, ∀ n, 1 ≤ n → fire n ω = ∞) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω = (p.tree t w, 0) := by
  have hR := p.isRealization_of_isSavannaPDMP h
  have hinit := p.ae_init_eq h
  have hhaz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, p.jumpFlow.hazard (ξ 0 ω) t = 0 :=
    hinit.mono fun ω hω t => by rw [hω]; exact p.hazard_grassFree hw t
  refine ⟨hR.ae_time_eq_top hhaz, ?_⟩
  filter_upwards [hR.ae_eq_flow hhaz, hinit] with ω h1 h2 t
  rw [h1 t, h2]
  exact p.savannaFlow_grassFree t hw

private lemma map_eq_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℝ≥0 → Ω → ℝ × ℝ} {fire : ℕ → Ω → ℝ≥0∞} {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (hfix : ∀ t, p.tree t w = w)
    (h : p.IsSavannaPDMP P ξ fire p.savannaFlow (Measure.dirac (w, 0))) (t : ℝ≥0) :
    P.map (ξ t) = Measure.dirac (w, 0) := by
  have h1 : ξ t =ᵐ[P] fun _ => (w, 0) :=
    (p.ae_eq_grassFree hw h).2.mono fun ω hω => by rw [hω t, hfix]
  rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]

private lemma tendsto_tree {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun t => p.tree t w) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => p.treeDen t w) atTop atTop := by
    unfold treeDen
    exact tendsto_atTop_add_const_left _ _ ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop p.rw_pos)).const_mul_atTop hw0)
  have h2 : Tendsto (fun t => 1 - (1 - w) / p.treeDen t w) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds.div_atTop h1).const_sub 1
  rw [sub_zero] at h2
  refine h2.congr fun t => ?_
  rw [← p.one_sub_tree t ⟨hw0.le, hw1⟩, sub_sub_cancel]

/-- **Tree–grass biomass under random fires.** Let the growth rates be `r_w, r_g > 0`, let the
fire intensity `λ` be bounded, continuous and nonnegative on `[0,1]^2` with `λ(w,0) = 0` and
`λ(w,g) > 0` for `g > 0`, and let `M_w, M_g ∈ (0,1)`. The process `ξ(t) = (w(t), g(t))` is a
piecewise-deterministic Markov process with state space `[0,1]^2`; it induces a
stochastic semigroup `{P(t)}` on `L^1((0,1]^2)`, and for an initial probability density
`f` the density `p(t,·) = P(t)f` solves the Fokker–Planck equation in the weak (integral)
sense. If `g(0) = 0` then `g(t) = 0` for all `t ≥ 0` and no fire ever occurs, with
`w(t) → 1` when also `w(0) > 0`, so `δ_{(1,0)}` and `δ_{(0,0)}` are invariant measures; if
`w(0) = 0` and `g(0) > 0` then `w(t) = 0` and `g(t) > 0` for all `t ≥ 0`.

Source: Klimasara and Tyran-Kamińska (2018), Section 2 (model, equation (7)) and
Remark 1, with the stochastic semigroup from the proof of Theorem 1 in Section 3. -/
theorem tree_grass_fire :
    ∃ π : ℝ → ℝ × ℝ → ℝ × ℝ, p.IsFlow π ∧
    (∀ z₀ ∈ stateSpace, ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
      p.IsSavannaPDMP P ξ fire π (Measure.dirac z₀))
    ∧ (∀ f : Lp ℝ 1 densityMeasure, IsDensity densityMeasure f →
      ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
      p.IsSavannaPDMP P ξ fire π
        (densityMeasure.withDensity fun z => ENNReal.ofReal (⇑f z)))
    ∧ (∃ Pops : ℝ≥0 → (Lp ℝ 1 densityMeasure →ₗ[ℝ] Lp ℝ 1 densityMeasure),
      IsStochasticSemigroup densityMeasure Pops ∧
      (∀ f : Lp ℝ 1 densityMeasure, IsDensity densityMeasure f →
        p.IsWeakFokkerPlanckSolution Pops f) ∧
      ∀ f : Lp ℝ 1 densityMeasure, IsDensity densityMeasure f →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
          p.IsSavannaPDMP P ξ fire π
            (densityMeasure.withDensity fun z => ENNReal.ofReal (⇑f z)) →
          ∀ t : ℝ≥0, Measure.map (ξ t) P =
            densityMeasure.withDensity fun z => ENNReal.ofReal (⇑(Pops t f) z))
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞) (w₀ : ℝ),
        0 ≤ w₀ → w₀ ≤ 1 →
        p.IsSavannaPDMP P ξ fire π (Measure.dirac (w₀, 0)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ξ t ω).2 = 0)
        ∧ (∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → fire n ω = ∞)
        ∧ (0 < w₀ → ∀ᵐ ω ∂P,
          Tendsto (fun t : ℝ≥0 => (ξ t ω).1) atTop (𝓝 1)))
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
        p.IsSavannaPDMP P ξ fire π (Measure.dirac (1, 0)) →
        ∀ t : ℝ≥0, Measure.map (ξ t) P = Measure.dirac (1, 0))
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞),
        p.IsSavannaPDMP P ξ fire π (Measure.dirac (0, 0)) →
        ∀ t : ℝ≥0, Measure.map (ξ t) P = Measure.dirac (0, 0))
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℝ≥0 → Ω → ℝ × ℝ) (fire : ℕ → Ω → ℝ≥0∞) (g₀ : ℝ),
        0 < g₀ → g₀ ≤ 1 →
        p.IsSavannaPDMP P ξ fire π (Measure.dirac (0, g₀)) →
        ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (ξ t ω).1 = 0) ∧ ∀ t : ℝ≥0, 0 < (ξ t ω).2) := by
  refine ⟨p.savannaFlow, p.isFlow_savannaFlow, fun z₀ hz₀ => ?_, fun f hf => ?_,
    ⟨p.savannaSemigroup, p.isStochasticSemigroup_savannaSemigroup,
      fun f _ => p.isWeakFokkerPlanckSolution_savannaSemigroup f,
      fun f hf Ω _ P _ ξ fire h t => p.map_eq_withDensity_savannaSemigroup hf h t⟩,
    fun P _ ξ fire w₀ hw0 hw1 h => ?_, fun P _ ξ fire h t => ?_, fun P _ ξ fire h t => ?_,
    fun P _ ξ fire g₀ hg0 hg1 h => ?_⟩
  · exact p.exists_isSavannaPDMP _ ((ae_dirac_iff measurableSet_stateSpace).2 hz₀)
  · have := isProbabilityMeasure_of_isDensity hf
    exact p.exists_isSavannaPDMP _ ((withDensity_absolutelyContinuous densityMeasure _).ae_le
      ae_densityMeasure_mem_stateSpace)
  · obtain ⟨hfire, hpath⟩ := p.ae_eq_grassFree ⟨hw0, hw1⟩ h
    refine ⟨hpath.mono fun ω hω t => by rw [hω t], hfire, fun hpos => ?_⟩
    filter_upwards [hpath] with ω hω
    simp only [hω]
    exact (p.tendsto_tree hpos hw1).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  · exact p.map_eq_dirac (by simp) (fun t => by simp [tree, treeDen]) h t
  · exact p.map_eq_dirac (by simp) (fun t => by simp [tree]) h t
  · have h1 : ∀ᵐ ω ∂P, ∀ t, ξ t ω ∈ {z : ℝ × ℝ | z ∈ stateSpace ∧ z.1 = 0 ∧ 0 < z.2} := by
      refine (p.isRealization_of_isSavannaPDMP h).ae_mem_of_invariant (fun z hz t ht => ?_)
        (fun z hz => ?_) ?_
      · refine ⟨p.savannaFlow_mem ht hz.1, ?_⟩
        change (p.savannaFlow t z).1 = 0 ∧ 0 < (p.savannaFlow t z).2
        rw [p.savannaFlow_of_mem t hz.1]
        exact ⟨by simp [tree, hz.2.1], p.grass_pos ht hz.1.1 hz.2.2⟩
      · refine ⟨p.jump_mem_stateSpace hz.1, ?_, mul_pos (by linarith [p.Mg_mem.2]) hz.2.2⟩
        change (1 - p.Mw) * z.1 = 0
        rw [hz.2.1, mul_zero]
      · filter_upwards [p.ae_init_eq h] with ω hω
        rw [hω]
        exact ⟨⟨by simp, hg0.le, hg1⟩, rfl, hg0⟩
    filter_upwards [h1] with ω hω
    exact ⟨fun t => (hω t).2.1, fun t => (hω t).2.2⟩

end Params

end WantedExt.Biology.Ecology.TreeGrassFireWanted
