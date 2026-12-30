/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Initial

/-!
# Identifying the limiting expectation equations

For each C² test in a scaling regime the active generator is uniformly bounded for large
capacities. Its error relative to the limiting generator applied to the localized process is
small off a set of vanishing probability at each nonnegative time. For a finite observation
limit in the unit interval along capacities tending to infinity, pass to limits in the
expectations and use dominated convergence for time integration.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable {ι : Type} [Finite ι] {R : Regime} {φ : ℝ → ℝ}
  {G : (ι → ℝ) → ℝ} {r : ι → ℝ≥0}

/-- For any regime and `C²` test there exists a common bound `B ≥ 0` on the norm of the
limiting generator on `[0, 1]` and, for all sufficiently large capacities, on the norm of
the active generator at every time on every input. -/
lemma active_bound (R : Regime) (hf : ContDiff ℝ 2 φ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖R.generator φ x‖ ≤ B) ∧
      ∀ᶠ K in atTop, ∀ u ω, ‖R.active K φ u ω‖ ≤ B := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (R.continuous_generator hf).continuousOn
  have hC := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C + 1, by positivity, fun x hx => (hc x hx).trans (by simp), ?_⟩
  filter_upwards [R.eventually_discreteGenerator hf R.radius_le R.radius_limit zero_lt_one]
    with K hk
  intro u ω
  unfold active activeValue
  split
  next h =>
    have he := hk _ h.2
    rw [← Real.norm_eq_abs] at he
    exact (norm_le_insert' _ _).trans (add_le_add (hc _ (fraction_mem _)) he)
  next => rw [norm_zero]; positivity

private lemma active_approx (R : Regime) (hf : ContDiff ℝ 2 φ) {δ : ℝ} (hd : 0 < δ)
    {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ K in atTop, ∀ᵐ ω ∂R.inputs K, ω ∉ R.stoppedBy K u →
      ‖R.active K φ u ω - R.generator φ (R.localized K u ω)‖ ≤ δ := by
  filter_upwards [R.eventually_discreteGenerator hf R.radius_le R.radius_limit hd,
    eventually_gt_atTop 0] with K hk hK
  filter_upwards [ae_positive_clocks (R.rates K) (R.ν K)] with ω hω
  intro he
  obtain ⟨ha, hb, hc⟩ := R.before_stop hK hω he hu le_rfl
  rw [ha, hb, Real.norm_eq_abs]
  exact hk _ hc

private lemma weighted_error (R : Regime) (hf : ContDiff ℝ 2 φ) {u : ℝ} (hu : 0 ≤ u)
    {H : ℕ → Sample (ℕ × ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ K, Measurable (H K))
    (hh : ∀ K ω, ‖H K ω‖ ≤ C) :
    Tendsto (fun K => (∫ ω, H K ω * R.active K φ u ω ∂R.inputs K) -
      ∫ ω, H K ω * R.generator φ (R.localized K u ω) ∂R.inputs K) atTop (𝓝 0) := by
  obtain ⟨B, hb, hB, hB'⟩ := R.active_bound hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (C + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : Tendsto (fun K => (R.inputs K).real (R.stoppedBy K u) * (C * (B + B)))
      atTop (𝓝 0) := by simpa using (R.tendsto_stoppedBy u).mul_const (C * (B + B))
  filter_upwards [hB', R.active_approx hf hd hu, hl.eventually (gt_mem_nhds (half_pos hε))]
    with K hk ha he
  have hi {Y : Sample (ℕ × ℕ) → ℝ} (hy : Measurable Y) (hy' : ∀ ω, ‖Y ω‖ ≤ B) :
      Integrable (fun ω => H K ω * Y ω) (R.inputs K) :=
    Integrable.of_bound ((hm K).mul hy).aestronglyMeasurable (C * B) (.of_forall fun ω => by
      rw [norm_mul]; exact mul_le_mul (hh _ _) (hy' ω) (norm_nonneg _) hC)
  have hi₁ := hi (R.measurable_active K φ).of_uncurry_left (hk u)
  have hi₂ := hi (Y := fun ω => R.generator φ (R.localized K u ω))
    ((R.continuous_generator hf).measurable.comp (R.measurable_localized K u))
    (fun ω => hB _ (R.localized_mem K u ω))
  rw [dist_zero_right, ← integral_sub hi₁ hi₂]
  have hA := R.measurableSet_stoppedBy K u
  have hj := (integrable_const (μ := R.inputs K) (C * (B + B))).indicator hA
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((integrable_const (C * δ)).add hj) ?_) ?_
  · filter_upwards [ha] with ω hω
    simp only [Pi.add_apply, ← mul_sub, norm_mul]
    by_cases h : ω ∈ R.stoppedBy K u
    · rw [Set.indicator_of_mem h]
      exact (mul_le_mul (hh K ω) ((norm_sub_le _ _).trans (add_le_add (hk _ _)
        (hB _ (R.localized_mem ..)))) (norm_nonneg _) hC).trans
        (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem h, add_zero]
    exact mul_le_mul (hh K ω) (hω h) (norm_nonneg _) hC
  · rw [integral_add' (integrable_const _) hj, integral_indicator_const _ hA, integral_const,
      probReal_univ, one_smul, smul_eq_mul]
    have h : (C + 1) * δ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {k : ℕ → ℕ}

/-- For `0 ≤ s ≤ t`, equate the integral of the test increment with the time integral
of the integrated generator on `(s,t]`, both weighted by the same continuous function
of finitely many observations up to `s`, for every C² test and every such weight.
The measure is arbitrary and each Bochner integral is zero for a nonintegrable integrand. -/
def Equations (R : Regime) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ {ι : Type} [Finite ι] {r : ι → ℝ≥0} {G : (ι → ℝ) → ℝ} {s t : ℝ≥0} {φ : ℝ → ℝ},
    (∀ i, r i ≤ s) → Continuous G → s ≤ t → ContDiff ℝ 2 φ →
    (∫ ω, G (fun i => W (r i) ω) * (φ (W t ω) - φ (W s ω)) ∂P) =
      ∫ u in Set.Ioc (s : ℝ) t, ∫ ω, G (fun i => W (r i) ω) *
        R.generator φ (W u.toNNReal ω) ∂P

private lemma endpoint_limit (h : R.FiniteConvergence k P W)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) (r : ι → ℝ≥0) (hg : Continuous G)
    (s t : ℝ≥0) (hf : Continuous φ) :
    Tendsto (fun j => ∫ ω, R.past (k j) (fun i => r i) G ω *
      (φ (R.localized (k j) t ω) - φ (R.localized (k j) s ω)) ∂R.inputs (k j)) atTop
      (𝓝 (∫ ω, G (fun i => W (r i) ω) * (φ (W t ω) - φ (W s ω)) ∂P)) :=
  h.integral hw (fun i : Option (Option ι) => Option.elim i t fun j => Option.elim j s r)
    (G := fun z => G (fun i => z (some (some i))) * (φ (z none) - φ (z (some none))))
    (by fun_prop)

private lemma active_limit (h : R.FiniteConvergence k P W) (hk : Tendsto k atTop atTop)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) (r : ι → ℝ≥0) (hg : Continuous G)
    (hf : ContDiff ℝ 2 φ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun j => ∫ ω, R.past (k j) (fun i => r i) G ω *
      R.active (k j) φ u ω ∂R.inputs (k j)) atTop
      (𝓝 (∫ ω, G (fun i => W (r i) ω) * R.generator φ (W u.toNNReal ω) ∂P)) := by
  have hc := R.continuous_generator hf
  have hl := h.integral hw (fun i : Option ι => Option.elim i u.toNNReal r)
    (G := fun z => G (fun i => z (some i)) * R.generator φ (z none)) (by fun_prop)
  have hm : Tendsto (fun j => ∫ ω, R.past (k j) (fun i => r i) G ω *
      R.generator φ (R.localized (k j) u ω) ∂R.inputs (k j)) atTop
      (𝓝 (∫ ω, G (fun i => W (r i) ω) * R.generator φ (W u.toNNReal ω) ∂P)) := by
    simpa only [Option.elim, Real.coe_toNNReal _ hu, past] using hl
  obtain ⟨C, hb⟩ := continuous_cube_bound hg
  have hC := (norm_nonneg _).trans (hb (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩))
  have he := R.weighted_error hf hu hC (fun K => R.measurable_past K (fun i => r i) G)
    (fun K ω => hb _ fun i => R.localized_mem ..)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using (he.comp hk).add hm

/-- Along capacities tending to infinity, a limit of the localized finite observations
with values in the unit interval satisfies the limiting expectation identities. -/
theorem FiniteConvergence.equations (h : R.FiniteConvergence k P W) (hk : Tendsto k atTop atTop)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) : R.Equations P W := by
  intro ι _ r G s t φ hr hg hst hf
  obtain ⟨C, hc⟩ := continuous_cube_bound hg
  have hC := (norm_nonneg _).trans (hc (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩))
  obtain ⟨B, hb, _, hB⟩ := R.active_bound hf
  let H K := R.past K (fun i => (r i : ℝ)) G
  let F (K : ℕ) (u : ℝ) := ∫ ω, H K ω * R.active K φ u ω ∂R.inputs K
  have hm (K) : StronglyMeasurable (F K) := by
    apply StronglyMeasurable.integral_prod_right
    exact (((R.measurable_past K _ G).comp measurable_snd).mul
      (R.measurable_active K φ)).stronglyMeasurable
  have hl : Tendsto (fun j => ∫ u in Set.Ioc (s : ℝ) t, F (k j) u) atTop
      (𝓝 (∫ u in Set.Ioc (s : ℝ) t, ∫ ω, G (fun i => W (r i) ω) *
        R.generator φ (W u.toNNReal ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * B)
      (.of_forall fun j => (hm _).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hk.eventually hB] with j hj
      refine .of_forall fun u => ?_
      unfold F
      refine (norm_integral_le_of_norm_le_const (C := C * B) ?_).trans (by simp)
      exact .of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (hc _ (fun i => R.localized_mem ..)) (hj _ _) (norm_nonneg _) hC
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact active_limit h hk hw r hg hf (s.coe_nonneg.trans hu.1.le)
  refine tendsto_nhds_unique (endpoint_limit h hw r hg s t hf.continuous) (hl.congr' ?_)
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
  exact (R.localized_compensation hj hf.continuous hc s.coe_nonneg
    (show (s : ℝ) ≤ t from hst) (r := fun i => r i) (fun i => hr i)).symm

end

end MathlibExt.Probability.LogisticBranching.Regime
