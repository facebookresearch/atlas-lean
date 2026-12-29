/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Grid

/-!
# Passing from finite observations to frequency paths

Use bounded Lipschitz tests for weak convergence in a pseudo-emetric space. For the
two-type chain the approximations are step reconstructions on fixed partitions. They
depend continuously on finitely many localized frequencies. When applied to a continuous
limit path, the same reconstructions converge uniformly on each compact time interval.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma test_bound {g : E → ℝ} {M : ℝ} (hm : ∀ x y, dist (g x) (g y) ≤ M)
    (x₀ x : E) : ‖g x‖ ≤ M + ‖g x₀‖ := by
  rw [add_comm]
  have h := hm x x₀
  rw [dist_eq_norm] at h
  exact (norm_le_insert' _ _).trans (add_le_add_right h _)

private lemma integral_error {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {g : E → ℝ} {M δ : ℝ} {L : ℝ≥0} (hm : ∀ x y, dist (g x) (g y) ≤ M)
    (hl : LipschitzWith L g) (hd : 0 < δ) {A : Set Ω} (ha : MeasurableSet A)
    (h : ∀ᵐ ω ∂P, ω ∉ A → edist (X ω) (Y ω) ≤ ENNReal.ofReal δ) :
    dist (∫ ω, g (X ω) ∂P) (∫ ω, g (Y ω) ∂P) ≤ (L : ℝ) * δ + P.real A * M := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hi {Z : Ω → E} (hz : AEMeasurable Z P) : Integrable (fun ω => g (Z ω)) P :=
    Integrable.of_bound (hl.continuous.measurable.comp_aemeasurable hz).aestronglyMeasurable
      _ (.of_forall fun _ => test_bound hm (X ω₀) _)
  have hu := (integrable_const (μ := P) M).indicator ha
  rw [dist_eq_norm, ← integral_sub (hi hX) (hi hY)]
  refine (norm_integral_le_of_norm_le ((integrable_const ((L : ℝ) * δ)).add hu) ?_).trans ?_
  · filter_upwards [h] with ω hω
    rw [← dist_eq_norm, Pi.add_apply]
    by_cases he : ω ∈ A
    · rw [Set.indicator_of_mem he]
      exact (hm _ _).trans (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem he, add_zero]
    have hb := (hl (X ω) (Y ω)).trans (mul_le_mul_right (hω he) (L : ℝ≥0∞))
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  · rw [integral_add' (integrable_const _) hu, integral_indicator_const M ha, integral_const,
      probReal_univ, one_smul, smul_eq_mul]

/-- For sequences on probability spaces with varying measures and values in a pseudo-emetric
space with measurable open sets, assume the variables and limit are almost everywhere
measurable. Convergence in distribution follows if each fixed approximation converges in
distribution, the corresponding limits converge almost surely, and for every pair of positive
distance and probability tolerances, eventually in the approximation index and then eventually
in the sequence index, the distance bound holds almost surely outside a measurable set of
probability at most the prescribed tolerance. -/
theorem distribution_of_approximations {P : ℕ → Measure Ω} [∀ k, IsProbabilityMeasure (P k)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : ∀ k, AEMeasurable (X k) (P k)) (hZ : AEMeasurable Z Q)
    (Y : ℕ → ℕ → Ω → E) (V : ℕ → Ω' → E)
    (hY : ∀ n, TendstoInDistribution (Y n) atTop (V n) P Q)
    (hV : ∀ᵐ ω ∂Q, Tendsto (fun n => V n ω) atTop (𝓝 (Z ω)))
    (he : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ∃ A : Set Ω, MeasurableSet A ∧ (P k).real A ≤ ε ∧
        ∀ᵐ ω ∂P k, ω ∉ A → edist (X k ω) (Y n k ω) ≤ ENNReal.ofReal δ) :
    TendstoInDistribution X atTop Z P Q := by
  refine ⟨hX, hZ, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro g ⟨M, hm⟩ ⟨L, hl⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hM : 0 ≤ M := (dist_nonneg (x := g (Z ω₀)) (y := g (Z ω₀))).trans (hm _ _)
  have hv : Tendsto (fun n => ∫ ω, g (V n ω) ∂Q) atTop (𝓝 (∫ ω, g (Z ω) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M + ‖g (Z ω₀)‖)
      (fun n => (hl.continuous.measurable.comp_aemeasurable
        (hY n).aemeasurable_limit).aestronglyMeasurable) (integrable_const _)
      (fun _ => .of_forall fun _ => test_bound hm (Z ω₀) _) ?_
    exact hV.mono fun ω h => hl.continuous.continuousAt.tendsto.comp h
  have hy (n) : Tendsto (fun k => ∫ ω, g (Y n k ω) ∂P k) atTop (𝓝 (∫ ω, g (V n ω) ∂Q)) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (hY n).forall_aemeasurable (hY n).aemeasurable_limit).mp (hY n)
        (BoundedContinuousFunction.ofNormedAddCommGroup g hl.continuous _ (test_bound hm (Z ω₀)))
  simp only [ProbabilityMeasure.coe_mk, integral_map (hX _) hl.continuous.aestronglyMeasurable,
    integral_map hZ hl.continuous.aestronglyMeasurable]
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := η / 3 / ((L : ℝ) + M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n, hn, hVn⟩ := ((he δ δ hδ hδ).and
    (Metric.tendsto_nhds.mp hv (η / 3) (by positivity))).exists
  filter_upwards [hn, Metric.tendsto_nhds.mp (hy n) (η / 3) (by positivity)] with k hk hYk
  obtain ⟨A, hA, hA', he'⟩ := hk
  have hd := integral_error (hX k) ((hY n).forall_aemeasurable k) hm hl hδ hA he'
  have h₀ : ((L : ℝ) + M + 1) * δ = η / 3 := mul_div_cancel₀ _ (by positivity)
  refine (dist_triangle4 _ (∫ ω, g (Y n k ω) ∂P k) (∫ ω, g (V n ω) ∂Q) _).trans_lt ?_
  linarith [mul_le_mul_of_nonneg_right hA' hM]

private lemma gridPath_limit {T : ℝ} (hT : 0 < T) (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    Tendsto (fun n => gridPath T n (fun i => f (gridTime T n i).toNNReal)) atTop
      (𝓝 (toSkorokhod (T := T) fun t => f t.1.toNNReal)) := by
  let g : Set.Icc (0 : ℝ) T → ℝ := fun t => f t.1.toNNReal
  have hg : Continuous g := hf.comp (by fun_prop)
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b, hb, hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hb₀ : 0 < (b : ℝ) := ENNReal.coe_pos.mp hb
  obtain ⟨δ, hd, hu'⟩ := hu b hb₀
  filter_upwards [(mesh_limit T).eventually (gt_mem_nhds hd)] with n hn
  refine lt_of_le_of_lt ((MathlibExt.Probability.Martingale.SkorokhodSpace.edist_le_iSup_edist
    _ _).trans (iSup_le fun t => ?_)) hb'
  rw [gridPath_apply, toSkorokhod_of_isCadlag hg.isCadlag, edist_dist,
    ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  let u : Set.Icc (0 : ℝ) T :=
    ⟨gridTime T n (cell n t), gridTime_nonneg hT _ _, (cell_mem n t).1.trans t.2.2⟩
  refine (hu' (a := u) (b := t) ?_).le
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cell_mem n t).1)]
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr (cell_mem n t).2) hn

namespace Regime

/-- Convergence in distribution of all finite vectors of localized observations along
capacities `k` to the corresponding vectors of a process `W` under `P`. -/
def FiniteConvergence (R : Regime) (k : ℕ → ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (r : ι → ℝ≥0),
    TendstoInDistribution (fun j ω i => R.localized (k j) (r i) ω) atTop
      (fun ω i => W (r i) ω) (fun j => R.inputs (k j)) P

/-- Along any sequence of capacities tending to infinity, convergence of finite
observations of the localized process to a process with continuous paths and measurable
time sections implies J1 convergence in distribution of the original frequency paths
on each positive horizon. -/
theorem FiniteConvergence.paths {R : Regime} {k : ℕ → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (h : R.FiniteConvergence k P W)
    (hk : Tendsto k atTop atTop) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) {T : ℝ} (hT : 0 < T) :
    TendstoInDistribution (fun j => frequencyPath (R.rates (k j)) (k j) T) atTop
      (restrictPath T W) (fun j => R.inputs (k j)) P := by
  refine distribution_of_approximations
    (fun j => aemeasurable_frequencyPath hT.le _ R.ae_diverges)
    (measurable_restrictPath hm hc T).aemeasurable
    (fun n j ω => gridPath T n (fun i => R.localized (k j) (gridTime T n i) ω))
    (fun n ω => gridPath T n (fun i => W (gridTime T n i).toNNReal ω))
    ?_ (.of_forall fun ω => gridPath_limit hT _ (hc ω)) ?_
  · intro n
    have he := (h fun i => (gridTime T n i).toNNReal).continuous_comp
      (lipschitz_gridPath T n).continuous
    simpa only [Function.comp_def, Real.coe_toNNReal _ (gridTime_nonneg hT _ _)] using he
  · intro δ ε hδ hε
    filter_upwards [R.gridError_le hT (half_pos hδ) hε] with n hn
    filter_upwards [hk.eventually hn, hk.eventually (eventually_gt_atTop 0)] with j hj hj'
    refine ⟨_, R.measurableSet_gridError _ _ _ _, hj, ?_⟩
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      R.ae_grid_approximation (T := T) (d := δ / 2) n hj'

end Regime

end

end MathlibExt.Probability.LogisticBranching
