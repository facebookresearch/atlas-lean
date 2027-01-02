/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Invariance
import MathlibExt.MeasureTheory.OptimalTransport.Existence

/-!
# Compactness with control of the tails

A bound on the integral of the weighted growth function implies tightness. On the resulting
compact family, continuous functions dominated by a multiple of the unweighted growth
function have continuous integrals, by truncation outside compact weight sublevels.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Lyapunov

open MeasureTheory Topology Filter Set
open scoped ENNReal NNReal

variable {d : KolmogorovData} (l : Lyapunov d) {B : ℝ} {ν : ProbabilityMeasure State}

/-- Probabilities integrating the weighted growth control with integral at most `B`. -/
@[expose] public def family (B : ℝ) : Set (ProbabilityMeasure State) :=
  {ν | Integrable l.cost (ν : Measure State) ∧ (∫ x, l.cost x ∂(ν : Measure State)) ≤ B}

/-- Under the standing assumptions a member of the family integrates the unweighted
growth control. -/
public theorem integrable_growth (hd : StandingAssumptions d) (h : ν ∈ l.family B) :
    Integrable (growthControl d) (ν : Measure State) := by
  refine h.1.mono' (growth_continuous hd).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (growth_one _ _))]
  exact le_mul_of_one_le_left (zero_le_one.trans (growth_one _ _)) (weight_one l.hc l.ha _)

private theorem closed_family (hd : StandingAssumptions d) (hb : 0 ≤ B) :
    IsClosed (l.family B) := by
  let c := fun x => ENNReal.ofReal (l.cost x)
  let F := fun ν : ProbabilityMeasure State => ∫⁻ x, c x ∂(ν : Measure State)
  have hf : LowerSemicontinuous F :=
    MathlibExt.MeasureTheory.OptimalTransport.Existence.lowerSemicontinuous_lintegral
      (ENNReal.continuous_ofReal.comp (l.continuous_cost hd))
  have e : l.family B = F ⁻¹' Iic (ENNReal.ofReal B) := by
    ext ν
    change (Integrable l.cost (ν : Measure State) ∧ _ ≤ B) ↔ F ν ≤ _
    have hpos : 0 ≤ᵐ[(ν : Measure State)] l.cost :=
      .of_forall fun x => zero_le_one.trans (l.cost_one x)
    constructor
    · rintro ⟨hi, h⟩
      exact (ofReal_integral_eq_lintegral_ofReal hi hpos).symm.trans_le
        (ENNReal.ofReal_le_ofReal h)
    · intro h
      have hi : Integrable l.cost (ν : Measure State) :=
        ⟨(l.continuous_cost hd).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hpos).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
      exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hb).mp
        ((ofReal_integral_eq_lintegral_ofReal hi hpos).trans_le h)⟩
  rw [e]
  exact hf.isClosed_preimage _

/-- For nonnegative `B`, the family with weighted growth integral at most `B` is compact
for weak convergence under the standing assumptions. -/
public theorem compact_family (hd : StandingAssumptions d) (hb : 0 ≤ B) :
    IsCompact (l.family B) := by
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure State) : Measure State) |
      ν ∈ l.family B} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    obtain ⟨q, hq, hq'⟩ := ENNReal.exists_pos_sum_of_countable he.ne' Unit
    have hp : 0 < (q () : ℝ) := hq ()
    have hqε : ENNReal.ofReal (q () : ℝ) ≤ ε := by simpa using hq'.le
    let R := (B + 1) / (q () : ℝ)
    have hR : 0 < R := by unfold R; positivity
    refine ⟨_, weight_compact l.hc l.ha R, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    refine le_trans ?_ hqε
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp.le]
    have hpos : 0 ≤ᵐ[(ν : Measure State)] l.cost :=
      .of_forall fun x => zero_le_one.trans (l.cost_one x)
    have h := (mul_meas_ge_le_integral_of_nonneg hpos hν.1 R).trans hν.2
    have hsub : {x | weight l.c l.a x ≤ R}ᶜ ⊆ {x | R ≤ l.cost x} := by
      intro x hx
      exact (le_of_not_ge hx).trans (le_mul_of_one_le_right
        (zero_le_one.trans (weight_one l.hc l.ha _)) (growth_one d x))
    refine (measureReal_mono hsub).trans ?_
    apply le_of_mul_le_mul_left _ hR
    rw [show R * (q () : ℝ) = B + 1 from div_mul_cancel₀ _ hp.ne']
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  simpa only [(l.closed_family hd hb).closure_eq] using isCompact_closure_of_isTightMeasureSet ht

private theorem approximate (hd : StandingAssumptions d) (hb : 0 ≤ B)
    {f : State → ℝ} (hf : Continuous f) {D : ℝ}
    (hg : ∀ x, |f x| ≤ D * growthControl d x) {ε : ℝ} (he : 0 < ε) :
    ∃ g : BoundedContinuousFunction State ℝ, ∀ ν ∈ l.family B,
      |(∫ x, f x ∂(ν : Measure State)) - ∫ x, g x ∂(ν : Measure State)| ≤ ε := by
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hm⟩ := (weight_compact l.hc l.ha (D / δ)).exists_bound_of_continuousOn
    hf.continuousOn
  let C := max 0 M
  have hc : 0 ≤ C := le_max_left _ _
  let u := fun x => max (-C) (min C (f x))
  have hu : ∀ x, ‖u x‖ ≤ C := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let g := BoundedContinuousFunction.ofNormedAddCommGroup u (by unfold u; fun_prop) C hu
  have e (x : State) : ‖f x - g x‖ ≤ δ * l.cost x := by
    rw [Real.norm_eq_abs]
    change |f x - max (-C) (min C (f x))| ≤ _
    by_cases h : weight l.c l.a x ≤ D / δ
    · have b : |f x| ≤ C := (hm x h).trans (le_max_right _ _)
      rw [min_eq_right (abs_le.mp b).2, max_eq_right (abs_le.mp b).1, sub_self, abs_zero]
      exact mul_nonneg hδ.le (zero_le_one.trans (l.cost_one _))
    · have h' : D ≤ δ * weight l.c l.a x := by
        rw [mul_comm]
        exact ((div_lt_iff₀ hδ).mp (lt_of_not_ge h)).le
      have bound := (hg x).trans (mul_le_mul_of_nonneg_right h'
        (zero_le_one.trans (growth_one d x)))
      unfold cost
      rw [← mul_assoc]
      refine le_trans ?_ bound
      rw [abs_le]
      constructor <;> have := le_abs_self (f x) <;> have := neg_le_abs (f x) <;> grind
  refine ⟨g, fun ν hν => ?_⟩
  have hi := ((l.integrable_growth hd hν).const_mul D).mono' hf.aestronglyMeasurable
    (.of_forall fun x => hg x)
  rw [← integral_sub hi (g.integrable _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hν.1.const_mul δ) (.of_forall e)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hν.2 hδ.le).trans ?_
  unfold δ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- A continuous observable bounded in absolute value by a constant times the
growth control has integrals converging to its integral under the limit along any weakly
converging sequence eventually in the family with nonnegative budget `B`, under the standing
assumptions. -/
public theorem integrals (hd : StandingAssumptions d) (hb : 0 ≤ B)
    {f : State → ℝ} (hf : Continuous f) {D : ℝ}
    (hg : ∀ x, |f x| ≤ D * growthControl d x) {μ : ℕ → ProbabilityMeasure State}
    (hm : ∀ᶠ n in atTop, μ n ∈ l.family B) (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure State)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure State))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g, h₁⟩ := l.approximate hd hb hf hg (show 0 < ε / 4 by positivity)
  have hv := (l.closed_family hd hb).mem_of_tendsto h hm
  have h₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  filter_upwards [hm, (Metric.tendsto_nhds.mp h₂ _ (show 0 < ε / 4 by positivity))] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  apply abs_lt.mpr
  constructor <;> linarith [(abs_le.mp (h₁ _ hn)).1, (abs_le.mp (h₁ _ hn)).2,
    (abs_le.mp (h₁ _ hv)).1, (abs_le.mp (h₁ _ hv)).2, (abs_lt.mp hn').1, (abs_lt.mp hn').2]

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Lyapunov
