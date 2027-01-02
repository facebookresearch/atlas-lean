/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Fréchet variance

For a probability measure `π` on an extended pseudometric space `M`, the Fréchet variance
`Var(π) = inf_{α ∈ M} ∫ d(x, α)² dπ(x)` takes values in `[0, ∞]`. It is the infimum of the
squared Wasserstein-2 distances from `π` to the Dirac masses.

## Main definitions

* `frechetVariance`: the Fréchet variance of a probability measure.

## Main results

* `frechetVariance_eq_iInf_wasserstein`: `Var(π) = inf_α W₂(π, δ_α)²`.
* `frechetVariance_le_ediam_sq`: `Var(π)` is at most the square of the diameter of `M`.
* `continuous_frechetVariance`: on a compact pseudometric space, `Var` is continuous for the
  weak* topology of probability measures.
* `frechetVariance_eq_zero_iff`: on a compact metric space, `Var(π) = 0` exactly when `π` is a
  Dirac mass.
* `frechetVariance_map_dilationEquiv`: pushing `π` forward by a bijective dilation of ratio `r`
  multiplies `Var(π)` by `r²`.

## Implementation notes

The integrals are lower Lebesgue integrals of functions with values in `[0, ∞]`, so the
definition needs neither integrability nor compactness. On a compact space the continuity of
`Var` follows from the joint continuity of `(π, α) ↦ ∫ d(x, α)² dπ(x)` and the compactness of
`M`, as in the proof of Proposition 1 of Motta, McGoff, Cummins and Haase (Appendix A).

## References

* [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
  Synchrony* (§§2–3, Appendices A–C)][motta2024synchrony]
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance

section General

variable {M : Type*} [PseudoEMetricSpace M] [MeasurableSpace M]

/-- **Fréchet variance.** For a probability measure $\pi$ on an extended pseudometric space
$(M, d)$, the Fréchet variance of $\pi$, also called its generalized variance, is
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$, a value in
$[0, \infty]$, where the integral is the Lebesgue integral of a function with values in
$[0, \infty]$.

Source: introduced here, for the generalized variance of [F. C. Motta, K. McGoff, B. Cummins
and S. B. Haase, *Generalized Measures of Population Synchrony* (§2, Definition 1 and (2.1),
pp. 5–6)][motta2024synchrony], which is defined there for Borel probability measures on compact
metric spaces. -/
noncomputable def frechetVariance (π : ProbabilityMeasure M) : ℝ≥0∞ :=
  ⨅ α : M, ∫⁻ x, edist x α ^ 2 ∂(π : Measure M)

/-- **The Fréchet variance is at most the squared diameter.** For every probability measure
$\pi$ on an extended pseudometric space $(M, d)$,
$\operatorname{Var}(\pi) \le \operatorname{diam}(M)^2$, where
$\operatorname{diam}(M) = \sup_{x, y \in M} d(x, y) \in [0, \infty]$ and
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$.

Source: derived here. -/
theorem frechetVariance_le_ediam_sq (π : ProbabilityMeasure M) :
    frechetVariance π ≤ Metric.ediam (univ : Set M) ^ 2 := by
  obtain ⟨α⟩ : Nonempty M := nonempty_of_isProbabilityMeasure (π : Measure M)
  calc frechetVariance π ≤ ∫⁻ x, edist x α ^ 2 ∂(π : Measure M) := iInf_le _ α
    _ ≤ ∫⁻ _, Metric.ediam (univ : Set M) ^ 2 ∂(π : Measure M) := by
      gcongr with x
      exact Metric.edist_le_ediam_of_mem (mem_univ x) (mem_univ α)
    _ = Metric.ediam (univ : Set M) ^ 2 := by simp

/-- The optimal transport cost of order two from `π` to a Dirac mass is the second moment of `π`
about the atom: every coupling with the Dirac mass charges only pairs whose second point is at
distance zero from the atom. -/
private theorem transportCost_two_diracProba [OpensMeasurableSpace M]
    (π : ProbabilityMeasure M) (α : M) :
    transportCost 2 π (diracProba α) = ∫⁻ x, edist x α ^ 2 ∂(π : Measure M) := by
  have hmeas : Measurable fun x : M => edist x α ^ 2 := measurable_edist_left.pow_const 2
  have hcost (γ : ProbabilityMeasure (M × M)) (hγ : IsCoupling π (diracProba α) γ) :
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(γ : Measure (M × M)) =
        ∫⁻ x, edist x α ^ 2 ∂(π : Measure M) := by
    obtain ⟨hfst, hsnd⟩ := hγ
    have hclosed : MeasurableSet {y : M | edist y α = 0} :=
      (isClosed_eq (continuous_id.edist continuous_const) continuous_const).measurableSet
    have hnull : ∀ᵐ z ∂(γ : Measure (M × M)), edist z.2 α = 0 := by
      refine ae_of_ae_map (p := fun y : M => edist y α = 0) measurable_snd.aemeasurable ?_
      rw [← hsnd]
      exact (ae_dirac_iff hclosed).2 (edist_self α)
    rw [hfst, lintegral_map hmeas measurable_fst]
    refine lintegral_congr_ae (hnull.mono fun z hz => ?_)
    change edist z.1 z.2 ^ (2 : ℝ) = edist z.1 α ^ 2
    rw [ENNReal.rpow_two, edist_congr_left hz]
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ => (hcost γ hγ).ge)
  exact (transportCost_le_of_isCoupling (isCoupling_prod π (diracProba α))).trans_eq
    (hcost _ (isCoupling_prod π (diracProba α)))

/-- **Fréchet variance as a squared Wasserstein distance.** Let $(M, d)$ be an extended
pseudometric space whose σ-algebra contains the open sets, and $\pi$ a probability measure on
$M$. Then $\operatorname{Var}(\pi) = \inf_{\alpha \in M} W_2(\pi, \delta_\alpha)^2$, where
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$, $\delta_\alpha$
is the Dirac mass at $\alpha$, and $W_2(\mu, \nu) \in [0, \infty]$ is the Wasserstein distance of
order $2$, the square root of the infimum of $\int_{M \times M} d(x, y)^2 \, d\gamma(x, y)$ over
the couplings $\gamma$ of $\mu$ and $\nu$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§2, Definition 1 and (2.1), p. 5)][motta2024synchrony], which is stated there for
Borel probability measures on compact metric spaces. -/
theorem frechetVariance_eq_iInf_wasserstein [OpensMeasurableSpace M]
    (π : ProbabilityMeasure M) :
    frechetVariance π = ⨅ α : M, wasserstein 2 π (diracProba α) ^ 2 := by
  refine iInf_congr fun α => ?_
  rw [wasserstein, transportCost_two_diracProba, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Fréchet variance under a bijective dilation.** Let $(M, d_M)$ and $(N, d_N)$ be extended
pseudometric spaces whose σ-algebras contain their open sets, the σ-algebra of $N$ being its
Borel σ-algebra, and let $e : M \to N$ be a bijection with $d_N(e(x), e(y)) = r \, d_M(x, y)$
for all $x, y \in M$, for a real number $r > 0$. Then for every probability measure $\pi$ on $M$,
$\operatorname{Var}(e_*\pi) = r^2 \operatorname{Var}(\pi)$, where $e_*\pi$ is the image measure
and $\operatorname{Var}(\pi) = \inf_{\alpha} \int d(x, \alpha)^2 \, d\pi(x)$ is the Fréchet
variance in the respective space.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (Appendix C, p. 41)][motta2024synchrony], which states it for $N = M$ with the
metric $r \, d_M$ and $e$ the identity. -/
theorem frechetVariance_map_dilationEquiv {N : Type*} [PseudoEMetricSpace N] [MeasurableSpace N]
    [OpensMeasurableSpace M] [BorelSpace N] (e : M ≃ᵈ N) (π : ProbabilityMeasure M) :
    frechetVariance (π.map e) = (Dilation.ratio e : ℝ≥0∞) ^ 2 * frechetVariance π := by
  have he : Measurable e := (Dilation.toContinuous e).measurable
  have hr : ((Dilation.ratio e : ℝ≥0∞) ^ 2) ≠ 0 := by simp [Dilation.ratio_ne_zero]
  have hr' : ((Dilation.ratio e : ℝ≥0∞) ^ 2) ≠ ∞ := by simp
  simp only [frechetVariance, ProbabilityMeasure.toMeasure_map]
  rw [ENNReal.mul_iInf_of_ne hr hr', ← (EquivLike.surjective e).iInf_comp]
  refine iInf_congr fun α => ?_
  rw [lintegral_map (measurable_edist_left.pow_const 2) he,
    ← lintegral_const_mul _ (measurable_edist_left.pow_const 2)]
  simp_rw [Dilation.edist_eq, mul_pow]

end General

section Compact

variable {M : Type*} [PseudoMetricSpace M] [CompactSpace M]

/-- The squared distance to a point, as a bounded continuous function on a compact space. -/
private noncomputable def sqDist (α : M) : M →ᵇ ℝ :=
  ContinuousMap.isometryEquivBoundedOfCompact M ℝ
    (ContinuousMap.curry ⟨fun p : M × M => dist p.2 p.1 ^ 2, by fun_prop⟩ α)

private theorem sqDist_apply (α x : M) : sqDist α x = dist x α ^ 2 := rfl

/-- On a compact space the squared distance to `α` depends continuously on `α`, uniformly in the
first point. -/
private theorem continuous_sqDist : Continuous (sqDist : M → M →ᵇ ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact M ℝ).continuous.comp
    (ContinuousMap.curry _).continuous

variable [MeasurableSpace M] [OpensMeasurableSpace M]

/-- The second moment `∫ d(x, α)² dπ(x)` is jointly continuous in the probability measure (for
the weak* topology) and in the point `α`. -/
private theorem continuous_integral_sqDist :
    Continuous fun p : ProbabilityMeasure M × M => ∫ x, sqDist p.2 x ∂(p.1 : Measure M) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨π₀, α₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ p : ProbabilityMeasure M × M in 𝓝 (π₀, α₀),
      dist (sqDist p.2) (sqDist α₀) < ε / 2 :=
    ((continuous_sqDist.comp continuous_snd).continuousAt.eventually_mem
      (Metric.ball_mem_nhds _ (half_pos hε))).mono fun p hp => Metric.mem_ball.1 hp
  have h2 : ∀ᶠ p : ProbabilityMeasure M × M in 𝓝 (π₀, α₀),
      dist (∫ x, sqDist α₀ x ∂(p.1 : Measure M)) (∫ x, sqDist α₀ x ∂(π₀ : Measure M)) <
        ε / 2 :=
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (sqDist α₀)).comp
      continuous_fst).continuousAt.eventually_mem
        (Metric.ball_mem_nhds _ (half_pos hε))).mono fun p hp => Metric.mem_ball.1 hp
  filter_upwards [h1, h2] with p hp1 hp2
  have h3 : dist (∫ x, sqDist p.2 x ∂(p.1 : Measure M)) (∫ x, sqDist α₀ x ∂(p.1 : Measure M)) ≤
      dist (sqDist p.2) (sqDist α₀) := by
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub ((sqDist p.2).integrable _)
      ((sqDist α₀).integrable _)]
    calc ‖∫ x, (sqDist p.2 x - sqDist α₀ x) ∂(p.1 : Measure M)‖
        = ‖∫ x, (sqDist p.2 - sqDist α₀) x ∂(p.1 : Measure M)‖ := rfl
      _ ≤ ‖sqDist p.2 - sqDist α₀‖ :=
        BoundedContinuousFunction.norm_integral_le_norm (p.1 : Measure M) _
  calc dist (∫ x, sqDist p.2 x ∂(p.1 : Measure M)) (∫ x, sqDist α₀ x ∂(π₀ : Measure M))
      ≤ dist (∫ x, sqDist p.2 x ∂(p.1 : Measure M)) (∫ x, sqDist α₀ x ∂(p.1 : Measure M)) +
        dist (∫ x, sqDist α₀ x ∂(p.1 : Measure M)) (∫ x, sqDist α₀ x ∂(π₀ : Measure M)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h3.trans hp1.le) hp2
    _ = ε := add_halves ε

private theorem lintegral_edist_sq_eq (π : ProbabilityMeasure M) (α : M) :
    ∫⁻ x, edist x α ^ 2 ∂(π : Measure M) = ENNReal.ofReal (∫ x, sqDist α x ∂(π : Measure M)) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((sqDist α).integrable _)
    (Eventually.of_forall fun x => sq_nonneg (dist x α))]
  refine lintegral_congr fun x => ?_
  rw [sqDist_apply, edist_dist, ENNReal.ofReal_pow dist_nonneg]

private theorem continuous_lintegral_edist_sq :
    Continuous fun p : ProbabilityMeasure M × M => ∫⁻ x, edist x p.2 ^ 2 ∂(p.1 : Measure M) := by
  simp_rw [lintegral_edist_sq_eq]
  exact ENNReal.continuous_ofReal.comp continuous_integral_sqDist

/-- **Continuity of the Fréchet variance.** On a compact pseudometric space $(M, d)$ whose
σ-algebra contains the open sets, the Fréchet variance
$\pi \mapsto \operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$ is
continuous, with values in $[0, \infty]$, on the space of probability measures on $M$ with the
weak* topology, in which $\pi_i \to \pi$ when $\int_M f \, d\pi_i \to \int_M f \, d\pi$ for every
continuous $f : M \to \mathbb{R}$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (Appendix A, proof of Proposition 1, pp. 38–39)][motta2024synchrony], which proves it
for compact metric spaces. -/
theorem continuous_frechetVariance :
    Continuous (frechetVariance : ProbabilityMeasure M → ℝ≥0∞) := by
  have h := isCompact_univ.continuous_sInf
    (f := fun (π : ProbabilityMeasure M) (α : M) => ∫⁻ x, edist x α ^ 2 ∂(π : Measure M))
    continuous_lintegral_edist_sq
  refine h.congr fun π => ?_
  rw [image_univ, sInf_range, frechetVariance]

end Compact

/-- **Fréchet variance zero characterizes Dirac masses.** Let $(M, d)$ be a compact metric
space whose σ-algebra contains the open sets, and $\pi$ a probability measure on $M$. Then
$\operatorname{Var}(\pi) = \inf_{\alpha \in M} \int_M d(x, \alpha)^2 \, d\pi(x)$ vanishes if and
only if $\pi = \delta_\alpha$ is the Dirac mass at some point $\alpha \in M$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§3.2, Proposition 2, p. 7)][motta2024synchrony]. -/
theorem frechetVariance_eq_zero_iff {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (π : ProbabilityMeasure M) :
    frechetVariance π = 0 ↔ ∃ α, π = diracProba α := by
  constructor
  · intro h
    have : Nonempty M := nonempty_of_isProbabilityMeasure (π : Measure M)
    have hcont : Continuous fun α : M => ∫⁻ x, edist x α ^ 2 ∂(π : Measure M) :=
      continuous_lintegral_edist_sq.comp (continuous_const.prodMk continuous_id)
    obtain ⟨α₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
    have h0 : ∫⁻ x, edist x α₀ ^ 2 ∂(π : Measure M) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← h, frechetVariance]
      exact le_iInf fun α => hmin (mem_univ α)
    rw [lintegral_eq_zero_iff (measurable_edist_left.pow_const 2)] at h0
    have hae : ∀ᵐ x ∂(π : Measure M), x = α₀ :=
      h0.mono fun x hx => by simpa using hx
    refine ⟨α₀, Subtype.ext ?_⟩
    calc (π : Measure M) = (π : Measure M).map id := Measure.map_id.symm
      _ = (π : Measure M).map fun _ => α₀ := Measure.map_congr hae
      _ = Measure.dirac α₀ := by rw [Measure.map_const, measure_univ, one_smul]
  · rintro ⟨α, rfl⟩
    refine le_antisymm ?_ zero_le
    calc frechetVariance (diracProba α) ≤ ∫⁻ x, edist x α ^ 2 ∂(diracProba α : Measure M) :=
          iInf_le _ α
      _ = 0 := by
        simp [diracProba, lintegral_dirac' α (measurable_edist_left.pow_const 2)]

end MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance
