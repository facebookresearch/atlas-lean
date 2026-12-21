/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates
public import CSLibExt.MachineLearning.Bandit.TrackAndStopAllocation

/-! # Plug-in allocation on the separated Bernoulli parameter space -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit.BernoulliIdentificationInstance

variable {k : ℕ} [NeZero k]

private abbrev paramMean (μ : BernoulliIdentificationInstance k) (a : Fin k) : ℝ := μ.prob a

omit [NeZero k] in
private lemma mean_inj : Function.Injective (paramMean (k := k)) := by
  intro μ v he
  have hp : μ.prob = v.prob := funext fun a ↦ Subtype.ext (congrFun he a)
  have hb : μ.best = v.best := by
    by_contra q
    have h1 := μ.uniqueBest v.best (Ne.symm q)
    have h2 := v.uniqueBest μ.best q
    rw [hp] at h1; exact (not_lt_of_ge h1.le) h2
  cases μ; cases v; cases hp; cases hb; rfl

omit [NeZero k] in
private lemma mean_range_open : IsOpen (range (paramMean (k := k))) := by
  have er : range (paramMean (k := k)) =
      (⋂ i : Fin k, {v : Fin k → ℝ | 0 < v i ∧ v i < 1}) ∩
        (⋃ j : Fin k, ⋂ i : {i : Fin k // i ≠ j}, {v : Fin k → ℝ | v i < v j}) := by
    ext v
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨μ,rfl⟩
      exact ⟨μ.interior, μ.best, fun i ↦ μ.uniqueBest i i.property⟩
    · rintro ⟨h, j, hj⟩
      exact ⟨⟨fun a ↦ ⟨v a,(h a).1.le,(h a).2.le⟩,h,j,fun i hi ↦ hj ⟨i,hi⟩⟩,rfl⟩
  rw [er]
  exact (isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)).inter
    (isOpen_iUnion fun j ↦ isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (continuous_apply (i : Fin k)) (continuous_apply j))

/-- Extend an allocation specified on interior, unique-winner Bernoulli instances to all
empirical mean vectors. It agrees on those instances and uses the point mass on arm zero for
ties, boundary estimates and other vectors outside the parameter space.
This totalizes the empirical target convention; the source does not prescribe this fallback.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def completeAllocation (W : BernoulliIdentificationInstance k → PMF (Fin k)) :
    (Fin k → ℝ) → PMF (Fin k) :=
  Function.extend (fun μ a ↦ (μ.prob a : ℝ)) W (fun _ ↦ PMF.pure 0)

/-- **Agreement at regular means.** At the true mean vector of any interior Bernoulli
instance with unique winner, the completed allocation agrees with the supplied instance allocation.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 6, p. 6 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source states continuity for $w^*(\mu)$, not this agreement for a general allocation $W$.
The completion of $W$ on all real mean vectors is introduced here. -/
lemma completeAllocation_mean (W : BernoulliIdentificationInstance k → PMF (Fin k))
    (μ : BernoulliIdentificationInstance k) : completeAllocation W μ.bandit.mean = W μ := by
  have h : μ.bandit.mean = paramMean μ := funext fun a ↦ μ.mean_bandit a
  rw [h]; exact mean_inj.extend_apply W _ μ

private lemma completed_continuousAt (W : BernoulliIdentificationInstance k → PMF (Fin k))
    (hc : ∀ μ a, Tendsto (fun v ↦ (W v a).toReal)
      (comap paramMean (𝓝 (paramMean μ))) (𝓝 (W μ a).toReal))
    (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    ContinuousAt (fun x ↦ (completeAllocation W x a).toReal) (paramMean μ) := by
  classical
  let pick (x : Fin k → ℝ) := if h : x ∈ range (paramMean (k := k)) then h.choose else μ
  have good : ∀ᶠ x in 𝓝 (paramMean μ), x ∈ range (paramMean (k := k)) :=
    mean_range_open.mem_nhds ⟨μ,rfl⟩
  have hp : ∀ᶠ x in 𝓝 (paramMean μ), paramMean (pick x) = x := good.mono fun x hx ↦ by
    simpa only [pick, dite_eq_left hx] using hx.choose_spec
  have hpick : Tendsto pick (𝓝 (paramMean μ)) (comap paramMean (𝓝 (paramMean μ))) :=
    tendsto_comap_iff.2 (tendsto_id.congr' (hp.mono fun _ h ↦ h.symm))
  change Tendsto _ _ (𝓝 (completeAllocation W (paramMean μ) a).toReal)
  rw [show completeAllocation W (paramMean μ) = W μ from mean_inj.extend_apply W _ μ]
  refine ((hc μ a).comp hpick).congr' ?_
  filter_upwards [hp] with x hx
  change (W (pick x) a).toReal = _
  conv_rhs => rw [← hx]
  rw [show completeAllocation W (paramMean (pick x)) = W (pick x) from mean_inj.extend_apply W _ _]

/-- **Measurability of a completed allocation.** If the coordinates of an allocation are
continuous on interior Bernoulli instances with a unique winner in the mean-vector topology,
every coordinate of its completion is measurable on the entire real mean-vector space.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 6, p. 6 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source states continuity for $w^*(\mu)$, not measurability of a general completed
allocation $W$. The completion of $W$ on all real mean vectors is introduced here. -/
lemma measurable_completeAllocation (W : BernoulliIdentificationInstance k → PMF (Fin k))
    (hc : ∀ μ a, Tendsto (fun v ↦ (W v a).toReal)
      (comap (fun v i ↦ (v.prob i : ℝ)) (𝓝 (fun i ↦ (μ.prob i : ℝ))))
      (𝓝 (W μ a).toReal)) (a : Fin k) :
    Measurable fun m ↦ (completeAllocation W m a).toReal := by
  classical
  let s := range (paramMean (k := k))
  let g (x : Fin k → ℝ) := (completeAllocation W x a).toReal
  have hin : ContinuousOn g s := by
    rintro _ ⟨μ,rfl⟩; exact (completed_continuousAt W hc μ a).continuousWithinAt
  have hout : ContinuousOn g sᶜ := by
    apply (continuousOn_const (c := (PMF.pure (0 : Fin k) a).toReal)).congr
    intro x hx
    have h : completeAllocation W x = PMF.pure 0 := Function.extend_apply' W _ _ hx
    simp [g,h]
  simpa only [Set.piecewise_same] using hin.measurable_piecewise hout mean_range_open.measurableSet

omit [NeZero k] in
private lemma finite_means (μ : BernoulliIdentificationInstance k) : μ.bandit.HasFiniteMeans :=
  fun a ↦ integrable_bernoulliMeasure 1 0 (μ.prob a) id

/-- **Bernoulli direct-tracking plug-in policy.** A continuous allocation on the interior,
unique-winner parameter space is evaluated at empirical Bernoulli means, using the fallback
on ties and boundary estimates. Only the arm/reward history is used, including during forced
exploration.
This represents the sampling policy only; no stopping threshold is part of it.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def pluginTrackingPolicy (W : BernoulliIdentificationInstance k → PMF (Fin k))
    (hc : ∀ μ a, Tendsto (fun v ↦ (W v a).toReal)
      (comap (fun v i ↦ (v.prob i : ℝ)) (𝓝 (fun i ↦ (μ.prob i : ℝ)))) (𝓝 (W μ a).toReal)) :
    Policy k := by
  exact dTrackingPolicy (fun _ h ↦ completeAllocation W (empiricalArmMeans h))
    (fun n a ↦ (measurable_completeAllocation W hc a).comp (measurable_empiricalArmMeans n))

/-- **Tracking a continuous Bernoulli allocation despite empirical ties.** For any continuous
target allocation on the interior unique-winner Bernoulli instances, direct tracking with
the empirical plug-in rule converges almost surely, coordinate by coordinate, to that allocation
at the true instance. No regularity of the allocation outside this open parameter space is
required; at an empirical tie or a boundary estimate the target defaults to arm zero.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 9, p. 8 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source does not specify the fallback on irregular estimates. -/
theorem ae_pluginTrackingPolicy_proportions (W : BernoulliIdentificationInstance k → PMF (Fin k))
    (hc : ∀ μ a, Tendsto (fun v ↦ (W v a).toReal)
      (comap (fun v i ↦ (v.prob i : ℝ)) (𝓝 (fun i ↦ (μ.prob i : ℝ)))) (𝓝 (W μ a).toReal))
    (μ : BernoulliIdentificationInstance k) :
    ∀ᵐ ω ∂trajectoryLaw μ.bandit (pluginTrackingPolicy W hc), ∀ a,
      Tendsto (fun n ↦ (pullCount a (Trajectory.prefix n ω) : ℝ) / n) atTop (𝓝 (W μ a).toReal) := by
  have hμ : μ.bandit.mean = paramMean μ := funext fun a ↦ μ.mean_bandit a
  have out := ae_dTracking_plugin_proportions_tendsto μ.bandit (finite_means μ)
    (completeAllocation W) (measurable_completeAllocation W hc)
    (fun a ↦ hμ ▸ completed_continuousAt W hc μ a)
  simpa only [completeAllocation_mean, pluginTrackingPolicy] using out

omit [NeZero k] in
/-- **Continuity in the true Bernoulli means.** Each real-valued coordinate of the unique
optimal allocation varies continuously with the success probabilities at every interior
instance having a unique winner.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 6, p. 6 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma tendsto_toReal_optimalAllocation (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    Tendsto (fun v : BernoulliIdentificationInstance k ↦ (v.optimalAllocation a).toReal)
      (comap (fun v i ↦ (v.prob i : ℝ)) (𝓝 (fun i ↦ (μ.prob i : ℝ))))
      (𝓝 (μ.optimalAllocation a).toReal) := by
  have hmean : Tendsto (paramMean (k := k)) (comap paramMean (𝓝 (paramMean μ)))
      (𝓝 (paramMean μ)) := tendsto_comap
  have hp : Tendsto (fun v : BernoulliIdentificationInstance k ↦ v.prob)
      (comap paramMean (𝓝 (paramMean μ))) (𝓝 μ.prob) := tendsto_pi_nhds.2 fun b ↦
    tendsto_subtype_rng.2 ((tendsto_pi_nhds.1 hmean) b)
  exact (ENNReal.continuousAt_toReal (μ.optimalAllocation.apply_ne_top a)).tendsto.comp
    (tendsto_optimalAllocation hp a)

/-- **Continuity of the completed optimal target at a true Bernoulli mean vector.** Fix an
interior Bernoulli instance with a unique best arm and an arm $a$. On the full space of real
mean vectors, the $a$-coordinate of the completed optimal allocation is continuous at the true
vector. The completion uses arm zero outside the interior unique-winner parameter space.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 6, p. 6 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source does not specify the fallback on irregular estimates. -/
theorem continuousAt_completeAllocation_optimalAllocation (μ : BernoulliIdentificationInstance k)
    (a : Fin k) : ContinuousAt (fun x ↦ (completeAllocation optimalAllocation x a).toReal)
      (fun i ↦ (μ.prob i : ℝ)) :=
  completed_continuousAt optimalAllocation tendsto_toReal_optimalAllocation μ a

/-- **Bernoulli optimal-allocation D-tracking policy.** Given a positive number of arms, at
an empirical vector of interior means with a unique winner use its optimal allocation: the
probability vector maximizing the least weighted divergence from the fitted Bernoulli laws
to the corresponding arm laws of any alternative with a different unique winner. Otherwise
use the point mass on arm zero as the provisional target. Apply
direct tracking with square-root forced exploration to these targets. The policy uses only the
observed history; it is the same policy for all true instances with that number of arms.
This is the D-tracking sampling component of Track-and-Stop, not the full stopping procedure.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source does not specify the fallback on irregular estimates. -/
noncomputable def optimalTrackingPolicy (k : ℕ) [NeZero k] : Policy k :=
  pluginTrackingPolicy optimalAllocation tendsto_toReal_optimalAllocation

/-- **Convergence to the Bernoulli information-optimal allocation.** In a Bernoulli experiment
with $k>0$ arms, strictly interior success probabilities and a unique best arm, run the
optimal-allocation D-tracking policy from the empty history. Almost surely, simultaneously for
all arms $a$, the observed sample fraction $N_a(t)/t$ converges to $w_a^*(\mu)$, the coordinate
of the unique allocation attaining the reciprocal characteristic time of the true instance
$\mu$. Empirical means at ties or at the boundary use the provisional target on arm zero.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 9 (PDF p. 8) and its proof in Appendix B.3 (PDF p. 24).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
This is the specialization of the D-tracking result to Bernoulli arms. The source does not
specify a fallback allocation for irregular empirical means. -/
theorem ae_proportions_tendsto_optimalAllocation (μ : BernoulliIdentificationInstance k) :
    ∀ᵐ ω ∂trajectoryLaw μ.bandit (optimalTrackingPolicy k), ∀ a,
      Tendsto (fun t ↦ (pullCount a (Trajectory.prefix t ω) : ℝ) / t) atTop
        (𝓝 (μ.optimalAllocation a).toReal) :=
  ae_pluginTrackingPolicy_proportions optimalAllocation tendsto_toReal_optimalAllocation μ

end Cslib.MachineLearning.Bandit.BernoulliIdentificationInstance
