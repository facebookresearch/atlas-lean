/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Exit
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Transition kernels of the population diffusion

The Markov property in the model is supplied only for bounded continuous payoffs. This is
enough to identify the composed measures and hence to propagate probabilities of Borel sets.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory}

/-- Evaluation at a fixed time preserves the Markov kernel property by
`Kernel.IsMarkovKernel.map`. -/
public instance instTransitionMarkov [IsMarkovKernel P] (t : ℝ≥0) :
    IsMarkovKernel (transition P t) :=
  Kernel.IsMarkovKernel.map P (continuous_eval_const t).measurable

/-- Evaluating the transition kernel against a measurable real function is integration
along the trajectory kernel at that time, by `integral_map`. -/
public theorem integral_transition (P : Kernel State Trajectory) (t : ℝ≥0) (x : State)
    {f : State → ℝ} (hf : Measurable f) : (∫ y, f y ∂transition P t x) =
      ∫ ω, f (ω t) ∂P x := by
  rw [transition, Kernel.map_apply _ (continuous_eval_const t).measurable]
  exact integral_map_of_stronglyMeasurable (continuous_eval_const t).measurable
    hf.stronglyMeasurable

/-- For each finite set of species the exact face is Borel. -/
public theorem Face.measurable_states (S : Finset (Fin 3)) : MeasurableSet (Face.states S) := by
  simp only [Face.states, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · simp only [hi, iff_true]
    exact measurableSet_lt measurable_const (measurable_pi_apply _)
  · simp only [hi, iff_false, not_lt]
    exact measurableSet_le (measurable_pi_apply _) measurable_const

/-- The diffusion's transition law assigns full probability to the starting face. -/
public theorem transition_face (hp : IsKolmogorovDiffusion d P) (t : ℝ≥0)
    {S : Finset (Fin 3)} {x : State} (hx : x ∈ Face.states S) :
    ∀ᵐ y ∂transition P t x, y ∈ Face.states S := by
  have hm : Measurable (fun ω : Trajectory => ω t) := (continuous_eval_const t).measurable
  rw [transition, Kernel.map_apply _ hm]
  apply (ae_map_iff (p := fun y => y ∈ Face.states S) hm.aemeasurable
    (Face.measurable_states S)).mpr
  exact (Face.paths hp hx).mono fun ω h => h t

/-- The transition kernels of a Kolmogorov diffusion form a semigroup. -/
public theorem transition_add (hp : IsKolmogorovDiffusion d P) (s t : ℝ≥0) :
    transition P (s + t) = (transition P t) ∘ₖ (transition P s) := by
  have := hp.probability
  ext1 x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_transition P (s + t) x f.continuous.measurable,
    Kernel.integral_comp (f.integrable _),
    integral_transition P s x (hp.feller t f).measurable,
    ← integral_congr_ae (hp.markov x s t f), integral_condExp (trajectoryFiltration.le s)]

/-- For a Kolmogorov diffusion and a Borel set, the probability at time `s + t` equals
the mean of its time-`t` probabilities under the time-`s` transition law. -/
public theorem transition_real_add (hp : IsKolmogorovDiffusion d P) (s t : ℝ≥0) (x : State)
    {A : Set State} (ha : MeasurableSet A) :
    (transition P (s + t) x).real A = ∫ y, (transition P t y).real A ∂transition P s x := by
  have := hp.probability
  have hi : Integrable (A.indicator (1 : State → ℝ)) (((transition P t) ∘ₖ transition P s) x) :=
    (integrable_const (1 : ℝ)).indicator ha
  rw [transition_add hp, ← integral_indicator_one ha, Kernel.integral_comp hi]
  simp only [integral_indicator_one ha]

/-- For a Kolmogorov diffusion, suppose the time-`t` probability of `A` is at least `q`
almost everywhere on `B` under `transition P s x`. Then the time-`s + t` probability of `A`
is at least `q` times the time-`s` probability of `B`. Both sets are Borel. -/
public theorem transition_lower (hp : IsKolmogorovDiffusion d P) (s t : ℝ≥0) (x : State)
    {A B : Set State} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {q : ℝ} (h : ∀ᵐ y ∂transition P s x, y ∈ B → q ≤ (transition P t y).real A) :
    (transition P s x).real B * q ≤ (transition P (s + t) x).real A := by
  have := hp.probability
  rw [transition_real_add hp s t x ha]
  have hi : Integrable (fun y => (transition P t y).real A) (transition P s x) := by
    have hm := ((transition P t).measurable_coe ha).ennreal_toReal
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hle : ∀ᵐ y ∂transition P s x,
      B.indicator (fun _ => q) y ≤ (transition P t y).real A := by
    filter_upwards [h] with y hy
    by_cases e : y ∈ B
    · rw [indicator_of_mem e]
      exact hy e
    · rw [indicator_of_notMem e]
      exact measureReal_nonneg
  simpa only [integral_indicator_const q hb, smul_eq_mul] using
    integral_mono_ae ((integrable_const q).indicator hb) hi hle

end WantedExt.Biology.StochasticRockPaperScissorsWanted
