/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.Distributions.ZeroInflatedPoisson
public import MathlibExt.Probability.MarkovChain.SmallSets

/-!
# A zero-inflated Poisson autoregression for microbial counts

This is a one-subject transition kernel for the conditional model in the ATLAS roadmap
page *Stationarity of the zero-inflated Poisson autoregressive microbiome model*.
The covariates and realised random effects are fixed. We choose conditional independence
across taxa to give a joint law with the specified marginals. The kernel satisfies a
one-step Doeblin bound for every real interaction matrix.
-/

public section

namespace Domains.Biology.Omics.ARZIMM

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik)
open scoped NNReal unitInterval

/-- Fixed parameters for one subject with `M` taxa. The two vectors combine the covariate
terms with the realised subject effects; no distribution on these effects is imposed. -/
structure Parameters (M : ℕ) where
  /-- The interaction matrix, with responding taxa in rows and lagged taxa in columns. -/
  interaction : Matrix (Fin M) (Fin M) ℝ
  /-- Structural-zero log odds `A W + a`. -/
  zeroLogit : Fin M → ℝ
  /-- The constant term `C Z + η` in the Poisson log mean. -/
  offset : Fin M → ℝ

namespace Parameters

variable {M : ℕ} (P : Parameters M)

/-- The time-independent probability of a structural zero for taxon `m`. -/
noncomputable def zeroProb (m : Fin M) : I := unitInterval.sigmoid (P.zeroLogit m)

/-- The structural-zero probability is the logistic transform of the fixed log odds. -/
theorem coe_zeroProb (m : Fin M) : (P.zeroProb m : ℝ) = sigmoid (P.zeroLogit m) := by
  rw [zeroProb]
  rfl

/-- The Poisson-component mean for taxon `m` given the previous count vector `y`. -/
noncomputable def mean (y : Fin M → ℕ) (m : Fin M) : ℝ≥0 :=
  ⟨exp ((∑ j, P.interaction m j * log ((y j : ℝ) + 1)) + P.offset m), (exp_pos _).le⟩

/-- The Poisson mean is the exponential of the interaction row applied to the log of
one plus each previous count, with the subject's offset added before exponentiation. -/
theorem coe_mean (y : Fin M → ℕ) (m : Fin M) :
    (P.mean y m : ℝ) = exp ((∑ j, P.interaction m j * log ((y j : ℝ) + 1)) + P.offset m) := by
  rw [mean]
  rfl

/-- Given the previous counts, draw the new counts independently across taxa. Each taxon
has a point mass at zero mixed with a Poisson law whose mean depends on the previous counts. -/
noncomputable def transition : Kernel (Fin M → ℕ) (Fin M → ℕ) where
  toFun y := Measure.pi fun m => zipMeasure (P.zeroProb m) (P.mean y m)
  measurable' := measurable_of_countable _

instance instIsMarkovKernelTransition : IsMarkovKernel P.transition where
  isProbabilityMeasure y :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun m =>
      zipMeasure (P.zeroProb m) (P.mean y m)))

/-- The next count of taxon `m` given the current vector `y` has the zero-inflated
Poisson law with structural probability `P.zeroProb m` and Poisson mean `P.mean y m`. -/
theorem transition_map_eval (y : Fin M → ℕ) (m : Fin M) :
    (P.transition y).map (Function.eval m) = zipMeasure (P.zeroProb m) (P.mean y m) :=
  (measurePreserving_eval (fun j => zipMeasure (P.zeroProb j) (P.mean y j)) m).map_eq

/-- The probability of a transition from `y` to `z` is the product of the taxon masses.
Only zero counts receive a structural contribution. For no taxa the empty product is one. -/
theorem transition_real_singleton (y z : Fin M → ℕ) :
    (P.transition y).real {z} = ∏ m, ((if z m = 0 then (P.zeroProb m : ℝ) else 0) +
      (1 - (P.zeroProb m : ℝ)) * poissonLik (P.mean y m) (z m)) := by
  rw [measureReal_def, transition, Kernel.coe_mk, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun m _ => zipMeasure_real_singleton _ _ _

/-- The product of the structural-zero probabilities is strictly positive for any finite
number of taxa, including zero. -/
theorem prod_zeroProb_pos : 0 < ∏ m, (P.zeroProb m : ℝ) :=
  Finset.prod_pos fun m _ => sigmoid_pos (P.zeroLogit m)

/-- From every count vector the probability of reaching the all-zero vector in one step
is at least the product of the structural-zero probabilities. -/
theorem prod_zeroProb_le_transition_zero (y : Fin M → ℕ) :
    ∏ m, (P.zeroProb m : ℝ) ≤ (P.transition y).real {0} := by
  rw [measureReal_def, transition, Kernel.coe_mk, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun m _ => (P.zeroProb m).property.1) fun m _ => ?_
  change (P.zeroProb m : ℝ) ≤ (zipMeasure (P.zeroProb m) (P.mean y m)).real {0}
  rw [zipMeasure_real_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (P.zeroProb m).property.2)
    (exp_pos _).le)

/-- The transition kernel satisfies Doeblin's uniform minorization condition without
any restriction on the spectrum of the interaction matrix. -/
theorem satisfiesDoeblinMinorization_transition : P.transition.SatisfiesDoeblinMinorization := by
  refine ⟨MeasurableSet.univ, 1, le_rfl, Real.toNNReal (∏ m, (P.zeroProb m : ℝ)),
    Real.toNNReal_pos.mpr P.prod_zeroProb_pos, Measure.dirac 0, inferInstance, ?_⟩
  intro y _ s _
  rw [pow_one]
  by_cases h : 0 ∈ s
  · rw [Measure.dirac_apply_of_mem h, mul_one]
    refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr h))
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
      (P.prod_zeroProb_le_transition_zero y)
  · simp [Measure.dirac_apply, h]

end Parameters

end Domains.Biology.Omics.ARZIMM
