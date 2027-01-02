/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Experiments and information cost functions

Over a finite set `Θ` of states, an experiment is a measurable space of signal realizations with a
probability measure for each state, the measures being mutually absolutely continuous. This module
defines the experiments with finite log-likelihood-ratio moments, the Blackwell order, the product
`μ ⊗ ν` and the dilution `α · μ` of experiments, the pseudometric `d_N`, and the four axioms
(Blackwell invariance, additivity, dilution linearity, continuity) that characterize the
log-likelihood-ratio information costs.

## Main definitions

* `Experiment`: an experiment over the states `Θ`, with signals in a type of a fixed universe.
* `Experiment.HasFiniteMoments`: the class `𝓔` of experiments whose log-likelihood ratios have
  finite moments.
* `Experiment.BlackwellEquiv`: Blackwell equivalence, through the distributions of posteriors under
  the uniform prior on a nonempty set of states.
* `Experiment.prod`, `Experiment.dilute`: the product `μ ⊗ ν` and the dilution `α · μ`.
* `Experiment.dN`: the pseudometric `d_N`.
* `SatisfiesAxioms`: Axioms 1–4 for a cost `C`.
* `HasLLRRepresentation`: the representation `C μ = ∑ βᵢⱼ D_KL (μᵢ ‖ μⱼ)`.

## References

* [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant Marginal
  Costs*, American Economic Review 113(5) (2023), 1360–1393][pomatto2023cost]: Section 2 (the
  model, Axioms 1–4 and the pseudometric `d_N`) and Section 3 (Theorem 1).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Domains.Economics.LogLikelihoodRatioCost

universe u v

/-- **Experiment.** An experiment over the finite set of states `Θ` consists of a measurable space
of signal realizations `S` and, for each state `i`, a probability measure `law i` on `S`, the
measures being mutually absolutely continuous, so that no signal rules out a state. The set `Θ` may
be empty here; the uniform prior, and what is defined through it, need a nonempty `Θ`.

The signal realizations live in `Type u`, so the experiments form a type, not a class as in the
source.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2)][pomatto2023cost]. -/
structure Experiment (Θ : Type v) where
  /-- The signal realizations. -/
  S : Type u
  [measurableSpace : MeasurableSpace S]
  /-- The distribution of the signal in each state. -/
  law : Θ → Measure S
  [isProbabilityMeasure : ∀ i, IsProbabilityMeasure (law i)]
  /-- The measures are mutually absolutely continuous. -/
  absolutelyContinuous : ∀ i j, law i ≪ law j

attribute [instance] Experiment.measurableSpace Experiment.isProbabilityMeasure

variable {Θ : Type v}

namespace Experiment

/-- **Log-likelihood ratio.** `llr μ i j s = log (dμᵢ/dμⱼ) (s)`, the log-likelihood ratio between
the states `i` and `j` at the signal realization `s`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2)][pomatto2023cost]. -/
def llr (μ : Experiment.{u} Θ) (i j : Θ) : μ.S → ℝ :=
  MeasureTheory.llr (μ.law i) (μ.law j)

/-- **Log-likelihood-ratio moments.** The `α`-moment `∫ |∏_{k ≠ i} ℓᵢₖ ^ αₖ| dμᵢ` of the vector of
log-likelihood ratios `(ℓᵢₖ)_{k ≠ i}` in the state `i`, for `α : Θ → ℕ`, when that function is
integrable; otherwise Lean's integral is `0`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def moment [Fintype Θ] [DecidableEq Θ] (μ : Experiment.{u} Θ) (i : Θ) (α : Θ → ℕ) : ℝ :=
  ∫ s, |∏ k ∈ Finset.univ.erase i, μ.llr i k s ^ α k| ∂μ.law i

/-- **Experiments with finite log-likelihood-ratio moments.** The experiment `μ` belongs to the
class `𝓔`: for every state `i` and every `α : Θ → ℕ`, the function
`s ↦ |∏_{k ≠ i} ℓᵢₖ(s) ^ αₖ|` is `μᵢ`-integrable.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2)][pomatto2023cost]. -/
def HasFiniteMoments [Fintype Θ] [DecidableEq Θ] (μ : Experiment.{u} Θ) : Prop :=
  ∀ (i : Θ) (α : Θ → ℕ),
    Integrable (fun s => |∏ k ∈ Finset.univ.erase i, μ.llr i k s ^ α k|) (μ.law i)

/-- **Distribution of the log-likelihood ratios.** The law of the vector
`(ℓⱼₖ)_{j, k}` of all log-likelihood ratios under the state `i`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2)][pomatto2023cost]. -/
def llrLaw (μ : Experiment.{u} Θ) (i : Θ) : Measure (Θ → Θ → ℝ) :=
  (μ.law i).map fun s j k => μ.llr j k s

instance (μ : Experiment.{u} Θ) (i : Θ) : IsProbabilityMeasure (μ.llrLaw i) := by
  have hm : Measurable fun s j k => μ.llr j k s := by
    rw [measurable_pi_iff]
    intro j
    rw [measurable_pi_iff]
    intro k
    exact measurable_llr _ _
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- **Distribution of the signal under the uniform prior.** For a nonempty `Θ`, the average of the
state distributions. For an empty `Θ` it is the zero measure, not a probability measure.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost], which takes the uniform prior; the formula is
derived here. -/
def marginal [Fintype Θ] (μ : Experiment.{u} Θ) : Measure μ.S :=
  (Fintype.card Θ : ℝ≥0∞)⁻¹ • ∑ i, μ.law i

/-- **Posterior belief.** For a nonempty `Θ` and `m`-almost every signal realization `s`, where `m`
is the `marginal`: the posterior probability of each state after `s` under the uniform prior,
`pᵢ(s) = (1 / |Θ|) · dμᵢ/dm (s)`. The density is determined only up to an `m`-null set.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def posterior [Fintype Θ] (μ : Experiment.{u} Θ) (s : μ.S) : Θ → ℝ :=
  fun i => ((μ.law i).rnDeriv μ.marginal s).toReal / Fintype.card Θ

/-- **Distribution of posteriors.** For a nonempty `Θ`, the distribution `π_μ` of the posterior
belief under the uniform prior, a probability measure on `Θ → ℝ` supported on the simplex of
beliefs. For an empty `Θ` it is the zero measure.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def posteriorLaw [Fintype Θ] (μ : Experiment.{u} Θ) : Measure (Θ → ℝ) :=
  μ.marginal.map μ.posterior

end Experiment

namespace Experiment

/-- **Blackwell dominance.** The experiment `μ` dominates `ν` in the Blackwell order if
`∫ f dπ_μ ≥ ∫ f dπ_ν` for every convex function `f` on the simplex of beliefs (the weight vectors of
Mathlib's `Convexity.StdSimplex`), where `π_μ` and `π_ν` are the distributions of posteriors under
the uniform prior on a nonempty `Θ`.

Derived here, not proved: a convex function on the simplex is bounded and continuous on its
relative interior, which carries all of both distributions of posteriors, so these Bochner
integrals are the usual ones.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def BlackwellDominates [Fintype Θ] (μ ν : Experiment.{u} Θ) : Prop :=
  ∀ f : (Θ → ℝ) → ℝ,
    ConvexOn ℝ (Set.range fun p : Convexity.StdSimplex ℝ Θ => (p.weights : Θ → ℝ)) f →
    ∫ p, f p ∂ν.posteriorLaw ≤ ∫ p, f p ∂μ.posteriorLaw

/-- **Blackwell equivalence.** Two experiments are Blackwell equivalent if each dominates the other.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def BlackwellEquiv [Fintype Θ] (μ ν : Experiment.{u} Θ) : Prop :=
  μ.BlackwellDominates ν ∧ ν.BlackwellDominates μ

/-- **Product of experiments.** `μ ⊗ ν` has the signal realizations `S × T` and the product
measure `μᵢ × νᵢ` in each state `i`: the independent observation of both experiments.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def prod (μ ν : Experiment.{u} Θ) : Experiment.{u} Θ where
  S := μ.S × ν.S
  law i := (μ.law i).prod (ν.law i)
  absolutelyContinuous i j :=
    Measure.AbsolutelyContinuous.prod (μ.absolutelyContinuous i j) (ν.absolutelyContinuous i j)

/-- **Dilution of an experiment.** For `α ∈ [0, 1]`, the dilution `α · μ` has the signal
realizations `S ⊕ Unit`, with the measure `α μᵢ` on `S` and the point mass `1 - α` on the new
realization `o`, in each state `i`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def dilute (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : Experiment.{u} Θ) : Experiment.{u} Θ where
  S := μ.S ⊕ Unit
  law i := ENNReal.ofReal α • (μ.law i).map Sum.inl +
    ENNReal.ofReal (1 - α) • Measure.dirac (Sum.inr ())
  isProbabilityMeasure i :=
    ⟨by
      rw [add_apply, smul_apply, smul_apply,
        Measure.map_apply measurable_inl MeasurableSet.univ, Measure.dirac_apply_of_mem
          (Set.mem_univ _)]
      simp only [Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.2 hα.2), add_sub_cancel, ENNReal.ofReal_one]⟩
  absolutelyContinuous i j := by
    intro s hs
    simp only [add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero]
      at hs ⊢
    obtain ⟨h1, h2⟩ := hs
    refine ⟨h1.imp id fun h => ?_, h2⟩
    exact (μ.absolutelyContinuous i j).map measurable_inl h

/-- **The pseudometric `d_N`.** For `N : ℕ` and a nonempty `Θ`,

`d_N μ ν = max_i d_tv (μ̄ᵢ, ν̄ᵢ) + max_i max_{α ∈ {0, …, N}^Θ} |Mᵢ^μ(α) - Mᵢ^ν(α)|`,

where `μ̄ᵢ` is the law of the vector of log-likelihood ratios under the state `i`, `d_tv` is the
total-variation distance `sup_A |μ̄ᵢ(A) - ν̄ᵢ(A)|` over the measurable sets `A`, here
`totalVariationDist`, and `Mᵢ^μ(α)` is the `α`-moment of the log-likelihood ratios, which `moment`
sets to `0` when it is not finite. The maxima over the finite sets of states and of exponents are
suprema in `ℝ`; for an empty `Θ` both are `0`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1, including footnote 11)][pomatto2023cost]. -/
def dN [Fintype Θ] [DecidableEq Θ] (N : ℕ) (μ ν : Experiment.{u} Θ) : ℝ :=
  (⨆ i, MathlibExt.Probability.TotalVariationDistance.totalVariationDist
      (μ.llrLaw i) (ν.llrLaw i)) +
    ⨆ i, ⨆ α : Θ → Fin (N + 1), |μ.moment i (fun k => α k) - ν.moment i (fun k => α k)|

end Experiment

/-- **Axiom 1 (Blackwell invariance).** Blackwell equivalent experiments of `𝓔` have the same cost.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1, Axiom 1)][pomatto2023cost]. -/
def BlackwellInvariant [Fintype Θ] [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ) : Prop :=
  ∀ μ ν : Experiment.{u} Θ, μ.HasFiniteMoments → ν.HasFiniteMoments → μ.BlackwellEquiv ν →
    C μ = C ν

/-- **Axiom 2 (additivity).** `C (μ ⊗ ν) = C μ + C ν` for all experiments `μ` and `ν` of `𝓔`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1, Axiom 2)][pomatto2023cost]. -/
def Additive [Fintype Θ] [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ) : Prop :=
  ∀ μ ν : Experiment.{u} Θ, μ.HasFiniteMoments → ν.HasFiniteMoments →
    C (μ.prod ν) = C μ + C ν

/-- **Axiom 3 (dilution linearity).** `C (α · μ) = α * C μ` for every experiment `μ` of `𝓔` and
every `α ∈ [0, 1]`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1, Axiom 3)][pomatto2023cost]. -/
def DilutionLinear [Fintype Θ] [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ) : Prop :=
  ∀ μ : Experiment.{u} Θ, μ.HasFiniteMoments → ∀ (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
    C (μ.dilute α hα) = α * C μ

/-- **Uniform continuity for `d_N`.** For every `ε > 0` there is `δ > 0` such that
`|C μ - C ν| < ε` for all experiments `μ` and `ν` of `𝓔` with `d_N μ ν < δ`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1, Axiom 4)][pomatto2023cost]. -/
def UniformlyContinuousDN [Fintype Θ] [DecidableEq Θ] (N : ℕ) (C : Experiment.{u} Θ → ℝ) :
    Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ μ ν : Experiment.{u} Θ, μ.HasFiniteMoments → ν.HasFiniteMoments →
    Experiment.dN N μ ν < δ → |C μ - C ν| < ε

/-- **Axioms 1–4.** The cost `C` is Blackwell invariant, additive, linear in dilutions and, for
some `N ≥ 1`, uniformly continuous for `d_N`.

Derived here, not proved: the class `𝓔` is closed under products and dilutions, since the
log-likelihood ratios of a product are almost surely the sums of those of the factors, and those of
a dilution are almost surely the original ones on the retained branch and `0` on the new realization
(the only one with positive mass when `α = 0`), so the axioms only involve the values of `C` on `𝓔`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 2.1)][pomatto2023cost]. -/
def SatisfiesAxioms [Fintype Θ] [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ) : Prop :=
  BlackwellInvariant C ∧ Additive C ∧ DilutionLinear C ∧
    ∃ N : ℕ, 1 ≤ N ∧ UniformlyContinuousDN N C

/-- **Representation by Kullback–Leibler divergences.** `C μ = ∑ᵢ ∑_{j ≠ i} βᵢⱼ D_KL (μᵢ ‖ μⱼ)` for
every experiment `μ` of `𝓔`, with the divergence
`D_KL (μᵢ ‖ μⱼ) = ∫ log (dμᵢ/dμⱼ) dμᵢ`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Section 3, Theorem 1, equation (3))][pomatto2023cost]. -/
def HasLLRRepresentation [Fintype Θ] [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ)
    (β : Θ → Θ → ℝ) : Prop :=
  ∀ μ : Experiment.{u} Θ, μ.HasFiniteMoments →
    C μ = ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * ∫ s, μ.llr i j s ∂μ.law i

end Domains.Economics.LogLikelihoodRatioCost
