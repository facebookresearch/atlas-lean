/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Transcriptomics.ConsistentGroupIsoformGibbs

/-! # Consistent-group estimation of isoform proportions -/

@[expose] public section

namespace WantedExt.Biology.ConsistentGroupIsoformWanted

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open scoped ENNReal

/-- The average MSIQ estimate converges almost surely to the posterior mean of `α` from every
initial state of positive collapsed-posterior density, after omitting any fixed number of sweeps.
There are `D > 0` samples, finitely many reads, and `J = n + 1 > 0` isoforms. Positive Beta and
Dirichlet parameters, finite read likelihoods, and positive finite evidence make conditioning valid;
zero read likelihoods are allowed.

The collapsed posterior `pi` has measurable density `rho` with respect to the source's
sigma-finite product reference measure: Lebesgue measure for `γ` and counting measure for the
indicator and read-origin coordinates. The initial state `x₀` lies in its positive-density support.
The Markov kernel `K` is the fixed-scan Gibbs sweep and preserves `pi`. From every state in the
positive posterior support, `K` has a density `kappa`, jointly measurable in both states, with
respect to the same product measure, and that transition density is positive exactly on
the same support. This is the source's concrete positivity condition for the Gibbs updates: the
continuous `γ` update and indicator updates are positive, while each read-origin update is
restricted to the labels with nonzero conditional probability. It supplies
the source's irreducibility and aperiodicity conditions without assuming
the desired estimator limit or whole-path ergodicity.
`h_gibbs` specifies the conditional law of each next sweep given the entire finite history. The
initial law is the point mass at `x₀`, not the posterior, and no finite burn-in is
asserted to produce stationarity. This concerns increasing iteration count with the observed
reads held fixed.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, "MSIQ: Joint Modeling of Multiple RNA-seq
Samples for Accurate Isoform Quantification", arXiv:1603.05915v3 (2017), Section 2.5,
(2.3)--(2.5), Section 2.6, (2.6) and Lemma 2.1, and the supplementary Theorem S1 and proof of
Lemma 2.1, https://arxiv.org/abs/1603.05915v3. -/
public theorem_wanted iterationAverage_tendsto_posterior_mean_of_positive_density
    (n D : ℕ) (hD : 0 < D) (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ j, 0 < lam j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (hL : ∀ r j, L r j ≠ ⊤)
    (h_evidence : jointMeasure N lam a b L Set.univ ≠ 0)
    (h_finite : jointMeasure N lam a b L Set.univ ≠ ⊤)
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi]
    (h_collapsed : pi = (msiqPosterior N lam a b L).map Prod.fst)
    (rho : State n D N → ℝ≥0∞) (h_rho : Measurable rho)
    (h_density : pi =
      ((volume : Measure ℝ).prod (Measure.count.prod Measure.count)).withDensity rho)
    (K : Kernel (State n D N) (State n D N)) [IsMarkovKernel K]
    (h_sweep : K = gibbsSweep pi) (h_invariant : K ∘ₘ pi = pi)
    (kappa : State n D N → State n D N → ℝ≥0∞)
    (h_kappa : Measurable (Function.uncurry kappa))
    (h_kernel_density : ∀ x, 0 < rho x →
      K x = ((volume : Measure ℝ).prod (Measure.count.prod Measure.count)).withDensity (kappa x))
    (h_kernel_support : ∀ x, 0 < rho x → ∀ y, 0 < kappa x y ↔ 0 < rho y)
    (x₀ : State n D N) (h_start : 0 < rho x₀)
    (P : Measure (ℕ → State n D N)) [IsProbabilityMeasure P]
    (h_initial : P.map (fun p ↦ p 0) = Measure.dirac x₀)
    (h_gibbs : ∀ t : ℕ,
      P.map (fun p ↦ ((fun i : Fin (t + 1) ↦ p i), p (t + 1))) =
        (P.map (fun p ↦ fun i : Fin (t + 1) ↦ p i)) ⊗ₘ
          K.comap (fun q ↦ q (Fin.last t)) (measurable_pi_apply _))
    (burn : ℕ) :
    ∀ᵐ p ∂P, ∀ j : Fin (n + 1),
      Filter.Tendsto (fun T ↦ iterationAverage lam p burn T j) Filter.atTop
        (nhds (∫ x, x.2.1 j ∂msiqPosterior N lam a b L))

end WantedExt.Biology.ConsistentGroupIsoformWanted
