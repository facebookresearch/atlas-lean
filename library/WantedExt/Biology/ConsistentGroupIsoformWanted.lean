/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Bayesian.DirichletMultinomial
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Consistent-group estimation of isoform proportions -/

@[expose] public section

namespace WantedExt.Biology.ConsistentGroupIsoformWanted

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open scoped ENNReal

/-- A read is indexed by its sample and its position within that sample. -/
abbrev ReadIndex {D : ℕ} (N : Fin D → ℕ) := Σ d, Fin (N d)

/-- A state `(γ, E, Z)` of the collapsed Gibbs chain: the consistent-group probability `γ`, the
indicator `E d` that sample `d` is in the consistent group, and the isoform origin `Z r ∈ {0, …, n}`
of every read `r`; the `n + 1` labels stand for the source's `J` isoforms. -/
abbrev State (n D : ℕ) (N : Fin D → ℕ) :=
  ℝ × (Fin D → Bool) × (ReadIndex N → Fin (n + 1))

abbrev FullState (n D : ℕ) (N : Fin D → ℕ) :=
  State n D N × (Fin (n + 1) → ℝ) × (Fin D → Fin (n + 1) → ℝ)

def proportions {n D : ℕ} {N : Fin D → ℕ} (x : FullState n D N) (d : Fin D) :
    Fin (n + 1) → ℝ :=
  if x.1.2.1 d then x.2.1 else x.2.2 d

/-- Product priors for `γ`, `α` and the sample-specific `β`, with counting measures
on indicators and read origins; their conditional probabilities enter `jointWeight`. -/
noncomputable def baseMeasure {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ) : Measure (FullState n D N) :=
  ((betaMeasure a b).prod (Measure.count.prod Measure.count)).prod
    ((dirichletMeasure lam).prod (Measure.pi fun _ : Fin D ↦ dirichletMeasure lam))

/-- For a full state `((γ, E, Z), α, β)`, the product
`∏_d ENNReal.ofReal (if E d then γ else 1 − γ) · ∏_d P(Z^{(d)} | τ^{(d)}) · ∏_r L r (Z r)`,
where `τ^{(d)} = α` if `E d` and `β d` otherwise, and `P(Z^{(d)} | τ^{(d)})` is
`categoricalSeqKernel` evaluated at the origins of sample `d`; `L r j` is the generative
likelihood of the observed read `r` under isoform `j`. -/
noncomputable def jointWeight {n D : ℕ} {N : Fin D → ℕ}
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (x : FullState n D N) : ℝ≥0∞ :=
  (∏ d, ENNReal.ofReal (if x.1.2.1 d then x.1.1 else 1 - x.1.1)) *
    (∏ d, categoricalSeqKernel n (N d) (proportions x d)
      {fun i ↦ x.1.2.2 ⟨d, i⟩}) * ∏ r, L r (x.1.2.2 r)

noncomputable def jointMeasure {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) : Measure (FullState n D N) :=
  (baseMeasure N lam a b).withDensity (jointWeight L)

/-- The MSIQ posterior conditional on the observed reads, normalized by their evidence. -/
noncomputable def msiqPosterior {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) : Measure (FullState n D N) :=
  (jointMeasure N lam a b L Set.univ)⁻¹ • jointMeasure N lam a b L

/-- Resample the erased coordinate from its full conditional under the collapsed posterior.
Conditioning on an erasure retains every other coordinate, including the continuous `γ`. -/
noncomputable def resample {n D : ℕ} {N : Fin D → ℕ}
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi]
    (erase : State n D N → State n D N) (h : Measurable erase) :
    Kernel (State n D N) (State n D N) :=
  (Kernel.deterministic erase h)†pi ∘ₖ Kernel.deterministic erase h

/-- One collapsed Gibbs sweep updates `γ`, every read origin, then every indicator.
The finite lists fix a scan order; each coordinate is visited once per sweep. -/
noncomputable def gibbsSweep {n D : ℕ} {N : Fin D → ℕ}
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi] :
    Kernel (State n D N) (State n D N) := by
  classical
  let kg := resample pi (fun s ↦ (0, s.2)) (by fun_prop)
  let kz := (Finset.univ : Finset (ReadIndex N)).toList.map fun r ↦
    resample pi (fun s ↦ (s.1, s.2.1, Function.update s.2.2 r 0)) (by fun_prop)
  let ke := (Finset.univ : Finset (Fin D)).toList.map fun d ↦
    resample pi (fun s ↦ (s.1, Function.update s.2.1 d false, s.2.2)) (by fun_prop)
  exact (kg :: kz ++ ke).foldl (fun k u ↦ u ∘ₖ k) Kernel.id

def pooledCount {n D : ℕ} {N : Fin D → ℕ} (s : State n D N)
    (j : Fin (n + 1)) : ℕ :=
  ∑ d, if s.2.1 d then counts (fun i : Fin (N d) ↦ s.2.2 ⟨d, i⟩) j else 0

def pooledSize {n D : ℕ} {N : Fin D → ℕ} (s : State n D N) : ℕ :=
  ∑ d, if s.2.1 d then N d else 0

/-- Dirichlet posterior mean from the pooled consistent-group counts, including an empty group.
Conjugacy is supplied by `posterior_categoricalSeqKernel_dirichletMeasure`. -/
noncomputable def pooledEstimate {n D : ℕ} {N : Fin D → ℕ}
    (lam : Fin (n + 1) → ℝ) (s : State n D N) (j : Fin (n + 1)) : ℝ :=
  (lam j + pooledCount s j) / ((∑ k, lam k) + pooledSize s)

noncomputable def iterationAverage {n D : ℕ} {N : Fin D → ℕ}
    (lam : Fin (n + 1) → ℝ) (p : ℕ → State n D N) (burn T : ℕ)
    (j : Fin (n + 1)) : ℝ :=
  (∑ t ∈ Finset.range T, pooledEstimate lam (p (burn + t + 1)) j) / T

/-- The average MSIQ estimate converges almost surely to the posterior mean of `α`
as the number of Gibbs sweeps grows, after omitting any fixed number of initial sweeps.
There are `D > 0` samples, finitely many reads, and `J = n + 1 > 0` isoforms.
Positive Beta and Dirichlet parameters, finite read likelihoods, and positive finite evidence
make conditioning valid. Zero read likelihoods are allowed.

The collapsed law `pi` integrates out `α` and `β` from the specified hierarchical posterior.
Its sweep `gibbsSweep pi` resamples each coordinate from its full conditional under `pi`.
`h_gibbs` specifies the conditional law of the next sweep given the entire finite history, rather
than only adjacent marginals.
`h_initial` and `h_ergodic` explicitly assume a stationary, ergodic Gibbs path; these are
sufficient Monte Carlo hypotheses, not a claim that finite burn-in guarantees stationarity.
This concerns increasing iteration count, with the observed reads held fixed.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, "MSIQ: Joint Modeling of Multiple RNA-seq
Samples for Accurate Isoform Quantification" (2016), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1603.05915. -/
public theorem_wanted iterationAverage_tendsto_posterior_mean
    (n D : ℕ) (hD : 0 < D) (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ j, 0 < lam j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (hL : ∀ r j, L r j ≠ ⊤)
    (h_evidence : jointMeasure N lam a b L Set.univ ≠ 0)
    (h_finite : jointMeasure N lam a b L Set.univ ≠ ⊤)
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi]
    (h_collapsed : pi = (msiqPosterior N lam a b L).map Prod.fst)
    (K : Kernel (State n D N) (State n D N)) [IsMarkovKernel K]
    (h_sweep : K = gibbsSweep pi)
    (P : Measure (ℕ → State n D N)) [IsProbabilityMeasure P]
    (h_initial : P.map (fun p ↦ p 0) = pi)
    (h_gibbs : ∀ t : ℕ,
      P.map (fun p ↦ ((fun i : Fin (t + 1) ↦ p i), p (t + 1))) =
        (P.map (fun p ↦ fun i : Fin (t + 1) ↦ p i)) ⊗ₘ
          K.comap (fun q ↦ q (Fin.last t)) (measurable_pi_apply _))
    (h_ergodic : Ergodic (fun p : ℕ → State n D N ↦ fun t ↦ p (t + 1)) P)
    (burn : ℕ) :
    ∀ᵐ p ∂P, ∀ j : Fin (n + 1),
      Filter.Tendsto (fun T ↦ iterationAverage lam p burn T j) Filter.atTop
        (nhds (∫ x, x.2.1 j ∂msiqPosterior N lam a b L))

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
