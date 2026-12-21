/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import WantedExt.Biology.LocalCommonReactionPathWanted

/-!
# Large bursts in a gene expression model

The single-gene laws live on the same Skorokhod space at every volume. The process
in the contraction statement can instead have several coordinates and burst channels.
-/

@[expose] public section

namespace WantedExt.Biology.BurstyGeneExpressionWanted

open MeasureTheory ProbabilityTheory Filter Set
open LocalCommonReactionPathWanted (ReactionPath)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open scoped NNReal ENNReal Topology RealInnerProductSpace

noncomputable section

/-- Positive cell volumes. -/
abbrev Volume := Ioi (0 : ℝ)

/-- The concentration grid at volume `V`, including the empty cell. -/
def grid (V : Volume) : Set ℝ := range (fun n : ℕ => (n : ℝ) / V.val)

/-- Geometric continuation probability, with odds `V / b` for positive inverse scale `b`. -/
def continuation (b : ℝ) (V : Volume) : ℝ := V.val / (V.val + b)

/-- Generator on the grid. At `x = n/V` the death rate is `r n`, so the value of `f`
at a negative neighbour never matters. The zero-size burst contributes zero. -/
def chain (c : ℝ≥0 → ℝ≥0) (r b : ℝ) (V : Volume) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let p := continuation b V
  r * (V.val * x) * (f (x - 1 / V.val) - f x) + (c x.toNNReal : ℝ) *
    ∑' m : ℕ, p ^ m * (1 - p) * (f (x + (m : ℝ) / V.val) - f x)

/-- Limiting generator: linear decay and additive bursts of exponential rate `b`. -/
def limitGenerator (c : ℝ≥0 → ℝ≥0) (r b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -r * x * deriv f x + (c x.toNNReal : ℝ) *
    ∫ y, f (x + y) - f x ∂expMeasure b

/-- The scalar coordinate on the one-dimensional càdlàg path space. -/
def concentration (t : ℝ≥0) (ω : ReactionPath 1) : ℝ := ω t 0

/-- Canonical martingale problem for the restriction of `A` to `S`, with initial law `μ`.
Compactly supported continuously differentiable tests are restricted from the real line.
Measurability of evaluation is required, not postulated as an axiom about the J1 topology. -/
def Solves (S : Set ℝ) (A : (ℝ → ℝ) → ℝ → ℝ) (μ : ProbabilityMeasure ℝ)
    (P : ProbabilityMeasure (ReactionPath 1)) : Prop :=
  P.map (concentration 0) = μ ∧
  (∀ᵐ ω ∂(P : Measure (ReactionPath 1)), ∀ t, concentration t ω ∈ S) ∧
  ∃ h : ∀ t, StronglyMeasurable (concentration t),
    ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Martingale (fun t ω => f (concentration t ω) - f (concentration 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), A f (concentration s.toNNReal ω))
        (Filtration.natural concentration h) (P : Measure (ReactionPath 1))

/-- For every initial distribution on `S` there is a unique solution in law. Its paths
have only finitely many jumps up to each finite time, almost surely. -/
def WellPosed (S : Set ℝ) (A : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μ : Measure ℝ), x ∈ S) →
    ∃ P, Solves S A μ P ∧ (∀ Q, Solves S A μ Q → Q = P) ∧
      ∀ᵐ ω ∂(P : Measure (ReactionPath 1)), ∀ T : ℝ≥0,
        {t | t ≤ T ∧ ¬ContinuousAt ω.toFun t}.Finite

/-- A stationary initial distribution: the solution has this marginal at every time. -/
def Stationary (S : Set ℝ) (A : (ℝ → ℝ) → ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ P, Solves S A μ P ∧ ∀ t, P.map (concentration t) = μ

/-- Unique stationary laws at all volumes and in the limit, with weak convergence. -/
def StationaryFamily (c : ℝ≥0 → ℝ≥0) (r b : ℝ)
    (ν : Volume → ProbabilityMeasure ℝ) (π : ProbabilityMeasure ℝ) : Prop :=
  (∀ V μ, Stationary (grid V) (chain c r b V) μ ↔ μ = ν V) ∧
  (∀ μ, Stationary (Ici 0) (limitGenerator c r b) μ ↔ μ = π) ∧
  Tendsto ν atTop (𝓝 π)

/-- Unnormalized limiting stationary density on the positive half-line. -/
def weight (c : ℝ≥0 → ℝ≥0) (r b x : ℝ) : ℝ :=
  x⁻¹ * Real.exp (-b * x + r⁻¹ * ∫ y in (1 : ℝ)..x, (c y.toNNReal : ℝ) / y)

/-- The joint product and density formulas. The continuous law has no atom at zero. -/
def StationaryFormulas (c : ℝ≥0 → ℝ≥0) (r b : ℝ)
    (ν : Volume → ProbabilityMeasure ℝ) (π : ProbabilityMeasure ℝ) : Prop :=
  (∀ V, ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
    (ν V : Measure ℝ).real {(n : ℝ) / V.val} =
      a * continuation b V ^ n / n.factorial *
        ∏ k ∈ Finset.range n, ((c ((k : ℝ) / V.val).toNNReal : ℝ) / r + k)) ∧
  ∃ a : ℝ, 0 < a ∧ (π : Measure ℝ) = (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x => ENNReal.ofReal (a * weight c r b x))

/-- Vector concentrations in Euclidean norm. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d m : ℕ}

/-- The nonnegative concentration orthant. -/
def orthant (d : ℕ) : Set (State d) := {x | ∀ j, 0 ≤ x j}

/-- Probability of no burst by `t` along the deterministic trajectory from `x`. -/
def survival (φ : ℝ → State d → State d) (a : Fin m → State d → ℝ≥0)
    (x : State d) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, ∑ i, (a i (φ s x) : ℝ)))

/-- Transition probabilities of a burst process on the orthant. The trajectory before the
first jump solves the drift equation; conditioning on that jump adds a vector drawn from
the channel law and restarts for the remaining time. Only nonnegative times are used. -/
def IsBurstPDMP (F : State d → State d) (a : Fin m → State d → ℝ≥0)
    (μ : Fin m → ProbabilityMeasure (State d)) (K : Kernel (ℝ × State d) (State d)) : Prop :=
  IsMarkovKernel K ∧ (∀ i, ∀ᵐ z ∂(μ i : Measure (State d)), z ∈ orthant d) ∧
  ∃ φ : ℝ → State d → State d, ∀ x ∈ orthant d, φ 0 x = x ∧ ∀ t : ℝ, 0 ≤ t →
    φ t x ∈ orthant d ∧ HasDerivWithinAt (fun s => φ s x) (F (φ t x)) (Ici 0) t ∧
    (∀ᵐ y ∂K (t, x), y ∈ orthant d) ∧ ∀ B, MeasurableSet B →
      K (t, x) B = ENNReal.ofReal (survival φ a x t) * Measure.dirac (φ t x) B +
        ∫⁻ s in Ioc 0 t, ∑ i, ENNReal.ofReal (survival φ a x s * a i (φ s x)) *
          ∫⁻ z, K (t - s, φ s x + z) B ∂(μ i : Measure (State d))

/-- Marginal at time `t` from initial distribution `ρ`, by mixing the transition laws. -/
def Evolves (K : Kernel (ℝ × State d) (State d)) (t : ℝ)
    (ρ η : ProbabilityMeasure (State d)) : Prop :=
  ∀ B, MeasurableSet B → (η : Measure (State d)) B =
    ∫⁻ x, K (t, x) B ∂(ρ : Measure (State d))

/-- Invariance at every nonnegative time, among probability laws on the orthant. -/
def Invariant (K : Kernel (ℝ × State d) (State d)) (π : ProbabilityMeasure (State d)) : Prop :=
  (∀ᵐ x ∂(π : Measure (State d)), x ∈ orthant d) ∧ ∀ t : ℝ, 0 ≤ t → Evolves K t π π

/-- Exponential convergence in first Wasserstein distance for dissipative vector drift.
The Lipschitz penalty uses the mean *norm* of each jump. No moment restriction enters the
uniqueness assertion; the distance is extended-valued for arbitrary initial laws. -/
def ExponentialErgodicity : Prop :=
  ∀ (d m : ℕ) (F : State d → State d) (a : Fin m → State d → ℝ≥0)
    (μ : Fin m → ProbabilityMeasure (State d)) (K : Kernel (ℝ × State d) (State d))
    (L : Fin m → ℝ≥0) (r : ℝ),
    IsBurstPDMP F a μ K → (∀ i, LipschitzOnWith (L i) (a i) (orthant d)) →
    (∀ i, Integrable (fun z => ‖z‖) (μ i : Measure (State d))) →
    (∀ x ∈ orthant d, ∀ y ∈ orthant d, ⟪F x - F y, x - y⟫ ≤ -r * ‖x - y‖ ^ 2) →
    let gap := r - ∑ i, (L i : ℝ) * ∫ z, ‖z‖ ∂(μ i : Measure (State d))
    0 < gap → ∃ π, Invariant K π ∧ (∀ η, Invariant K η → η = π) ∧
      Integrable (fun z => ‖z‖) (π : Measure (State d)) ∧
      ∀ ρ η : ProbabilityMeasure (State d), (∀ᵐ x ∂(ρ : Measure (State d)), x ∈ orthant d) →
        ∀ t : ℝ, 0 ≤ t → Evolves K t ρ η →
          wasserstein 1 η π ≤ wasserstein 1 ρ π * ENNReal.ofReal (Real.exp (-gap * t))

/-- For nonnegative Lipschitz feedback `c`, degradation rate `r ≥ 0` and inverse burst scale
`b > 0`, take geometric bursts of mean `V/b` in volume `V`. Both the concentration chain and
the exponential-jump limit have well-posed, nonexplosive martingale problems. Weak convergence
of initial laws implies weak convergence of the path laws in the Skorokhod J1 topology.

If `r > L/b` for Lipschitz bound `L` and `c 0 > 0`, the unique stationary laws converge weakly;
the grid masses and limiting density are given by `StationaryFormulas`. For constant positive
rate `u` and positive degradation they are negative binomial with shape `u/r` and success
probability `1 - V/(V+b)`, and Gamma with shape `u/r` and rate `b`, respectively.

In any dimension, for additive bursts with finite first moments and Lipschitz rates on the
orthant, if the dissipativity constant exceeds the sum of the rate Lipschitz bounds times the
corresponding mean jump norms, there is a unique stationary law. It has finite first moment.
At time `t` the first Wasserstein distance to it is at most the initial distance multiplied
by `exp (-gap * t)`, as in `ExponentialErgodicity`.

Source: ATLAS, *Bursty gene expression: Markov chain to PDMP limit and stationary laws*,
parts 1–4. That page credits [X. Chen and C. Jia, *Limit theorems for generalized
density-dependent Markov chains and bursty stochastic gene regulatory networks*
(Theorems 3.2–3.5, §4, Theorems 4.1, 4.2, 4.5, Corollary 4.4 and Theorem 5.1)][chenJia2020bursts]
(not read; unverified). The normalization and jump norms follow the ATLAS page. -/
theorem_wanted bursty_gene_expression :
    (∀ (c : ℝ≥0 → ℝ≥0) (L : ℝ≥0) (r b : ℝ), LipschitzWith L c → 0 ≤ r → 0 < b →
      (∀ V, WellPosed (grid V) (chain c r b V)) ∧ WellPosed (Ici 0) (limitGenerator c r b) ∧
      (∀ (ν : Volume → ProbabilityMeasure ℝ) (π : ProbabilityMeasure ℝ)
          (P : Volume → ProbabilityMeasure (ReactionPath 1))
          (Q : ProbabilityMeasure (ReactionPath 1)),
        (∀ V, Solves (grid V) (chain c r b V) (ν V) (P V)) →
        Solves (Ici 0) (limitGenerator c r b) π Q → Tendsto ν atTop (𝓝 π) →
        Tendsto P atTop (𝓝 Q)) ∧
      ((L : ℝ) / b < r → 0 < c 0 → ∃ ν π,
        StationaryFamily c r b ν π ∧ StationaryFormulas c r b ν π) ∧
      (∀ u : ℝ≥0, 0 < u → (∀ x, c x = u) → 0 < r → ∃ ν π,
        StationaryFamily c r b ν π ∧
        (∀ V (n : ℕ), (ν V : Measure ℝ).real {(n : ℝ) / V.val} =
          negBinomialPMF (u / r) (1 - continuation b V) n) ∧
        (π : Measure ℝ) = gammaMeasure (u / r) b)) ∧
    ExponentialErgodicity

end

end WantedExt.Biology.BurstyGeneExpressionWanted
