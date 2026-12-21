/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Order.Filter.Extr

/-!
# Potential-driven diffusion fitted to unpaired cell snapshots

`snapshotLaw` is the empirical law of a snapshot of cells, `DiffusionSimulation` holds the data of
a simulation, `ModelsPotential` states the conditions under which those data simulate the
diffusion driven by a potential, and `fittingLoss` is the Wasserstein loss of a potential.
`fittingLossMinimizers` is the set of potentials of a class that minimize that loss over the
class, for arbitrary observed and predicted laws, and `fittedPotentials` is that set for the
empirical laws of the snapshots and the laws the simulations predict.

## Main definitions

* `fittingLossMinimizers`: the potentials of a class that minimize the fitting loss over it.
* `fittedPotentials`: the potentials fitted to unpaired single-cell time series.

## Implementation notes

* The declarations taken from the wanted module keep their names, namespace, statements and
  docstrings, so that their pages stay linked.
* `fittedPotentials` is `fittingLossMinimizers` applied to the empirical laws of the snapshots and
  to the simulated laws, so its defining law holds by `Iff.rfl`. Of its hypotheses it uses only
  that every snapshot is nonempty, which the empirical laws need, and it keeps the others from the
  wanted statement.
* `CellState` and the fields of `DiffusionSimulation` carry no docstring and get no page;
  comments say what they are.
-/

@[expose] public section

namespace WantedExt.Biology.PotentialDiffusionFittingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal NNReal

-- The state space `ℝᵏ` of a cell, with the Euclidean distance.
@[nolint docBlame]
abbrev CellState (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The empirical probability distribution `(1/m) ∑_{j<m} δ_{x_j}` of a nonempty cell snapshot
`x₀, …, x_{m-1}`. -/
noncomputable def snapshotLaw (k m : ℕ) (x : ℕ → CellState k) (hm : 0 < m) :
    ProbabilityMeasure (CellState k) :=
  ⟨empiricalLaw x m, isProbabilityMeasure_empiricalLaw x hm⟩

/-- The data of a simulation: a path `X` and a Brownian motion `W` in `ℝᵏ`, indexed by time
`t ≥ 0`, and for each observation interval `i` the noises `Zᵢʳ`, the numerical trajectory `Yᵢʳ`
and the predicted law at the end of the interval. `ModelsPotential` states the conditions on these
fields; this structure holds the raw data. -/
structure DiffusionSimulation (k n : ℕ) (Ω : Type*) where
  path : ℝ≥0 → Ω → CellState k
  brownian : ℝ≥0 → Ω → CellState k
  noise : Fin n → ℕ → Ω → CellState k
  trajectory : Fin n → ℕ → Ω → CellState k
  predicted : Fin n → ProbabilityMeasure (CellState k)

-- The fields are introduced by the docstring of `DiffusionSimulation`.
attribute [nolint docBlame] DiffusionSimulation.path DiffusionSimulation.brownian
  DiffusionSimulation.noise DiffusionSimulation.trajectory DiffusionSimulation.predicted

/-- The potential `Ψ` drives the diffusion `dX = -∇Ψ(X) dt + √(2σ²) dW` and its Euler–Maruyama
simulation. `Ψ` is differentiable. The path `X` is measurable at each time and almost surely
continuous, and almost surely, for every `t ≥ 0`, the drift is integrable on `[0, t]` and
`X(t) = X(0) - ∫₀ᵗ ∇Ψ(X(s)) ds + √(2σ²) W(t)`, where the coordinates of `W` are independent
standard Brownian motions in the Euclidean orthonormal coordinate system, `W` is independent of
`X(0)`, and `X(0)` has law `observed 0`. On the interval from `tᵢ` to `tᵢ₊₁` the simulation starts
from `Yᵢ⁰` with law `observed i`, independent of independent standard Gaussians `Zᵢ⁰, Zᵢ¹, …`, and
takes `stepsᵢ` steps `Yᵢʳ⁺¹ = Yᵢʳ - Δtᵢ ∇Ψ(Yᵢʳ) + √(2σ²Δtᵢ) Zᵢʳ` with
`Δtᵢ = (tᵢ₊₁ - tᵢ) / stepsᵢ`; `predicted i` is the law of `Yᵢ^(stepsᵢ)`. -/
def ModelsPotential (k n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (Ψ : CellState k → ℝ) (σ : ℝ)
    (time : Fin (n + 1) → ℝ≥0) (steps : Fin n → ℕ)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (model : DiffusionSimulation k n Ω) : Prop :=
  Differentiable ℝ Ψ ∧
  (∀ t, AEMeasurable (model.path t) P) ∧
  (∀ᵐ ω ∂P, Continuous (fun t => model.path t ω)) ∧
  (∀ c : Fin k, IsBrownianReal (fun t ω => model.brownian t ω c) P) ∧
  iIndepFun (fun c : Fin k => fun ω t => model.brownian t ω c) P ∧
  IndepFun (model.path 0) (fun ω t => model.brownian t ω) P ∧
  HasLaw (model.path 0) (observed 0 : Measure (CellState k)) P ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => -gradient Ψ (model.path s.toNNReal ω))
      volume 0 (t : ℝ) ∧
    model.path t ω = model.path 0 ω +
      (∫ s in (0 : ℝ)..(t : ℝ), -gradient Ψ (model.path s.toNNReal ω)) +
      Real.sqrt (2 * σ ^ 2) • model.brownian t ω) ∧
  (∀ i, iIndepFun (model.noise i) P) ∧
  (∀ i r, HasLaw (model.noise i r) (stdGaussian (CellState k)) P) ∧
  (∀ i, IndepFun (model.trajectory i 0) (fun ω r => model.noise i r ω) P) ∧
  (∀ i, HasLaw (model.trajectory i 0) (observed i.castSucc : Measure (CellState k)) P) ∧
  (∀ i r, r < steps i → ∀ᵐ ω ∂P,
    let Δt : ℝ := ((time i.succ : ℝ) - (time i.castSucc : ℝ)) / steps i
    model.trajectory i (r + 1) ω = model.trajectory i r ω +
      Δt • (-gradient Ψ (model.trajectory i r ω)) +
      Real.sqrt (2 * σ ^ 2 * Δt) • model.noise i r ω) ∧
  (∀ i, HasLaw (model.trajectory i (steps i))
    (model.predicted i : Measure (CellState k)) P)

/-- The loss `∑ᵢ₌₁ⁿ W₂(ρ̂(tᵢ), ρ_Ψ(tᵢ))² + τ ∑ⱼ Ψ(xⱼ) / σ²`, as an extended real: for each of
the `n` observation times after the initial snapshot, the squared quadratic Wasserstein distance
between the observed law `ρ̂(tᵢ)` and the law `ρ_Ψ(tᵢ)` predicted from the previous time, plus
`τ / σ²` times the sum of `Ψ` over the cells `xⱼ` of the final snapshot. An infinite transport
cost gives `+∞`. -/
noncomputable def fittingLoss (k n : ℕ) (σ τ : ℝ)
    (count : Fin (n + 1) → ℕ) (cells : Fin (n + 1) → ℕ → CellState k)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (predicted : (CellState k → ℝ) → Fin n → ProbabilityMeasure (CellState k))
    (Ψ : CellState k → ℝ) : EReal :=
  (∑ i : Fin n, (wasserstein 2 (observed i.succ) (predicted Ψ i) ^ 2).toEReal) +
    ((τ * ∑ j ∈ Finset.range (count (Fin.last n)),
      Ψ (cells (Fin.last n) j) / σ ^ 2 : ℝ) : EReal)

/-- **Potentials minimizing the Wasserstein fitting loss.** Let $k$ and $n$ be natural numbers,
$\sigma, \tau \in \mathbb{R}$, $m_0, \dots, m_n$ natural numbers, $x_{i,j} \in \mathbb{R}^k$
points for $i = 0, \dots, n$ and $j \in \mathbb{N}$, $\hat\rho_0, \dots, \hat\rho_n$ probability
measures on $\mathbb{R}^k$, and, for each potential $\Psi : \mathbb{R}^k \to \mathbb{R}$,
probability measures $\rho_\Psi(1), \dots, \rho_\Psi(n)$ on $\mathbb{R}^k$, where $\mathbb{R}^k$
carries the Euclidean distance. For a set $K$ of potentials, this is the set of $\Psi \in K$ with
$L(\Psi) \le L(\Phi)$ for every $\Phi \in K$, where

$$
L(\Psi) = \sum_{i=1}^{n} W_2\big(\hat\rho_i, \rho_\Psi(i)\big)^2 +
\tau \sum_{j < m_n} \frac{\Psi(x_{n,j})}{\sigma^2}.
$$

The loss $L$ takes values in the extended reals: $W_2$ is the quadratic Wasserstein distance,
with values in $[0, \infty]$, so that $L(\Psi) = +\infty$ when a transport cost is infinite, and
$\Psi(x_{n,j})/\sigma^2$ is read as $0$ when $\sigma = 0$.

Source: derived here, by restating the fitted potentials of the page "Potential-driven diffusion
fitted to single-cell time series by a Wasserstein loss" for arbitrary laws, without its
assumptions on the observations and the simulations. -/
def fittingLossMinimizers (k n : ℕ) (σ τ : ℝ)
    (count : Fin (n + 1) → ℕ) (cells : Fin (n + 1) → ℕ → CellState k)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (predicted : (CellState k → ℝ) → Fin n → ProbabilityMeasure (CellState k))
    (K : Set (CellState k → ℝ)) : Set (CellState k → ℝ) :=
  {Ψ | Ψ ∈ K ∧ IsMinOn (fittingLoss k n σ τ count cells observed predicted) K Ψ}

-- The value is `fittingLossMinimizers`, applied to the empirical laws of the snapshots and to the
-- simulated laws; it uses none of the hypotheses below except `hcount`, nor `P`, `PObs`, `time`,
-- `steps` and `ρ`, all kept verbatim from the wanted statement.
set_option linter.unusedVariables false in
/-- Define the set of potentials fitted to unpaired single-cell time series by
potential-driven diffusion and a squared quadratic Wasserstein loss, with entropic
weight `τ ≥ 0` and final-time regularizer `τ ∑ⱼ Ψ(xⱼ) / σ²`.

The observations have only specified time marginals; no cross-time cell pairing is used.
Time zero is the initial snapshot, followed by `n ≥ 1` (`hn`) strictly increasing observation
times.
Nonempty snapshots, positive numerical step counts, nonzero noise variance, and
differentiability make the empirical laws, time steps, denominator, and gradient meaningful.
`ModelsPotential` records both the continuous SDE and the numerical simulation; it does
not identify an Euler–Maruyama approximation with the exact diffusion law.

This is a definition of the fitting criterion, with membership in the admissible class
required separately from `IsMinOn`. It asserts no existence or uniqueness of a minimizer.
The extended real objective agrees with the stated real objective when transport costs
are finite, and retains positive infinity otherwise.

Source: G. H. T. Yeo, S. D. Saksena and D. K. Gifford, "Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions",
Nature Communications 12 (2021), Methods, Equations (1)–(3),
https://doi.org/10.1038/s41467-021-23518-w. -/
@[nolint unusedArguments]
public noncomputable def fittedPotentials (k n : ℕ) (hn : 0 < n)
    (Ω ΩObs : Type*) [MeasurableSpace Ω] [MeasurableSpace ΩObs]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PObs : Measure ΩObs) [IsProbabilityMeasure PObs]
    (σ τ : ℝ) (hσ : 0 < σ ^ 2) (hτ : 0 ≤ τ)
    (time : Fin (n + 1) → ℝ≥0) (htime : StrictMono time) (htimeZero : time 0 = 0)
    (steps : Fin n → ℕ) (hsteps : ∀ i, 0 < steps i)
    (count : Fin (n + 1) → ℕ) (hcount : ∀ i, 0 < count i)
    (ρ : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (samples : Fin (n + 1) → ℕ → ΩObs → CellState k) (ωObs : ΩObs)
    (hsamples : ∀ i j, j < count i → HasLaw (samples i j) (ρ i : Measure (CellState k)) PObs)
    (K : Set (CellState k → ℝ))
    (model : (CellState k → ℝ) → DiffusionSimulation k n Ω)
    (hmodel : ∀ Ψ ∈ K, ModelsPotential k n Ω P Ψ σ time steps
      (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i)) (model Ψ)) :
    { fitted : Set (CellState k → ℝ) // ∀ Ψ, Ψ ∈ fitted ↔
      Ψ ∈ K ∧ IsMinOn
        (fittingLoss k n σ τ count (fun i j => samples i j ωObs)
          (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i))
          (fun Ψ i => (model Ψ).predicted i)) K Ψ } :=
  ⟨fittingLossMinimizers k n σ τ count (fun i j => samples i j ωObs)
    (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i))
    (fun Ψ i => (model Ψ).predicted i) K, fun _ => Iff.rfl⟩

end WantedExt.Biology.PotentialDiffusionFittingWanted
