/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary
public import WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

/-! # Stationary infection counts in the logistic SIS chain with restart at zero -/

@[expose] public section

open Filter Topology ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SISLogisticRestart

/-- Normalised birth–death weight of `k` infected individuals in a population of size `M`.
For positive rates, this is the stationary mass of the logistic SIS chain with downward rate
`α i` and upward rate `β i (M - i) / M` at positive counts `i`. In this variant, an external
infection enters at rate `ε` only at zero and only when the population is nonempty. The
normalising sum includes the weight `1` at zero.

Source: For the chain that adds `ε` to the infection rate at every state, see
[A. H. Nzokem, *SIS Epidemic Model: Birth-and-Death Markov Chain Approach*
(§3, construction of `θ_i` and `π_M`) (not read; unverified)][nzokem2021sis]. -/
noncomputable def stationaryMass (α β ε : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ 0 < M then
      if j = 0 then -ε else if j.val = 1 then ε else 0
    else SISLogisticExtinctionTimeWanted.sisRateMatrix M β α i j
  let w := finiteBirthDeathWeight Q
  w k / ∑ j, w j

/-- Fix a death rate `α > 0`, a transmission rate `β` with `R = β / α > 1`, and an external
infection rate `ε > 0` acting only at zero. For `X` of law `Poisson(M/R)`, the ratio of the
stationary mass at `k` to `((R-1)/R) (M/k) P(X = M-k)` tends to one uniformly over `1 ≤ k ≤ M`
as `M → ∞`. The conditional mean of `M/(M-X)` given `X < M` tends to `R/(R-1)`.
For the full stationary law, including zero, centring at `(1-1/R) M` and scaling by `√(M/R)`
gives convergence of the distribution function to that of the standard normal at every real `z`.

Source: The stationary limits for this restart-at-zero variant follow by adapting the argument
for the different chain that adds `ε` to the infection rate at every state in
[A. H. Nzokem, *SIS Epidemic Model: Birth-and-Death Markov Chain Approach*
(§3, Corollary 3.3 and Theorems 3.9 and 3.10) (not read; unverified)][nzokem2021sis].
Here `ε` cancels when the positive-count weights are normalised among themselves, and the
mass at zero tends to zero. -/
theorem_wanted stationaryMass_poisson_and_normal_limit (α β ε : ℝ)
    (hα : 0 < α) (hR : 1 < β / α) (hε : 0 < ε) :
    let R := β / α
    let p := fun M x : ℕ => (poissonMeasure (Real.toNNReal (M / R))).real {x}
    let π := stationaryMass α β ε
    (∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ k : Fin (M + 1), 0 < k.val →
      |π M k / ((R - 1) / R * (M / (k.val : ℝ)) * p M (M - k.val)) - 1| < δ) ∧
    Tendsto (fun M : ℕ =>
      (∑ x ∈ Finset.range M, (M : ℝ) / ((M : ℝ) - x) * p M x) /
        ∑ x ∈ Finset.range M, p M x) atTop (𝓝 (R / (R - 1))) ∧
    ∀ z : ℝ, Tendsto (fun M : ℕ =>
      ∑ k : Fin (M + 1) with ((k.val : ℝ) - (1 - 1 / R) * M) / Real.sqrt (M / R) ≤ z,
        π M k) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic z)))

end WantedExt.Biology.Epidemiology.SISLogisticRestart
