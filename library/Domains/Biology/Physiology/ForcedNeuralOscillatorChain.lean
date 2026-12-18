/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

@[expose] public noncomputable section

namespace WantedExt.Biology.ForcedNeuralOscillatorChainWanted

/-- Predecessor activity, with zero at the rostral end. Lean index `0` represents
source oscillator `1`; Lean index `i` represents source oscillator `i.val + 1`. -/
def predecessor {N : ℕ} (x : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  if 0 < i.val then
    x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ t
  else 0

set_option linter.unusedVariables false in
/-- **Forced neural oscillator chain.** Construct the solution predicate of the
initial-value problem on `[0,T]` for `N ≥ 1` rostrally ordered oscillators, with
supplied continuous excitatory and inhibitory inputs. The time constants are
positive and `0 < θo < 1`; every other coefficient is an arbitrary fixed real.

The shifted responses are
`σ(z) = 1 / (1 + exp (-λ * (z - φ))) - 1 / (1 + exp (λ * φ))` for each population.
Here `Real.sigmoid x = 1 / (1 + exp (-x))`, so the baseline argument is `-λ * φ`.
The activation response is `(1 - θo + (1 - θo) * tanh (gθ * z)) / 2`.
Solutions are continuously differentiable on `[0,T]`; `derivWithin` uses the
right derivative at zero and the left derivative at `T`. Their initial values
are `E = I = 0` and `θ = 1`. The rostral oscillator has no predecessor input.

This specifies the neural subsystem with supplied forcing. The source derives
that forcing from mechanosensory feedback; spatial interpolation and fluid
equations or boundary conditions are outside this definition.

Source: G. Elisha, S. Halder, X. Liu, D. A. Carlson, P. J. Kahrilas,
J. E. Pandolfino and N. A. Patankar, "Modeling based insights into mechanical
dysfunction in esophageal motility disorders", PLOS Computational Biology
21(12) (2025), e1013778, published version, Methods, "Neural circuitry",
Eqs. (4)–(6), Eq. (8) and the following activation response; "Initial and
boundary conditions", Eq. (17) and the rostral `b = d = 0` convention.
https://doi.org/10.1371/journal.pcbi.1013778 -/
def forcedNeuralOscillatorChain (N : ℕ) (hN : 1 ≤ N)
    (T : ℝ) (hT : 0 < T) (τE τI τθ : ℝ)
    (hτE : 0 < τE) (hτI : 0 < τI) (hτθ : 0 < τθ)
    (θo : ℝ) (hθo : 0 < θo ∧ θo < 1)
    (a b c d e f lambdaE lambdaI φE φI gθ Ehat : ℝ)
    (SE SI : Fin N → ℝ → ℝ)
    (hSE : ∀ i, ContinuousOn (SE i) (Set.Icc 0 T))
    (hSI : ∀ i, ContinuousOn (SI i) (Set.Icc 0 T)) :
    let σE := fun z => Real.sigmoid (lambdaE * (z - φE)) - Real.sigmoid (-lambdaE * φE)
    let σI := fun z => Real.sigmoid (lambdaI * (z - φI)) - Real.sigmoid (-lambdaI * φI)
    let σθ := fun z => (1 - θo + (1 - θo) * Real.tanh (gθ * z)) / 2
    {isSolution : (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → Prop //
      ∀ E I θ, isSolution E I θ ↔
        (∀ i, ContDiffOn ℝ 1 (E i) (Set.Icc 0 T) ∧
          ContDiffOn ℝ 1 (I i) (Set.Icc 0 T) ∧
          ContDiffOn ℝ 1 (θ i) (Set.Icc 0 T)) ∧
        (∀ i t, t ∈ Set.Icc 0 T →
          τE * derivWithin (E i) (Set.Icc 0 T) t =
            -E i t + (1 - E i t) *
              σE (a * E i t + b * predecessor E i t -
                e * I i t - d * predecessor I i t + SE i t) ∧
          τI * derivWithin (I i) (Set.Icc 0 T) t =
            -I i t + (1 - I i t) * σI (c * E i t - f * I i t + SI i t) ∧
          τθ * derivWithin (θ i) (Set.Icc 0 T) t =
            1 - θ i t - σθ (E i t - Ehat)) ∧
        (∀ i, E i 0 = 0 ∧ I i 0 = 0 ∧ θ i 0 = 1)} :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.ForcedNeuralOscillatorChainWanted
