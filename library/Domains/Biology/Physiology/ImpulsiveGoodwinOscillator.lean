/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Continuously forced impulsive Goodwin oscillator

The impulsive Goodwin oscillator of testosterone regulation with a continuous exogenous
testosterone input. The state is a vector of `Concentrations` (GnRH, LH and testosterone),
`realState` reads it as a real vector, and `A`, `B`, `C` and `D` are the system, pulse, output
and input matrices of the model.

## Main definitions

* `continuouslyForcedImpulsiveGoodwinOscillator`: the solution predicate of the model, on
  trajectories, firing times and pulse weights with an initial time and state, together with
  its characterization. The predicate is defined as the conjunction that its characterization
  states, so the characterization holds by `Iff.rfl`.

Source: A. Medvedev, P. Mattsson, Z. T. Zhusubaliyev and V. Avrutin,
"Nonlinear dynamics and entrainment in a continuously forced pulse-modulated model of
testosterone regulation", Nonlinear Dynamics 94(2) (2018), 1165–1181,
Sections 2.1–2.2, Eqs. (1)–(8), https://doi.org/10.1007/s11071-018-4416-6.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace WantedExt.Biology.ImpulsiveGoodwinOscillatorWanted

/-- States of the model: functions from `Fin 3` to the nonnegative reals `ℝ≥0`;
coordinates 0, 1 and 2 are the GnRH, LH and testosterone concentrations. -/
def Concentrations := Fin 3 → ℝ≥0

/-- Real vector coordinates for differentiation and one-sided limits. -/
def realState (x : Concentrations) : Fin 3 → ℝ := fun i => x i

def A (b₁ b₂ b₃ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-b₁, 0, 0; g₁, -b₂, 0; 0, g₂, -b₃]

def B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]

def C : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]

def D : Matrix (Fin 3) (Fin 1) ℝ := C.transpose

-- The signs of the rates, the continuity and sign of the input, and the continuity,
-- monotonicity and bounds of the modulation functions are hypotheses of the model; the
-- solution predicate does not use them.
set_option linter.unusedVariables false in
/-- The continuously forced impulsive Goodwin oscillator, specified as a predicate on
concentration trajectories, firing times and pulse weights, with initial time and state.
The elimination constants are positive, the stimulation gains are nonnegative, and the
exogenous testosterone input is continuous and nonnegative. Both modulation functions are
continuous on all of ℝ and have uniform positive lower bounds and finite upper bounds;
frequency modulation is nondecreasing and amplitude modulation is nonincreasing.

Between pulses the real state satisfies `ẋ = A x + D β`. At a firing time its left limit
is the pre-pulse state and its right limit is that state plus `λ B`; the next firing time
and weight depend on the pre-pulse testosterone concentration. We choose the left-continuous
representative at firing times, including the initial pre-pulse state. Nonnegative
concentrations specify the candidate state space, without asserting forward invariance.
Setting `β = fun _ => 0` gives the autonomous impulsive Goodwin oscillator.

Source: A. Medvedev, P. Mattsson, Z. T. Zhusubaliyev and V. Avrutin,
"Nonlinear dynamics and entrainment in a continuously forced pulse-modulated model of
testosterone regulation", Nonlinear Dynamics 94(2) (2018), 1165–1181,
Sections 2.1–2.2, Eqs. (1)–(8), https://doi.org/10.1007/s11071-018-4416-6. -/
def continuouslyForcedImpulsiveGoodwinOscillator
    (b₁ b₂ b₃ g₁ g₂ : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (β Φ F : ℝ → ℝ)
    (hβContinuous : Continuous β) (hβNonneg : ∀ t : ℝ, 0 ≤ β t)
    (hΦContinuous : Continuous Φ) (hΦMonotone : Monotone Φ)
    (hΦBounds : ∃ l u : ℝ, 0 < l ∧ ∀ z : ℝ, l ≤ Φ z ∧ Φ z ≤ u)
    (hFContinuous : Continuous F) (hFAntitone : Antitone F)
    (hFBounds : ∃ l u : ℝ, 0 < l ∧ ∀ z : ℝ, l ≤ F z ∧ F z ≤ u) :
    { isSolution : ℝ → Concentrations → (ℝ → Concentrations) →
        (ℕ → ℝ) → (ℕ → ℝ) → Prop //
      ∀ (t₀ : ℝ) (x₀ : Concentrations) (x : ℝ → Concentrations)
          (τ weights : ℕ → ℝ),
        isSolution t₀ x₀ x τ weights ↔
          τ 0 = t₀ ∧ x t₀ = x₀ ∧
          (∀ t : ℝ, t₀ < t → (∀ k : ℕ, t ≠ τ k) →
            HasDerivAt (fun s => realState (x s))
              ((A b₁ b₂ b₃ g₁ g₂).mulVec (realState (x t)) + D.mulVec ![β t]) t) ∧
          (∀ k : ℕ,
            Tendsto (fun t => realState (x t)) (𝓝[<] (τ k))
              (𝓝 (realState (x (τ k)))) ∧
            Tendsto (fun t => realState (x t)) (𝓝[>] (τ k))
              (𝓝 (realState (x (τ k)) + B.mulVec ![weights k]))) ∧
          (∀ k : ℕ, τ (k + 1) = τ k + Φ ((C.mulVec (realState (x (τ k)))) 0)) ∧
          (∀ k : ℕ, weights k = F ((C.mulVec (realState (x (τ k)))) 0)) } :=
  ⟨_, fun _ _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.ImpulsiveGoodwinOscillatorWanted
