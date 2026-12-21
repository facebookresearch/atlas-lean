/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/NoiselessRegression.lean`, lines 16–96 (OpenAI, `openai/math`):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
The source file has no separate copyright notice. The project is licensed under Apache-2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: Anonymous (source file history).
Adapted portions: the seeded learner data, its run recurrence over natural times, terminal tag
and estimate, the five admissibility conditions, and the fixed-signal and uniform-prior success
masses.
-/

module

public import MathlibExt.Probability.FiniteKernelLearner

/-!
# Seeded finite-state noiseless Gaussian learners

Deterministic seeded rules, terminal tags, completed measurability and angular-success masses.
-/

public section

open MeasureTheory
open MathlibExt.Probability FiniteKernelLearner
open scoped ENNReal RealInnerProductSpace

namespace MathlibExt.Probability.SeededFiniteStateNoiselessGaussianLearner

/-- Deterministic rules conditional on a seed, with natural-number terminal times. -/
structure Learner (d M T : ℕ) (Ω : Type*) where
  initialChoice : Ω → Action M
  transition : ℕ → Ω → State M → Observation d → Action M
  output : ℕ → Ω → State M → UnitSphere d

/-- An active state or a permanently tagged terminal state. -/
abbrev RunStatus (M : ℕ) := State M ⊕ (ℕ × State M)

/-- Interpret the initial stop bit before reading any rows. -/
def start {d M T : ℕ} {Ω : Type*} (L : Learner d M T Ω) (ω : Ω) : RunStatus M :=
  let a := L.initialChoice ω
  if a.1 then .inr (0, a.2) else .inl a.2

/-- Read rows in order with their exact labels; retain every stopped time and state. -/
noncomputable def run {d M T : ℕ} {Ω : Type*} (L : Learner d M T Ω)
    (s : UnitSphere d) (ω : Ω) (x : Rows d T) : ℕ → RunStatus M
  | 0 => start L ω
  | n + 1 =>
    match run L s ω x n with
    | .inr done => .inr done
    | .inl state =>
      if hn : n < T then
        let row := x ⟨n, hn⟩
        let a := L.transition (n + 1) ω state (row, ⟪row, s.val⟫)
        if a.1 then .inr (n + 1, a.2) else .inl a.2
      else .inl state

/-- Tag a still-active state with the horizon and preserve an earlier terminal tag. -/
noncomputable def terminal {d M T : ℕ} {Ω : Type*} (L : Learner d M T Ω)
    (s : UnitSphere d) (ω : Ω) (x : Rows d T) : ℕ × State M :=
  match run L s ω x T with
  | .inl state => (T, state)
  | .inr done => done

/-- The unit-vector estimate determined by the seed and terminal time and state. -/
noncomputable def estimate {d M T : ℕ} {Ω : Type*} (L : Learner d M T Ω)
    (s : UnitSphere d) (ω : Ω) (x : Rows d T) : UnitSphere d :=
  let a := terminal L s ω x
  L.output a.1 ω a.2

/-- Completed-rule measurability and the two separate noiseless-experiment conditions. -/
structure Admissible {d M T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : Learner d M T Ω) (ρ : Measure Ω) : Prop where
  initialChoice : AEMeasurable L.initialChoice ρ
  transition : ∀ t a, AEMeasurable (fun z : Ω × Observation d =>
    L.transition t z.1 a z.2) (ρ.prod (observationReference d))
  output : ∀ t a, AEMeasurable (fun ω => L.output t ω a) ρ
  fixed_experiment : ∀ s, AEMeasurable (fun z : Ω × Rows d T =>
    estimate L s z.1 z.2) (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
  uniform_experiment : AEMeasurable
    (fun z : UnitSphere d × (Ω × Rows d T) => estimate L z.1 z.2.1 z.2.2)
    ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))

/-- Angular-success mass for a fixed unit signal, with independent seed and Gaussian rows. -/
noncomputable def success {d M T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : Learner d M T Ω) (ρ : Measure Ω) (ε : ℝ) (s : UnitSphere d) : ℝ≥0∞ :=
  (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
    {z | angularError (estimate L s z.1 z.2) s ≤ ε}

/-- Angular-success mass for independent spherical signal, seed and Gaussian rows. -/
noncomputable def uniformSuccess {d M T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : Learner d M T Ω) (ρ : Measure Ω) (ε : ℝ) : ℝ≥0∞ :=
  ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))
    {z | angularError (estimate L z.1 z.2.1 z.2.2) z.1 ≤ ε}

/-- The admissible learner set and both angular-success functions, with their specifications. -/
structure LearnerSpecification (d M T : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (ρ : Measure Ω) where
  learners : Set (Learner d M T Ω)
  fixedSuccess : Learner d M T Ω → ℝ → UnitSphere d → ℝ≥0∞
  sphereSuccess : Learner d M T Ω → ℝ → ℝ≥0∞
  learners_spec : ∀ L, L ∈ learners ↔ Admissible L ρ
  fixedSuccess_spec : ∀ L ε s, fixedSuccess L ε s = success L ρ ε s
  sphereSuccess_spec : ∀ L ε, sphereSuccess L ε = uniformSuccess L ρ ε

/-- **Seeded finite-state noiseless Gaussian learners.** The bundle specifies exactly the rules
with `2 ^ M` states and horizon `T` that are admissible under an arbitrary probability seed
law `ρ`, together with their fixed-signal and sphere-prior angular-success masses.
Initialization may stop at time zero; each subsequent action consumes the next row and its
label `⟪row, s⟫`, and a stop permanently records its time and destination state.
An active state at the horizon is tagged with `T`. Outputs are unit vectors determined by
seed, terminal time and state.

Admissibility requires a.e. measurability of initialization and each time/state output under
`ρ`, and of each time/state transition under seed times Gaussian-row times Lebesgue-label
reference measure. This reference is not the noiseless observation law. The estimate must
also be a.e. measurable for every fixed signal under seed–rows and jointly under
sphere–(seed–rows). The row law is the independent product of standard Gaussians; `sphereLaw`
is normalized spherical volume. As in the source, dimension zero is allowed and its sphere
law is zero. For every real radius `ε`, `fixedSuccess_spec` and `sphereSuccess_spec` specify
the corresponding event masses for `Real.arccos ⟪estimate, signal⟫ ≤ ε`.

Source: OpenAI, `NoiselessRegression.lean`, lines 16–96:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NoiselessRegression.lean#L16-L96
-/
noncomputable def admissibleLearners (d M T : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] : LearnerSpecification d M T Ω ρ where
  learners := {L | Admissible L ρ}
  fixedSuccess L ε s := success L ρ ε s
  sphereSuccess L ε := uniformSuccess L ρ ε
  learners_spec _ := Iff.rfl
  fixedSuccess_spec _ _ _ := rfl
  sphereSuccess_spec _ _ := rfl

end MathlibExt.Probability.SeededFiniteStateNoiselessGaussianLearner
