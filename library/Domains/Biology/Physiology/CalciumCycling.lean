/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Logic.Function.Iterate

/-! # Iterated map model of calcium cycling

The two-dimensional calcium-cycling map `WantedExt.Biology.CalciumCyclingWanted.iteratedMap` of a
periodically paced ventricular myocyte, bundled with its update rule and the calcium balance of
its iterates, together with its parameter structure and the load-dependent terms it is built
from. The declarations keep the full names under which they were stated with the wanted
definition, so their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.CalciumCyclingWanted

/-- Parameters of the calcium-cycling map `iteratedMap` for a periodically paced ventricular
myocyte: the number `N_T` of calcium release units and the number `M` of neighbours that can recruit
a unit (natural numbers), then the real numbers `T` (pacing period), `α₀`, `γ₀` (amplitudes of the
primary-spark and recruitment probabilities), `l_α`, `l_γ` (their half-value loads), `s_α`, `s_γ`
(their slope parameters), `T_β`, `τ_β` (half-value period and slope parameter of the
refractoriness), `τ_r` (restitution time constant), `l_nadir` (nadir load), `v`, `κ` (SERCA activity
and half-activation constant) and `σ` (background uptake), in field order. No field is constrained
here; `Admissible` states the restrictions. -/
structure Parameters where
  totalCRUs : ℕ
  neighbors : ℕ
  period : ℝ
  primaryMax : ℝ
  recruitmentMax : ℝ
  primaryThreshold : ℝ
  recruitmentThreshold : ℝ
  primarySlope : ℝ
  recruitmentSlope : ℝ
  refractoryThreshold : ℝ
  refractoryTime : ℝ
  restitutionTime : ℝ
  nadir : ℝ
  sercaRate : ℝ
  halfActivation : ℝ
  background : ℝ

attribute [nolint docBlame] Parameters.totalCRUs Parameters.neighbors Parameters.period
  Parameters.primaryMax Parameters.recruitmentMax Parameters.primaryThreshold
  Parameters.recruitmentThreshold Parameters.primarySlope Parameters.recruitmentSlope
  Parameters.refractoryThreshold Parameters.refractoryTime Parameters.restitutionTime
  Parameters.nadir Parameters.sercaRate Parameters.halfActivation Parameters.background

@[nolint docBlame]
def Admissible (p : Parameters) : Prop :=
  1 ≤ p.totalCRUs ∧ 0 < p.period ∧
    p.primaryMax ∈ Set.Icc (0 : ℝ) 1 ∧ p.recruitmentMax ∈ Set.Icc (0 : ℝ) 1 ∧
    p.primarySlope ≠ 0 ∧ p.recruitmentSlope ≠ 0 ∧
    0 < p.refractoryTime ∧ 0 < p.restitutionTime ∧
    0 < p.sercaRate ∧ 0 < p.halfActivation

@[nolint docBlame]
noncomputable def primarySpark (p : Parameters) (l : ℝ) : ℝ :=
  p.primaryMax * Real.sigmoid ((l - p.primaryThreshold) / p.primarySlope)

@[nolint docBlame]
noncomputable def recruitmentProbability (p : Parameters) (l : ℝ) : ℝ :=
  p.recruitmentMax * Real.sigmoid ((l - p.recruitmentThreshold) / p.recruitmentSlope)

@[nolint docBlame]
noncomputable def refractoriness (p : Parameters) : ℝ :=
  Real.sigmoid (-((p.period - p.refractoryThreshold) / p.refractoryTime))

@[nolint docBlame]
noncomputable def restitution (p : Parameters) : ℝ :=
  1 - Real.exp (-p.period / p.restitutionTime)

@[nolint docBlame]
noncomputable def sparkAmplitude (p : Parameters) (l : ℝ) : ℝ :=
  (l - p.nadir) * restitution p

@[nolint docBlame]
noncomputable def secondarySpark (p : Parameters) (n l : ℝ) : ℝ :=
  1 - (1 - primarySpark p l * recruitmentProbability p l *
    (1 - refractoriness p * n)) ^ p.neighbors

@[nolint docBlame]
noncomputable def firingFraction (p : Parameters) (n l : ℝ) : ℝ :=
  (1 - refractoriness p * n) *
    (primarySpark p l + (1 - primarySpark p l) * secondarySpark p n l)

@[nolint docBlame]
noncomputable def release (p : Parameters) (n l : ℝ) : ℝ :=
  sparkAmplitude p l * firingFraction p n l

@[nolint docBlame]
noncomputable def uptake (p : Parameters) (g : ℝ) : ℝ :=
  p.background * p.sercaRate * p.period + p.sercaRate * Real.log (1 + g / p.halfActivation)

@[nolint docBlame]
noncomputable def normalizedState (p : Parameters) (N : ℕ) (L : ℝ) : ℝ × ℝ :=
  ((N : ℝ) / (p.totalCRUs : ℝ), L / (p.totalCRUs : ℝ))

/-- The two-dimensional calcium-cycling map sends the firing fraction `n` and scaled diastolic
SR load `l` to `(F(n,l), l - g(n,l) + h(σ,g(n,l)))`. Here `secondarySpark` is the recruitment
term `f`, `release = ε F`, and the load-dependent probabilities and spark amplitude are
evaluated at the current load. Starting from `n₀ = N₀ / N_T` and `l₀ = L₀ / N_T`, iteration
gives the beat states; each defined update conserves calcium as
`l_{k+1} = l_k - ε(l_k,T) n_{k+1} + u_{k+1}`, where `u_{k+1} = h(σ,g(n_k,l_k))`.

`Admissible` requires a positive integer CRU count, a natural number of neighbours, positive
pacing period and time constants, probability maxima in `[0,1]`, and nonzero sigmoid slopes.
Positive SERCA activity and half-activation constant are assumptions of the planned page;
the source describes these parameters without explicitly stating their signs. Background
uptake and the load thresholds are unrestricted. Updates are specified only when
`1 + g / κ > 0`, the logarithm domain required by the page.

Source: Z. Qu, M. B. Liu and M. Nivala, "A unified theory of calcium alternans in ventricular
myocytes", Scientific Reports 6 (2016), article 35625, Equations (1)–(2) and (7)–(18),
https://doi.org/10.1038/srep35625. -/
@[nolint unusedArguments]
noncomputable def iteratedMap (p : Parameters) (hp : Admissible p) :
    { step : (ℝ × ℝ) → (ℝ × ℝ) //
      (∀ n l : ℝ, 0 < 1 + release p n l / p.halfActivation →
        (step (n, l)).1 = firingFraction p n l ∧
          (step (n, l)).2 = l - release p n l + uptake p (release p n l)) ∧
      (∀ (N : ℕ) (L : ℝ) (k : ℕ),
        let state := step^[k] (normalizedState p N L)
        let next := step^[k + 1] (normalizedState p N L)
        0 < 1 + release p state.1 state.2 / p.halfActivation →
          next.2 = state.2 - sparkAmplitude p state.2 * next.1 +
            uptake p (release p state.1 state.2)) } := by
  refine ⟨fun s => (firingFraction p s.1 s.2,
    s.2 - release p s.1 s.2 + uptake p (release p s.1 s.2)), fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro N L k state next _
  simp only [next, Function.iterate_succ_apply']
  rfl

end WantedExt.Biology.CalciumCyclingWanted
