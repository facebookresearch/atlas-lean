/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag

/-!
# Lévy processes

The set of real Lévy processes on a probability space with a complete, right-continuous filtration,
as defined by Kuznetsov, Kyprianou and Rivero, §1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability

-- The hypotheses record the source's natural enlargement of the filtration; the set does not use
-- them.
set_option linter.unusedVariables false in
/-- **Real Lévy processes on a complete, right-continuous filtration.**

Let $P$ be a probability measure on a measurable space $\Omega$, and let $F$ be a complete,
right-continuous filtration on that space.

With proofs `hcomplete` and `hright` of these two properties of `F`,
`levyProcess P F hcomplete hright` is the set of real-valued processes `X = (X_t)_{t ≥ 0}` (time
indexed by `ℝ≥0`) that are `F`-adapted and strong Markov, have càdlàg paths, start from `0` almost
surely (`P {ω | X 0 ω = 0} = 1`), and have stationary independent increments: for `0 ≤ s ≤ t`, the
increment `X_t - X_s` is independent of `F_s` and has the same law as `X_{t - s}`. The strong Markov
property is stated in stopping-time form: for every everywhere-finite `F`-stopping time `τ` and
every lag `t ≥ 0`, the post-`τ` increment `X_{τ + t} - X_τ` is independent of the stopped σ-algebra
`F_τ` and has the same law as `X_t`.

The source requires the filtration naturally enlarged; we record this as completeness
(`F.IsComplete P`) and right continuity (`F.IsRightContinuous`). For `x ∈ ℝ`, `P_x` is the
path-space law `MathlibExt.Probability.levyProcessLaw X P x` of `x + X` under `P`, and `E_x` is
expectation (integration) against it.

Source: A. Kuznetsov, A. E. Kyprianou and V. Rivero, “The theory of scale functions for spectrally
negative Lévy processes”, in *Lévy Matters II*, Lecture Notes in Mathematics, Springer, Berlin,
Heidelberg, 2013, pp. 97–186, https://doi.org/10.1007/978-3-642-31407-0_2. The version read is
arXiv:1104.1280v1 (2011), https://arxiv.org/abs/1104.1280v1, §1.1.

Source: K. Bichteler, *Stochastic Integration with Jumps*, Cambridge University Press, 2002,
Definition 1.3.38 (the reference for natural enlargement cited in §1.1). -/
public def levyProcess {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous) :
    Set (ℝ≥0 → Ω → ℝ) :=
  {X | Adapted F X ∧
    (∀ ω : Ω, IsCadlag fun t : ℝ≥0 => X t ω) ∧
    P {ω | X 0 ω = 0} = 1 ∧
    (∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω : Ω => X t ω - X s ω) inferInstance)
        (F s) P) ∧
    (∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω : Ω => X t ω - X s ω) = P.map (X (t - s))) ∧
    ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ),
      (∀ ω, τ ω ≠ ⊤) →
      ∀ t : ℝ≥0,
        Indep (MeasurableSpace.comap
            (fun ω : Ω => X ((τ ω).untopA + t) ω - X (τ ω).untopA ω)
            inferInstance)
          hτ.measurableSpace P ∧
        P.map (fun ω : Ω => X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) =
          P.map (X t)}

end MathlibExt.Probability

end
