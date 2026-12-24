/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty

/-!
# Wanted: the strong law of large numbers for continuous local martingales

For a continuous local martingale `M` with `M₀ = 0` and quadratic variation `⟨M, M⟩`,
`M_t / ⟨M, M⟩_t → 0` almost surely on `⟨M, M⟩_t → ∞`, and `M_t / t → 0` almost surely when
`limsup_t ⟨M, M⟩_t / t < ∞`. Local martingales use Mathlib's localization API
(`ProbabilityTheory.Locally` with `ProbabilityTheory.IsLocalizingSequence`); pinned Mathlib has no
quadratic variation, so `IsQuadraticVariation` characterises it as the continuous nondecreasing
compensator of `M²`.

## Main definitions

* `IsContinuousLocalMartingale`: an adapted, almost surely continuous local martingale.
* `IsQuadraticVariation`: `A` is `⟨M, M⟩`.

## Main statements

* `continuousLocalMartingale_strongLaw`: the two-part strong law.

## References

* R. Sh. Liptser, *A strong law of large numbers for local martingales*, Stochastics 3 (1980),
  217–228.
* X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed., Horwood, 2007,
  Theorem 1.3.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace WantedExt.Probability.Process.ContinuousLocalMartingaleStrongLawWanted

/-- A real process `M` is a **continuous local martingale** for the filtration `F` under `P`: it
is adapted, almost all of its paths are continuous, and it is locally a martingale
(`ProbabilityTheory.Locally`): along some localizing sequence of stopping times `τ n`, each stopped
process `(𝟙{τ n > 0} M)^{τ n}` is an `F`-martingale.

Source: X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed., Horwood, 2007,
Chapter 1, the definition of a local martingale. -/
def IsContinuousLocalMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F M ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) ∧
    Locally (fun Y ↦ Martingale Y F P) F M P

/-- `A` is the **quadratic variation** `⟨M, M⟩` of a continuous local martingale `M`: it is
adapted, almost surely continuous, nondecreasing and zero at time `0`, and `M² - A` is a
continuous local martingale.

Source: X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed., Horwood, 2007,
Chapter 1, the quadratic variation of a continuous local martingale. -/
def IsQuadraticVariation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M A : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F A ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) ∧ A 0 ω = 0) ∧
    IsContinuousLocalMartingale P F (fun t ω ↦ M t ω ^ 2 - A t ω)

/-- **Strong law of large numbers for continuous local martingales.** Let $M$ be a real
continuous local martingale (`IsContinuousLocalMartingale`) on a probability space with
$M_0 = 0$ almost surely, and let $\langle M, M\rangle$ be its quadratic variation
(`IsQuadraticVariation`). If $\langle M, M\rangle_t \to \infty$ almost surely, then
$M_t / \langle M, M\rangle_t \to 0$ almost surely. If almost surely
$\limsup_{t \to \infty} \langle M, M\rangle_t / t < \infty$, stated as an eventual bound
$\langle M, M\rangle_t / t \le C$ with a finite $C$ depending on the path, then $M_t / t \to 0$
almost surely.

Source: R. Sh. Liptser, *A strong law of large numbers for local martingales*, Stochastics 3
(1980), 217–228; in this two-part form, X. Mao, *Stochastic Differential Equations and
Applications*, 2nd ed., Horwood, 2007, Theorem 1.3.4. -/
public theorem_wanted continuousLocalMartingale_strongLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsContinuousLocalMartingale P F M) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA : IsQuadraticVariation P F M A) :
    ((∀ᵐ ω ∂P, Tendsto (fun t ↦ A t ω) atTop atTop) →
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω / A t ω) atTop (𝓝 0)) ∧
      ((∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ t : ℝ≥0 in atTop, A t ω / t ≤ C) →
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / t) atTop (𝓝 0))

end WantedExt.Probability.Process.ContinuousLocalMartingaleStrongLawWanted
