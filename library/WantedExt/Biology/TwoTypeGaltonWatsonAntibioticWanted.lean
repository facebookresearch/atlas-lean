/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Bounds.Basic

/-! # Two-type Galton–Watson model of antibiotic killing -/

@[expose] public section

namespace WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- **Data of the two-type antibiotic-killing model with their defining conditions.**
Given a measure `P`, offspring pairs `offspring n i` (the live and dead cells produced by live
parent `i` of generation `n`; index `i = 0` is the first parent), an initial live count `x₀`, a
concentration `c`, numbers `p₀`, `p₁`, `p₂` and Hill parameters `α`, `β`, the data are: the
population `(Xₙ, Yₙ)` of live and dead cells, with `(X₀, Y₀) = (x₀, 0)`, `Xₙ₊₁` the sum of the
live coordinates of `offspring n i` over `i < Xₙ`, and `Yₙ₊₁` equal to `Yₙ` plus the sum of their
dead coordinates; the total count `Zₙ = Xₙ + Yₙ`; for every `n` and `i`, the events that
`offspring n i` equals `(0, 1)`, `(1, 0)` and `(2, 0)` have `P`-measure `p₀`, `p₁` and `p₂`; a
generating function `f` with `f(s) = p₀ + p₁ s + p₂ s²` and `f(s)` the integral against `P` of
`s` raised to the live coordinate, for `s ∈ [0, 1]`; the offspring mean `m = p₁ + 2 p₂`, which
lies in `[0, 2]`, with both coordinates integrable, live coordinates of mean `m` and dead
coordinates of mean `p₀`; the mean matrix `((m, p₀), (0, 1))`, whose first row is these two
means; a Hill response equal to `2 / (1 + α d ^ β)` at every concentration `d ≥ 0`, with
`0 ^ β = 0`, value `2` at `0`, values in `(0, 2)` for `d > 0`, strictly decreasing on `(0, ∞)`;
the minimal inhibitory concentration `α ^ (-(1 / β))`, the least `d ≥ 0` at which the response
is at most `1`; and, if `m` equals the response at `c`, every live coordinate has mean equal to
it. -/
structure ModelData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (offspring : ℕ → ℕ → Ω → ℕ × ℕ) (x₀ : ℕ) (c p₀ p₁ p₂ α β : ℝ) where
  population : ℕ → Ω → ℕ × ℕ
  initial : ∀ ω, population 0 ω = (x₀, 0)
  live_step : ∀ n ω, (population (n + 1) ω).1 =
    ∑ i ∈ Finset.range (population n ω).1, (offspring n i ω).1
  dead_step : ∀ n ω, (population (n + 1) ω).2 =
    (population n ω).2 + ∑ i ∈ Finset.range (population n ω).1, (offspring n i ω).2
  totalCount : ℕ → Ω → ℕ
  total_count_eq : ∀ n ω, totalCount n ω = (population n ω).1 + (population n ω).2
  offspring_probabilities : ∀ n i,
    P.real {ω | offspring n i ω = (0, 1)} = p₀ ∧
    P.real {ω | offspring n i ω = (1, 0)} = p₁ ∧
    P.real {ω | offspring n i ω = (2, 0)} = p₂
  generatingFunction : ℝ → ℝ
  generating_function_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    generatingFunction s = p₀ + p₁ * s + p₂ * s ^ 2
  generating_function_integral : ∀ n i s, s ∈ Set.Icc (0 : ℝ) 1 →
    (∫ ω, s ^ (offspring n i ω).1 ∂P) = generatingFunction s
  offspringMean : ℝ
  mean_eq : offspringMean = p₁ + 2 * p₂
  mean_mem : offspringMean ∈ Set.Icc (0 : ℝ) 2
  offspring_integrable : ∀ n i,
    Integrable (fun ω => ((offspring n i ω).1 : ℝ)) P ∧
    Integrable (fun ω => ((offspring n i ω).2 : ℝ)) P
  mean_integral : ∀ n i, (∫ ω, ((offspring n i ω).1 : ℝ) ∂P) = offspringMean
  dead_mean_integral : ∀ n i, (∫ ω, ((offspring n i ω).2 : ℝ) ∂P) = p₀
  meanMatrix : Matrix (Fin 2) (Fin 2) ℝ
  mean_matrix_eq : meanMatrix = !![offspringMean, p₀; 0, 1]
  mean_matrix_integral : ∀ n i,
    meanMatrix = !![(∫ ω, ((offspring n i ω).1 : ℝ) ∂P),
      (∫ ω, ((offspring n i ω).2 : ℝ) ∂P); 0, 1]
  responseMean : ℝ → ℝ
  response_eq : ∀ d : ℝ, 0 ≤ d → responseMean d = 2 / (1 + α * d ^ β)
  zero_rpow : (0 : ℝ) ^ β = 0
  response_zero : responseMean 0 = 2
  response_range : ∀ d : ℝ, 0 < d → responseMean d ∈ Set.Ioo (0 : ℝ) 2
  response_strictAnti : StrictAntiOn responseMean (Set.Ioi 0)
  mic : ℝ
  mic_eq : mic = α ^ (-(1 / β))
  mic_isLeast : IsLeast {d : ℝ | 0 ≤ d ∧ responseMean d ≤ 1} mic
  fitted_mean : offspringMean = responseMean c →
    ∀ n i, (∫ ω, ((offspring n i ω).1 : ℝ) ∂P) = responseMean c

/-- **Two-type Galton–Watson model of antibiotic killing.** On a probability space, fix a
concentration `c ≥ 0`, numbers `p₀, p₁, p₂ ≥ 0` with `p₀ + p₁ + p₂ = 1`, an initial live
count `x₀ ≥ 1` and Hill parameters `α > 0` and `β > 0`. Live parents have independent,
identically distributed offspring pairs: death gives `(0, 1)`, survival `(1, 0)` and division
`(2, 0)`, with probabilities `p₀`, `p₁` and `p₂`. Lean parent index `i = 0` denotes the
source's first cell. Starting from `(x₀, 0)`, live offspring are summed and dead cells
accumulate; their sum is the total cell count, of which quantitative PCR measures a constant
multiple. The returned data carry the generating function `p₀ + p₁ s + p₂ s²` on `[0, 1]`,
the offspring mean `p₁ + 2 p₂ ∈ [0, 2]`, the live/dead mean matrix `((p₁ + 2 p₂, p₀), (0, 1))`,
and the Hill response `2 / (1 + α d ^ β)` at concentrations `d ≥ 0`, whose least inhibitory
concentration (the least `d ≥ 0` with response at most `1`) is `α^(-(1 / β))`.

The probability-space condition and `HasLaw` supply normalization and almost-everywhere
measurability; the finite offspring law supplies integrability. The probabilities may depend
on the fixed concentration. Fitting their mean to the Hill curve is recorded conditionally,
without prescribing separate concentration-response formulas for the probabilities.

Source: Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok,
"Stochastic Modeling of In Vitro Bactericidal Potency", Bulletin of Mathematical Biology
84(1) (2022), article 6, https://doi.org/10.1007/s11538-021-00967-4.
Locators: authors' manuscript arXiv:2104.11525v1, Section 1 (Eq. (1)), Section 2 and Section 4,
https://doi.org/10.48550/arXiv.2104.11525. -/
def_wanted two_type_galton_watson_antibiotic_model
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c p₀ p₁ p₂ : ℝ) (hc : 0 ≤ c)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1)
    (offspring : ℕ → ℕ → Ω → ℕ × ℕ)
    (hlaw : ∀ n i, HasLaw (offspring n i)
      (ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
        ENNReal.ofReal p₁ • Measure.dirac (1, 0) +
        ENNReal.ofReal p₂ • Measure.dirac (2, 0)) P)
    (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P)
    (x₀ : ℕ) (hx₀ : 1 ≤ x₀)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ModelData P offspring x₀ c p₀ p₁ p₂ α β

end WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted
