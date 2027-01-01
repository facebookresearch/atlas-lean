/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Model-selection, convex and linear aggregation problems

Given a dictionary `f₁, …, f_M` of real functions on `X` and a set `Θ ⊆ ℝ^M` of weight vectors,
the aggregation problem over `Θ` asks for an estimator, built from `n` independent observations
of a law `P` on `X × ℝ`, whose expected squared risk is as close as possible to the oracle risk
`inf_{θ ∈ Θ} R(f_θ)`, the infimum of squared risks of combinations `f_θ = ∑ⱼ θⱼ fⱼ` with
weights in `Θ`. Model-selection aggregation takes the canonical basis vectors and, for `M > 0`,
competes with the best single dictionary element. Convex aggregation takes the probability
simplex and linear aggregation all of `ℝ^M`.

The squared risk `R(g) = E[(g(X) - Y)²]` is `risk` with the squared loss. Its integral, and the
expectation over the sample, are Bochner integrals, which are `0` for a function that is not
integrable. For the intended interpretation the dictionary and response must be square
integrable and the fitted prediction must be measurable and jointly square integrable over
the training sample and fresh observation. Rates for the excess risk are not defined here.

## Main definitions

* `dictionaryCombination f θ`: the combination `f_θ = ∑ⱼ θⱼ fⱼ`.
* `modelSelectionWeights`, `convexWeights`, `linearWeights`: the weight sets of the three
  aggregation problems.
* `oracleRisk P f Θ`: the oracle risk `inf_{θ ∈ Θ} R(f_θ)`.
* `excessRiskOverOracle P f Θ est`: the excess risk `E[R(f̂ₙ)] - inf_{θ ∈ Θ} R(f_θ)` of an
  estimator over the oracle.

## References

* [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
  (§1 and §2.2)][rigollet2012sparse]
* [F. Bunea, A. B. Tsybakov and M. H. Wegkamp, *Aggregation for Gaussian regression*
  (§1)][bunea2007aggregation]
* [G. Lecué, *Empirical risk minimization is optimal for the convex aggregation problem*
  (§1)][lecue2013empirical]
-/

@[expose] public section

open MeasureTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {X : Type*} {M : ℕ}

/-- **Combination of a dictionary.** For a dictionary `f₁, …, f_M` of real functions on `X` and a
weight vector `θ ∈ ℝ^M`, the combination `f_θ` is the function `x ↦ ∑ⱼ θⱼ fⱼ(x)`. It is Mathlib's
linear combination `Fintype.linearCombination` of the functions `fⱼ`.

Source: [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
(§1)][rigollet2012sparse]. -/
abbrev dictionaryCombination (f : Fin M → X → ℝ) (θ : Fin M → ℝ) : X → ℝ :=
  Fintype.linearCombination ℝ f θ

/-- **Weights of model-selection aggregation.** The set `Θ_MS = {e₁, …, e_M}` of canonical basis
vectors of `ℝ^M`. The combinations are exactly the dictionary elements, so for `M > 0`
the oracle risk over `Θ_MS` is the smallest risk of a single dictionary element.

Source: [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
(§1)][rigollet2012sparse], the set of canonical basis vectors of model selection aggregation. -/
def modelSelectionWeights (M : ℕ) : Set (Fin M → ℝ) :=
  Set.range fun j : Fin M => Pi.single j 1

/-- **Weights of convex aggregation.** The probability simplex
`Θ_C = {θ ∈ ℝ^M : θⱼ ≥ 0 for all j, ∑ⱼ θⱼ = 1}`, whose combinations are the convex combinations
of the dictionary.

Source: [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
(§2.2)][rigollet2012sparse], the flat simplex of coefficients of convex combinations. -/
abbrev convexWeights (M : ℕ) : Set (Fin M → ℝ) := stdSimplex ℝ (Fin M)

/-- **Weights of linear aggregation.** The whole space `Θ_L = ℝ^M`, whose combinations form the
linear span of the dictionary.

Source: [F. Bunea, A. B. Tsybakov and M. H. Wegkamp, *Aggregation for Gaussian regression*
(§1)][bunea2007aggregation], linear aggregation over the entire `ℝ^M`. -/
abbrev linearWeights (M : ℕ) : Set (Fin M → ℝ) := Set.univ

/-- **Oracle risk.** For a probability measure `P` on `X × ℝ`, a dictionary `f₁, …, f_M` of real
functions on `X` and a set `Θ ⊆ ℝ^M` of weights, the oracle risk is
`inf_{θ ∈ Θ} R(f_θ)`, where `R(g) = E_P[(g(X) - Y)²]` is the squared risk (`risk` with the squared
loss). The infimum of the empty family, for `Θ = ∅`, is `0`; risks are nonnegative, so the
infimum over a nonempty `Θ` is the greatest lower bound of the risks of the combinations.

Source: [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
(§1)][rigollet2012sparse], the minimum risk `inf_{θ ∈ Θ} R(f_θ)` of the aggregation problem
over `Θ`, and [G. Lecué, *Empirical risk minimization is optimal for the convex aggregation
problem* (§1)][lecue2013empirical], the squared risk `R(f) = E(Y - f(X))²` of random-design
regression. -/
noncomputable def oracleRisk [MeasurableSpace X] (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
    (f : Fin M → X → ℝ) (Θ : Set (Fin M → ℝ)) : ℝ :=
  ⨅ θ : Θ, risk (fun (g : X → ℝ) (z : X × ℝ) => (g z.1 - z.2) ^ 2) P (dictionaryCombination f θ)

/-- **Excess risk over the oracle.** For a probability measure `P` on `X × ℝ`, a dictionary
`f₁, …, f_M`, a set `Θ ⊆ ℝ^M` of weights and an estimator `est` that maps a sample of `n`
observations in `X × ℝ` to a real function on `X`, the excess risk over the oracle is
`E[R(f̂ₙ)] - inf_{θ ∈ Θ} R(f_θ)`. Here `f̂ₙ = est (Z₁, …, Zₙ)` for `n` independent observations
`Zᵢ` of law `P`, the expectation is over the sample, `R` is the squared risk under `P` as in
`oracleRisk`, and `R(f̂ₙ)` is the risk of the function `f̂ₙ` for a new observation independent of
the sample. The estimator need not be a combination with weights in `Θ`. The aggregation problem
over `Θ` asks for an estimator making this quantity small.

Source: [P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*
(§1)][rigollet2012sparse], the aggregation problem over `Θ`, and [G. Lecué, *Empirical risk
minimization is optimal for the convex aggregation problem* (§1)][lecue2013empirical], the risk
`R(f̂) = E[(Y - f̂(X))² | D]` of a function constructed from the data `D` and the comparison of
`E R(f̂)` with the minimal risk. -/
noncomputable def excessRiskOverOracle [MeasurableSpace X] (P : Measure (X × ℝ))
    [IsProbabilityMeasure P] (f : Fin M → X → ℝ) (Θ : Set (Fin M → ℝ)) {n : ℕ}
    (est : (Fin n → X × ℝ) → X → ℝ) : ℝ :=
  (∫ s, risk (fun (g : X → ℝ) (z : X × ℝ) => (g z.1 - z.2) ^ 2) P (est s)
      ∂(Measure.pi fun _ : Fin n => P)) - oracleRisk P f Θ

end CSLibExt.MachineLearning.GeneralizationBounds
