/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import MathlibExt.Probability.BranchingProcess.StateDependentGaltonWatson
public import MathlibExt.Probability.MarkovChainChapmanKolmogorov
public import MathlibExt.Probability.Moments.CovarianceMatrix

/-!
# Extinction criterion for critical state-dependent multitype Galton–Watson processes

Adam's criterion for critical multitype Galton–Watson processes compares the drift along the
Perron eigenvector with the reproductive variance. This module states it for state-dependent
processes, which die out almost surely or survive with positive probability, and for processes
with immigration, which return to the zero generation infinitely often or only finitely often.

## Main statements

* `extinction_criterion`: extinction or survival of a critical state-dependent multitype
  Galton–Watson process.
* `immigration_recurrence_criterion`: recurrence or transience of a critical multitype
  Galton–Watson process with immigration.

## References

* [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
  (§3.1, Proposition 3.1; §3.2, Theorem 3.1)][adam2016unlimited]
-/

public section

namespace WantedExt.Biology.CriticalMultitypeGaltonWatsonWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathlibExt.Probability.MultitypeGaltonWatson
open MathlibExt.Probability.MarkovChainChapmanKolmogorov (IsMarkovChain)
open scoped ENNReal

/-- **Extinction criterion for critical state-dependent multitype Galton–Watson processes.**
Let `ι` be a finite set of types and `ν i z` the offspring law of an individual of type `i` when
the current generation is `z : ι → ℕ`, a probability measure on `ι → ℕ`. Let `Z` be a Markov chain
on `ι → ℕ` for the filtration `ℱ` under the probability measure `μ`, with transition kernel
`stateDependentKernel ν`: given the generation `z`, the next generation is the sum of independent
offspring vectors, `z i` of them with law `ν i z` for each type `i`. Write `M(z)` for the real
matrix of offspring means of the laws `ν i z`, `(meanMatrix fun l => ν l z).map ENNReal.toReal`,
`Γ_i(z)` for the covariance matrix of the offspring vector of law `ν i z`, and
`V(w) = ∑ i, w i • Γ_i` for limits `Γ_i`. Assume that:

* `M(z) - M` is entrywise nonnegative for every `z`, where `M` is a nonnegative primitive matrix
  with positive eigenvectors `u` (right) and `v` (left) for the eigenvalue `1`, normalized by
  `v ⬝ᵥ u = u ⬝ᵥ u = 1`;
* as `z` leaves every finite subset of `ι → ℕ`, the vector `g(z) = z ᵥ* (M(z) - M)` tends to `D`
  and each `Γ_i(z)` tends to `Γ_i`;
* for some `δ > 0` and `K`, the moment `∫ x_j ^ (2 + δ) d(ν i z)` is less than `K` for all types
  `i`, `j` and every generation `z`;
* every nonzero generation leads to every other nonzero generation through transitions of
  positive probability;
* `u ⬝ᵥ (V(v) *ᵥ u) > 0`, the denominator by which the source's criterion divides.

If `2 (D ⬝ᵥ u) / (u ⬝ᵥ (V(v) *ᵥ u)) < 1`, then `Z` reaches the zero generation almost surely. If
`2 (D ⬝ᵥ u) / (u ⬝ᵥ (V(v) *ᵥ u)) > 1` and `Z 0` is nonzero with positive probability, then with
positive probability `Z` never reaches the zero generation.

Source: [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
(§1, the normalization of `u` and `v`; §3.2, Theorem 3.1)][adam2016unlimited]. -/
theorem_wanted extinction_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → (ι → ℕ) → Measure (ι → ℕ)) [∀ i z, IsProbabilityMeasure (ν i z)]
    (M : Matrix ι ι ℝ) (u v D : ι → ℝ) (Γ : ι → Matrix ι ι ℝ) (δ K : ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_prim : M.IsPrimitive)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_eig : M *ᵥ u = u) (hv_eig : v ᵥ* M = v)
    (huv_norm : v ⬝ᵥ u = 1) (huu_norm : u ⬝ᵥ u = 1)
    (hC : ∀ z i j, M i j ≤ (meanMatrix (fun l => ν l z) i j).toReal)
    (hD : Tendsto (fun z : ι → ℕ =>
      (fun j => (z j : ℝ)) ᵥ* ((meanMatrix fun l => ν l z).map ENNReal.toReal - M))
      cofinite (𝓝 D))
    (hΓ : ∀ i, Tendsto (fun z => CDIS.covMatrix (fun j (x : ι → ℕ) => (x j : ℝ)) (ν i z))
      cofinite (𝓝 (Γ i)))
    (hδ : 0 < δ)
    (hmom : ∀ i j z, ∫⁻ x, (x j : ℝ≥0∞) ^ (2 + δ) ∂(ν i z) < ENNReal.ofReal K)
    (hcomm : ∀ z z' : ι → ℕ, z ≠ 0 → z' ≠ 0 →
      Relation.ReflTransGen (fun a b => stateDependentKernel ν a {b} ≠ 0) z z')
    (hV : 0 < u ⬝ᵥ ((∑ i, v i • Γ i) *ᵥ u))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ι → ℕ)
    (hZ : IsMarkovChain Z ℱ (stateDependentKernel ν) μ) :
    (2 * (D ⬝ᵥ u) / (u ⬝ᵥ ((∑ i, v i • Γ i) *ᵥ u)) < 1 → ∀ᵐ ω ∂μ, ∃ n, Z n ω = 0) ∧
      (1 < 2 * (D ⬝ᵥ u) / (u ⬝ᵥ ((∑ i, v i • Γ i) *ᵥ u)) → μ {ω | Z 0 ω ≠ 0} ≠ 0 →
        μ {ω | ∀ n, Z n ω ≠ 0} ≠ 0)

/-- **Recurrence criterion for critical multitype Galton–Watson processes with immigration.**
Let `ι` be a finite set of types, `ν i` the offspring law of an individual of type `i` and `ρ`
the immigration law, probability measures on `ι → ℕ`. Let `Z` be a Markov chain on `ι → ℕ` for
the filtration `ℱ` under the probability measure `μ`, with transition kernel
`immigrationKernel ν ρ`, that starts from the zero generation almost surely: given the generation
`z`, the next generation is the sum of independent offspring vectors, `z i` of them with law `ν i`
for each type `i`, and an independent immigration vector with law `ρ`. Write `M` for the real
matrix `(meanMatrix ν).map ENNReal.toReal` of offspring means, `a` for the mean vector of `ρ`,
`Γ_i` for the covariance matrix of the offspring vector of law `ν i`, and
`V(w) = ∑ i, w i • Γ_i`. Assume that:

* for all types `i` and `j`, with positive probability, an individual of type `i` has no child
  of type `j`;
* `M` is primitive, with positive eigenvectors `u` (right) and `v` (left) for the eigenvalue
  `1`, normalized by `v ⬝ᵥ u = u ⬝ᵥ u = 1`;
* `ρ` gives positive probability to the zero vector;
* for some `δ > 0`, the moments `∫ x_j ^ (2 + δ) d(ν i)` and `∫ (x ⬝ᵥ u) ^ (2 + δ) dρ` are
  finite.

If `2 (a ⬝ᵥ u) < u ⬝ᵥ (V(v) *ᵥ u)`, then `Z` returns to the zero generation infinitely often
almost surely. If `2 (a ⬝ᵥ u) > u ⬝ᵥ (V(v) *ᵥ u)`, then `Z` visits the zero generation only
finitely often almost surely.

Source: [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
(§1, the normalization of `u` and `v`; §3.1, Proposition 3.1, stated there as the recurrence and
the transience of the process)][adam2016unlimited]. -/
theorem_wanted immigration_recurrence_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure (ι → ℕ)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : Measure (ι → ℕ)) [IsProbabilityMeasure ρ] (u v : ι → ℝ) (δ : ℝ)
    (hzero : ∀ i j, ν i {x | x j = 0} ≠ 0)
    (hM_prim : ((meanMatrix ν).map ENNReal.toReal).IsPrimitive)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_eig : (meanMatrix ν).map ENNReal.toReal *ᵥ u = u)
    (hv_eig : v ᵥ* (meanMatrix ν).map ENNReal.toReal = v)
    (huv_norm : v ⬝ᵥ u = 1) (huu_norm : u ⬝ᵥ u = 1)
    (hρ_zero : ρ {0} ≠ 0) (hδ : 0 < δ)
    (hmom : ∀ i j, ∫⁻ x, (x j : ℝ≥0∞) ^ (2 + δ) ∂(ν i) < ∞)
    (hmom_imm : ∫⁻ x, ENNReal.ofReal ((fun j => (x j : ℝ)) ⬝ᵥ u) ^ (2 + δ) ∂ρ < ∞)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ι → ℕ)
    (hZ : IsMarkovChain Z ℱ (immigrationKernel ν ρ) μ) (hZ_zero : ∀ᵐ ω ∂μ, Z 0 ω = 0) :
    (2 * (CDIS.meanVector (fun j (x : ι → ℕ) => (x j : ℝ)) ρ ⬝ᵥ u) <
        u ⬝ᵥ ((∑ i, v i • CDIS.covMatrix (fun j (x : ι → ℕ) => (x j : ℝ)) (ν i)) *ᵥ u) →
        ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, Z n ω = 0) ∧
      (u ⬝ᵥ ((∑ i, v i • CDIS.covMatrix (fun j (x : ι → ℕ) => (x j : ℝ)) (ν i)) *ᵥ u) <
          2 * (CDIS.meanVector (fun j (x : ι → ℕ) => (x j : ℝ)) ρ ⬝ᵥ u) →
        ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z n ω ≠ 0)

end WantedExt.Biology.CriticalMultitypeGaltonWatsonWanted
