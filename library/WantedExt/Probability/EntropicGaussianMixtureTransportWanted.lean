/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.LatentVariable.GaussianMixtureFullCov
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling
public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich

/-!
# Entropic Gaussian-mixture optimal transport

Regularization acts on the finite matrix of component masses. In contrast, the competitors in
mixture-restricted quadratic transport are *measures*: arbitrary finite mixtures of joint
Gaussian laws with the prescribed marginals. Joint Gaussian laws can be singular. In particular,
the coupling induced by an affine transport map is supported on its graph.

## References

* [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
  Gaussian mixture optimal transport* (Theory of EGOT, (1)–(8), Propositions 1–2 and
  Theorem 3)][yachimura2024scegot].
* [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian Mixture Models*
  (§2.4.1, (2.7)–(2.8), Definitions 1–2 and Proposition 4)][delon2020wasserstein].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.LatentVariable.GaussianMixtureFullCov (ValidParams)
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)
open scoped MatrixOrder Matrix.Norms.L2Operator Topology NNReal ENNReal

namespace EntropicGaussianMixtureTransportWanted

/-- **Law of a labelled Gaussian mixture.** For valid `k`-component parameters `P` in `ℝⁿ`,
this is the measure `∑ i, pᵢ • N(mᵢ, Sᵢ)`. The weights are positive and sum to one, and every
covariance is positive definite; components need not be distinct.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (1))][yachimura2024scegot]. -/
noncomputable def law {n k : ℕ} (P : ValidParams n k) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ∑ i, ENNReal.ofReal (P.1.weight i) • multivariateGaussian (P.1.mean i) (P.1.cov i)

/-- **Normalization of the mixture law.** For valid full-covariance parameters, `law P`
has total mass one because the component masses sum to one. -/
instance isProbabilityMeasure_law {n k : ℕ} (P : ValidParams n k) :
    IsProbabilityMeasure (law P) where
  measure_univ := by
    simp only [law, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (P.2.weight_pos i).le), P.2.weight_sum]
    simp

/-- **Quadratic displacement cost.** For a measure `γ` on the square of a measurable normed
additive commutative group, take the real Bochner integral `∫ (x,y), ‖x − y‖² ∂γ`. Under
Mathlib's integral convention this is zero if the integrand is not integrable.

Source: [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
Mixture Models* (Definition 2)][delon2020wasserstein], for Euclidean couplings. -/
noncomputable def quadraticCost {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : Measure (E × E)) : ℝ := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ

/-- **Gaussian cost formula.** For means `m, m'` in `ℝⁿ` and real square matrices `S, R`,
the expression is `‖m − m'‖² + tr(S + R − 2B)` for `B = (S¹ᐟ² R S¹ᐟ²)¹ᐟ²`, using the
matrix square root. `CFC.sqrt` returns zero for a matrix that is not positive semidefinite.
The transport statement below assumes positive-definite covariances.

Source: [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
Mixture Models* (§2.4.1, (2.7)–(2.8))][delon2020wasserstein]. -/
noncomputable def gaussianCost {n : ℕ} (m m' : EuclideanSpace ℝ (Fin n))
    (S R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖m - m'‖ ^ 2 + (S + R - (2 : ℝ) • CFC.sqrt (CFC.sqrt S * R * CFC.sqrt S)).trace

/-- **Gaussian affine map.** For means `m, m'` in `ℝⁿ` and real matrices `S, R`, send `x` to
`m' + A(x − m)`, with `A = (S¹ᐟ²)⁻¹ (S¹ᐟ² R S¹ᐟ²)¹ᐟ² (S¹ᐟ²)⁻¹`. The formula uses Mathlib's
matrix square root and inverse. `CFC.sqrt` returns zero for a matrix that is not positive
semidefinite, and the inverse of a singular matrix is zero. For example, when `S = 0` the map is
constant with value `m'`. The transport statement below assumes that `S` and `R` are positive
definite.

Source: [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
Mixture Models* (§2.4.1, (2.7)–(2.8))][delon2020wasserstein]. -/
noncomputable def gaussianMap {n : ℕ} (m m' : EuclideanSpace ℝ (Fin n))
    (S R : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  m' + Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * R * CFC.sqrt S) * (CFC.sqrt S)⁻¹) (x - m)

/-- **Graph law.** For a measure `μ` on a measurable space and a function `T : E → E`,
the graph map `x ↦ (x, T x)` pushes `μ` forward whenever it is `μ`-a.e. measurable. If `μ` is
nonzero and the graph map is not `μ`-a.e. measurable, `Measure.map` returns a Dirac mass at an
arbitrarily chosen point instead of a graph pushforward.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (8))][yachimura2024scegot],
for the component transport maps. -/
noncomputable def graphLaw {E : Type*} [MeasurableSpace E] (μ : Measure E) (T : E → E) :
    Measure (E × E) := μ.map (fun x ↦ (x, T x))

/-- **Optimal Gaussian graph coupling.** In dimension `d + 1`, take means `m, m'` and
positive-definite covariance matrices `S, R`. Put `B = (S¹ᐟ² R S¹ᐟ²)¹ᐟ²` and
`T(x) = m' + (S¹ᐟ²)⁻¹ B (S¹ᐟ²)⁻¹ (x − m)`. The law of `(x, T(x))` for `x ∼ N(m, S)` is a
probability coupling of `N(m, S)` and `N(m', R)`. Its quadratic cost is
`‖m − m'‖² + tr(S + R − 2B)`, the least quadratic cost over all couplings of those laws.

Source: [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
Mixture Models* (§2.4.1, (2.7)–(2.8))][delon2020wasserstein]. -/
theorem_wanted gaussian_graph_optimal {d : ℕ} (m m' : EuclideanSpace ℝ (Fin (d + 1)))
    (S R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hS : S.PosDef) (hR : R.PosDef) :
    let μ := multivariateGaussian m S
    let ν := multivariateGaussian m' R
    let γ := graphLaw μ (gaussianMap m m' S R)
    γ ∈ Couplings μ ν ∧ quadraticCost γ = gaussianCost m m' S R ∧
      IsLeast (quadraticCost '' Couplings μ ν) (gaussianCost m m' S R)

/-- **Transportation polytope.** For real vectors `p, q` of lengths `k, l`, take all `k × l`
matrices `w` with nonnegative entries, row sums `pᵢ` and column sums `qⱼ`.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (2))][yachimura2024scegot]. -/
def transportPolytope {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) :
    Set (Matrix (Fin k) (Fin l) ℝ) :=
  {w | (∀ i j, 0 ≤ w i j) ∧ SinkhornMargins.HasMargins w p q}

/-- **Plan entropy.** For a real `k × l` matrix `w`, take `−∑ i,j, wᵢⱼ (log wᵢⱼ − 1)` with
the mass term included. A zero entry contributes zero (`0 * Real.log 0 = 0`). For a negative entry
`x`, outside the transportation polytope, `Real.log x = Real.log |x|`.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (2))][yachimura2024scegot]. -/
noncomputable def planEntropy {k l : ℕ} (w : Matrix (Fin k) (Fin l) ℝ) : ℝ :=
  -(∑ i, ∑ j, w i j * (Real.log (w i j) - 1))

/-- **Component cost matrix.** For valid mixtures `P, Q` in the same `ℝⁿ`, entry `(i,j)` is
`gaussianCost mᵢ m'ⱼ Sᵢ Rⱼ`.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (2))][yachimura2024scegot]. -/
noncomputable def pairCosts {n k l : ℕ} (P : ValidParams n k) (Q : ValidParams n l) :
    Matrix (Fin k) (Fin l) ℝ := fun i j ↦
  gaussianCost (P.1.mean i) (Q.1.mean j) (P.1.cov i) (Q.1.cov j)

/-- **Regularized objective.** For real `k × l` matrices `C, w` and `ε ∈ ℝ`, the objective is
`∑ i,j, wᵢⱼ Cᵢⱼ − ε H(w)`, where `H` is `planEntropy`.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (2))][yachimura2024scegot]. -/
noncomputable def objective {k l : ℕ} (C : Matrix (Fin k) (Fin l) ℝ) (ε : ℝ)
    (w : Matrix (Fin k) (Fin l) ℝ) : ℝ := (∑ i, ∑ j, w i j * C i j) - ε * planEntropy w

/-- **Discrete value.** For valid mixtures `P, Q` in `ℝⁿ` and real `ε`, take the infimum of
`∑ i,j, wᵢⱼ Cᵢⱼ − ε H(w)` over nonnegative matrices `w` with row and column sums equal to the
weights of `P` and `Q`, respectively. Here `C` is their component cost matrix.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (2))][yachimura2024scegot]. -/
noncomputable def discreteValue {n k l : ℕ} (P : ValidParams n k) (Q : ValidParams n l)
    (ε : ℝ) : ℝ := sInf (objective (pairCosts P Q) ε '' transportPolytope P.1.weight Q.1.weight)

/-- **Lift of a component matrix.** Given valid mixtures and any real `k × l` matrix `w`, sum
`ofReal(wᵢⱼ) • (id, Tᵢⱼ)₊ N(mᵢ, Sᵢ)` over `i, j`, where `Tᵢⱼ` is the affine Gaussian map to
component `j`. In particular, `ofReal` sends a negative entry to zero; feasibility is not a
hypothesis of the definition.

Source: [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
Gaussian mixture optimal transport* (Theory of EGOT, (8))][yachimura2024scegot],
for feasible plans. -/
noncomputable def liftPlan {n k l : ℕ} (P : ValidParams n k) (Q : ValidParams n l)
    (w : Matrix (Fin k) (Fin l) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ∑ i, ∑ j, ENNReal.ofReal (w i j) • graphLaw (multivariateGaussian (P.1.mean i) (P.1.cov i))
    (gaussianMap (P.1.mean i) (Q.1.mean j) (P.1.cov i) (Q.1.cov j))

/-- **Finite Gaussian mixture measure.** On a real normed space with a measurable structure,
`γ` is a finite Gaussian mixture if `γ = ∑ i, aᵢ • ηᵢ` for finitely many Gaussian measures `ηᵢ`
and nonnegative weights summing to one. Degenerate components are allowed.

Source: [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
Mixture Models* (Definition 1)][delon2020wasserstein], for Euclidean spaces. -/
def IsFiniteGaussianMixture {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (γ : Measure E) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℝ≥0) (η : Fin r → Measure E),
    ∑ i, a i = 1 ∧ (∀ i, IsGaussian (η i)) ∧ γ = ∑ i, (a i : ℝ≥0∞) • η i

/-- **Mixture couplings.** For valid mixtures `P, Q` in `ℝⁿ`, take all probability couplings
of `law P` and `law Q` that are finite Gaussian mixtures on the joint space. Membership constrains
the two marginal measures; it does not prescribe a labeling of the joint components.

Source:
- [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
  Mixture Models* (Definition 2)][delon2020wasserstein].
- [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
  Gaussian mixture optimal transport* (Theory of EGOT, (4))][yachimura2024scegot]. -/
def mixtureCouplings {n k l : ℕ} (P : ValidParams n k) (Q : ValidParams n l) :
    Set (Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {γ ∈ Couplings (law P) (law Q) | IsFiniteGaussianMixture γ}

/-- **Squared mixture-restricted Wasserstein value.** For valid mixtures `P, Q` in `ℝⁿ`, take
the infimum of `∫ (x,y), ‖x − y‖² ∂γ` over finite joint Gaussian mixtures `γ` with marginal
laws `law P` and `law Q`, not just those constructed by `liftPlan`.

Source:
- [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
  Mixture Models* (Definition 2)][delon2020wasserstein].
- [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
  Gaussian mixture optimal transport* (Theory of EGOT, (4))][yachimura2024scegot]. -/
noncomputable def mixtureWassersteinSq {n k l : ℕ} (P : ValidParams n k)
    (Q : ValidParams n l) : ℝ := sInf (quadraticCost '' mixtureCouplings P Q)

/-- **Entropic transport and its zero-regularization limit.** Let `P, Q` be mixtures in
`ℝ^(d+1)` with `k, l` components, positive weights summing to one in each mixture, and
positive-definite covariances. Write `C` for their component cost matrix, `V(ε)` for the
discrete value, and `H` for the plan entropy. For every `ε > 0` the unique optimal matrix `wε`
has entries `uᵢ exp(−Cᵢⱼ/ε) vⱼ` with all `uᵢ, vⱼ > 0`. There is a unique entropy maximizer `w*`
among the unregularized optimal matrices. There are `M, ε₀ > 0` such that, for `0 < ε ≤ ε₀`,
`∑ i,j, |wεᵢⱼ − w*ᵢⱼ| ≤ exp(−M/ε)` and `|V(ε) − V(0)| ≤ max C · exp(−M/ε) + (1 + log(k l)) ε`.

As `ε` decreases to zero, `wε` converges to `w*`. All its positive-parameter lifts and the lift
of `w*` are finite Gaussian-mixture couplings. The latter attains the least mixture-restricted
quadratic cost `MW₂² = V(0)`; integrals of every bounded continuous real function against the
lifts converge to its integral against the limiting lift, and `V(ε)` converges to `MW₂²`.

Source:
- [T. Yachimura et al., *scEGOT: single-cell trajectory inference framework based on entropic
  Gaussian mixture optimal transport* (Theory of EGOT, (2)–(8), Propositions 1–2 and
  Theorem 3)][yachimura2024scegot].
- [J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian
  Mixture Models* (Definition 2 and Proposition 4)][delon2020wasserstein]. -/
theorem_wanted entropic_gaussian_mixture_transport {d k l : ℕ} (P : ValidParams (d + 1) k)
    (Q : ValidParams (d + 1) l) :
    let C := pairCosts P Q
    let feasible := transportPolytope P.1.weight Q.1.weight
    let opt := fun ε : ℝ ↦ {w ∈ feasible | objective C ε w = discreteValue P Q ε}
    let Cmax := sSup (Set.range (fun ij : Fin k × Fin l ↦ C ij.1 ij.2))
    ∃ (w : ℝ → Matrix (Fin k) (Fin l) ℝ) (wStar : Matrix (Fin k) (Fin l) ℝ),
      (∀ ε > 0, opt ε = {w ε} ∧
        ∃ (u : Fin k → ℝ) (v : Fin l → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
          ∀ i j, w ε i j = u i * Real.exp (-C i j / ε) * v j) ∧
      wStar ∈ opt 0 ∧ (∀ z ∈ opt 0, planEntropy z ≤ planEntropy wStar) ∧
      (∀ z ∈ opt 0, planEntropy z = planEntropy wStar → z = wStar) ∧
      (∃ M > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
        (∑ i, ∑ j, |w ε i j - wStar i j|) ≤ Real.exp (-M / ε) ∧
        |discreteValue P Q ε - discreteValue P Q 0| ≤
          Cmax * Real.exp (-M / ε) + (1 + Real.log ((k : ℝ) * (l : ℝ))) * ε) ∧
      Tendsto w (𝓝[>] 0) (𝓝 wStar) ∧
      (∀ ε > 0, liftPlan P Q (w ε) ∈ mixtureCouplings P Q) ∧
      liftPlan P Q wStar ∈ mixtureCouplings P Q ∧
      quadraticCost (liftPlan P Q wStar) = mixtureWassersteinSq P Q ∧
      mixtureWassersteinSq P Q = discreteValue P Q 0 ∧
      (∀ f : BoundedContinuousFunction
          (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) ℝ,
        Tendsto (fun ε ↦ ∫ z, f z ∂(liftPlan P Q (w ε))) (𝓝[>] 0)
          (𝓝 (∫ z, f z ∂(liftPlan P Q wStar)))) ∧
      Tendsto (discreteValue P Q) (𝓝[>] 0) (𝓝 (mixtureWassersteinSq P Q))

end EntropicGaussianMixtureTransportWanted
