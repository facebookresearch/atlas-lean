/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Degree-structured next-generation matrix on a contact network -/

@[expose] public section

namespace WantedExt.Biology.DegreeStructuredNextGenerationMatrixWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- For rates $\tau$ and $\gamma$, the probability that an exponential transmission clock of rate
$\tau$ rings before an independent exponential recovery clock of rate $\gamma$. At zero
transmission rate, transmission never occurs. -/
noncomputable def edgeTransmissionProbability (τ γ : ℝ) : ℝ :=
  if 0 < τ then
    ((expMeasure τ).prod (expMeasure γ)).real {t | t.1 < t.2}
  else 0

/-- Mean degree-specific offspring of a newly infected node in the locally tree-like
early-epidemic branching approximation. Its `d - 1` available edges have independent
neighbour degrees with law `q` and exponential transmission clocks, all sharing one
exponential recovery clock. The edge through which it was infected is excluded. -/
noncomputable def expectedOffspring {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ℕ) (q : PMF ι) (τ γ : ℝ) (k : ι) : ℝ := by
  classical
  exact if hτ : 0 < τ then
    letI := isProbabilityMeasure_expMeasure hτ
    let μ := (expMeasure γ).prod
      (Measure.pi fun _ : Fin (d - 1) => q.toMeasure.prod (expMeasure τ))
    ∫ x, (∑ j : Fin (d - 1), if (x.2 j).1 = k ∧ (x.2 j).2 < x.1 then 1 else 0 : ℝ) ∂μ
  else 0

/-- The next-generation matrix, with offspring degree indexing rows and parent degree
indexing columns, defined by the branching model's expected offspring counts. -/
noncomputable def nextGenerationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (degree : ι → ℕ) (q : ι → PMF ι) (τ γ : ℝ) : Matrix ι ι ℝ :=
  fun k m => expectedOffspring (degree m) (q m) τ γ k

/-- Degree-structured SIR next-generation matrix and reproduction threshold in the
early-epidemic branching approximation for a static undirected, locally tree-like network.
For finite nonempty occupied positive-degree classes, `nodes m` counts degree-`degree m`
nodes. `contacts k m` counts oriented contacts from class `m` to class `k`: it is symmetric,
and within-class edges are counted twice, so its column sum is `degree m * nodes m`.
The neighbour law is the corresponding normalized contact count. Isolated nodes are
omitted; including them in the degree distribution leaves the moment ratio unchanged.

Transmission has nonnegative rate `τ`, recovery has positive rate `γ`, and competing
exponential clocks give transmissibility `p = τ / (τ + γ)`. The expected offspring matrix
has entries `contacts k m / (degree m * nodes m) * (degree m - 1) * p` (Eq. 10).
The basic reproduction number is its dominant eigenvalue and spectral radius (Eq. 11),
using the existing `R0` with identity removal matrix. Invasion is expressed by a growing
nonnegative eigenmode of the mean generation operator; criticality is a nonnegative unit
eigenmode with all eigenvalues of modulus at most one, exactly the boundary `R₀ = 1`.
These are spectral statements about the branching approximation.

For uncorrelated degrees the matrix is an outer product and its reproduction number is
`p * (secondMoment - meanDegree) / meanDegree`. Its rank is at most one, and is exactly one
when `τ > 0` and some occupied class has degree at least two; these conditions exclude the
zero matrix, which has rank zero.

Source: L. Danon, A. P. Ford, T. House, C. P. Jewell, M. J. Keeling, G. O. Roberts,
J. V. Ross, M. C. Vernon, "Networks and the epidemiology of infectious disease",
Interdisciplinary Perspectives on Infectious Diseases 2011 (2011), 284909,
Section 4.2.1, Eqs. 10–11, https://doi.org/10.1155/2011/284909. -/
public theorem_wanted nextGenerationMatrix_eq_and_reproduction_threshold
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (degree nodes : ι → ℕ) (contacts : Matrix ι ι ℕ) (q : ι → PMF ι)
    (hdegree : ∀ k, 1 ≤ degree k) (hinjective : Function.Injective degree)
    (hnodes : ∀ k, 0 < nodes k)
    (hsymmetric : ∀ k m, contacts k m = contacts m k)
    (hcontacts : ∀ m, ∑ k, contacts k m = degree m * nodes m)
    (hq : ∀ k m, (q m k).toReal = (contacts k m : ℝ) / (degree m * nodes m : ℕ))
    (τ γ : ℝ) (hτ : 0 ≤ τ) (hγ : 0 < γ) :
    let p := τ / (τ + γ)
    let K := nextGenerationMatrix degree q τ γ
    let r₀ := R0 K 1
    let P := fun k => (nodes k : ℝ) / ∑ j, (nodes j : ℝ)
    let meanDegree := ∑ k, (degree k : ℝ) * P k
    let secondMoment := ∑ k, (degree k : ℝ) ^ 2 * P k
    edgeTransmissionProbability τ γ = p ∧ 0 ≤ p ∧ p < 1 ∧
    (∀ k m, K k m = (contacts k m : ℝ) / (degree m * nodes m : ℕ) *
      ((degree m : ℝ) - 1) * p) ∧
    r₀ = (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal ∧
    (∃ v : ι → ℝ, v ≠ 0 ∧ 0 ≤ v ∧ K *ᵥ v = r₀ • v) ∧
    ((∃ r : ℝ, ∃ v : ι → ℝ, 1 < r ∧ v ≠ 0 ∧ 0 ≤ v ∧ K *ᵥ v = r • v) ↔
      1 < r₀) ∧
    (((∀ z ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), ‖z‖ ≤ 1) ∧
      ∃ v : ι → ℝ, v ≠ 0 ∧ 0 ≤ v ∧ K *ᵥ v = v) ↔ r₀ = 1) ∧
    ((∀ k m, (q m k).toReal = (degree k : ℝ) * P k / meanDegree) →
      K = vecMulVec (fun k => (degree k : ℝ) * P k / meanDegree)
        (fun m => ((degree m : ℝ) - 1) * p) ∧
      K.rank ≤ 1 ∧
      ((0 < τ ∧ ∃ m, 2 ≤ degree m) → K.rank = 1) ∧
      r₀ = p * (secondMoment - meanDegree) / meanDegree)

end WantedExt.Biology.DegreeStructuredNextGenerationMatrixWanted
