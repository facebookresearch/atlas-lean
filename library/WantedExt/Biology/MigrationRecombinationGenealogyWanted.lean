/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MigrationRecombination
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # Genealogical solution of the migration–recombination equation -/

@[expose] public section

namespace WantedExt.Biology.MigrationRecombinationGenealogyWanted

open MeasureTheory Matrix Domains.Biology.PopulationGenetics.MigrationRecombination
open scoped NNReal

open Classical in
/-- **Genealogical solution of the migration–recombination equation.** Sites form a finite set
`S`, the type at site `i` lies in a measurable space `X i`, and demes form a finite set `L`. Let
`r` be a probability distribution on the partitions of the sites (`r δ ≥ 0`, `∑ δ, r δ = 1`) and
`M` a row-stochastic backward migration matrix on `L`. Start from type distributions `μ₀ β`, one
probability measure per deme, and let `μ_t = (mreStep r M)^[t] μ₀` be the solution of the
discrete-time migration–recombination equation
`μ_{t+1}(α) = ∑ δ, r δ • ⨂_{d ∈ δ} ∑ β, M α β • μ_t^d(β)` (`mreStep`).

Let `T = transition r M` be the one-step matrix of the labelled partitioning process: every
labelled block is split by an independent draw from `r`, restricted to the block, and each piece
independently picks a parent deme by `M` from the label of its block. For a labelled partition
`σ`, `labelledRecombinator σ μ` is the product over the labelled blocks `(A, λ)` of `σ` of the
marginal of `μ λ` on `A`. For the chain `Σ_t` with transition matrix `T`, the conditional
expectation of `labelledRecombinator Σ_t μ₀` given `Σ_0 = σ` is
`∑ τ, (T ^ t) σ τ • labelledRecombinator τ μ₀`.

The claim has four parts.
1. `T` is a stochastic matrix.
2. Duality: for all `μ₀`, `t` and `σ`,
   `labelledRecombinator σ μ_t = ∑ τ, (T ^ t) σ τ • labelledRecombinator τ μ₀`.
3. Solution: for every deme `α`, `μ_t(α) = ∑ τ, (T ^ t) σ_α τ • labelledRecombinator τ μ₀`,
   where `σ_α` is the partition `⊤` (one block when `S` is nonempty) with label `α`.
4. Asymptotics: suppose `M` is primitive (nonnegative, with some power `M ^ k`, `k ≥ 1`, having
   all entries positive), `q` is a stationary distribution of `M` (`q ≥ 0`, `∑ β, q β = 1`,
   `q ᵥ* M = q`), and any two distinct sites lie in different blocks of some partition `δ` with
   `r δ > 0`. Let `μ_∞` be the product over the sites `i` of the marginals at `i` of the
   mixture `∑ β, q β • μ₀ β`. Then there are constants `C` and `0 ≤ c < 1` such that for every
   initial family `μ₀`, every deme `α`, every `t` and every measurable set `A`,
   `|μ_t(α)(A) - μ_∞(A)| ≤ C c^t`.

The convergence in part 4 is stated in total variation, uniformly over measurable sets, initial
families and demes. The coefficients `(T ^ t) σ τ` enter the finite-measure sums through
`Real.toNNReal`.

Source: F. Alberti, E. Baake, I. Letter and S. Martínez, "Solving the migration–recombination
equation from a genealogical point of view", J. Math. Biol. 82 (2021), article 41,
https://doi.org/10.1007/s00285-021-01584-4; arXiv:2004.08958v2, Section 2 and Theorems 4.3, 5.1,
6.2 and 7.1. -/
public theorem_wanted genealogical_solution_of_migration_recombination
    (S : Type*) [Fintype S] [DecidableEq S] (X : S → Type*) [∀ i, MeasurableSpace (X i)]
    (L : Type*) [Fintype L] [DecidableEq L]
    (r : SitePartition S → ℝ) (hr : ∀ δ, 0 ≤ r δ) (hr1 : ∑ δ, r δ = 1)
    (M : Matrix L L ℝ) (hM : M ∈ rowStochastic ℝ L) :
    let initial (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) :
        L → FiniteMeasure ((i : S) → X i) := fun β => (μ₀ β).toFiniteMeasure
    let solution (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) (t : ℕ) :
        L → FiniteMeasure ((i : S) → X i) := (mreStep (X := X) r M)^[t] (initial μ₀)
    let T := transition (S := S) r M
    let oneBlock (α : L) : LabelledPartition S L := ⟨⊤, fun _ => α⟩
    let limit (q : L → ℝ) (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) :
        FiniteMeasure ((i : S) → X i) :=
      FiniteMeasure.pi fun i => (∑ β, (q β).toNNReal • initial μ₀ β).map (fun x => x i)
    T ∈ rowStochastic ℝ (LabelledPartition S L) ∧
      (∀ (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) (t : ℕ) (σ : LabelledPartition S L),
        labelledRecombinator σ (solution μ₀ t) =
          ∑ τ, ((T ^ t) σ τ).toNNReal • labelledRecombinator τ (initial μ₀)) ∧
      (∀ (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) (t : ℕ) (α : L),
        solution μ₀ t α =
          ∑ τ, ((T ^ t) (oneBlock α) τ).toNNReal • labelledRecombinator τ (initial μ₀)) ∧
      (M.IsPrimitive → ∀ q : L → ℝ, (∀ β, 0 ≤ q β) → ∑ β, q β = 1 → q ᵥ* M = q →
        (∀ i j : S, i ≠ j → ∃ δ, 0 < r δ ∧ δ.part i ≠ δ.part j) →
        ∃ C c : ℝ, 0 ≤ c ∧ c < 1 ∧
          ∀ (μ₀ : L → ProbabilityMeasure ((i : S) → X i)) (α : L) (t : ℕ)
            (A : Set ((i : S) → X i)), MeasurableSet A →
            |(solution μ₀ t α A : ℝ) - (limit q μ₀ A : ℝ)| ≤ C * c ^ t)

end WantedExt.Biology.MigrationRecombinationGenealogyWanted
