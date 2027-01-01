/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.FiniteProductMarginal
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-! # The partitioning process for continuous-time recombination -/

@[expose] public section

namespace WantedExt.Biology.RecombinationPartitioningWanted

open Convexity Filter Finset ProbabilityTheory MathlibExt.Probability.FiniteProductMarginal
open scoped Topology

variable {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, Fintype (X i)]

local notation "𝓟" => Finpartition (univ : Finset (Fin (n + 1)))

open Classical in
/-- **Solution of the recombination equation via the partitioning process.** Baake and Baake's
representation concerns a nonempty finite line of sites with finite allele sets, an initial law
`p₀` on their product, and nonnegative rates `ρ` vanishing on partitions with more than two
blocks. Write `R A` for the product of the block marginals. Each block independently splits
according to the restriction of `A` at rate `ρ A`, summed over `A`. The resulting rate matrix
`Q` gives the law at time `t ≥ 0` in the one-block row of `exp (t Q)`.

The claim is that the mean of `R A p₀` under this law is the unique probability-valued solution
of `p' = ∑ A, ρ A • (R A p - p)` starting at `p₀`, with a right derivative at zero. If every
distinct pair of sites is separated by some positive-rate partition, the singleton partition is
absorbing and its probability tends to one. Under this condition the solution converges to the
product of the one-site marginals of `p₀`, with sum of absolute errors at most `C exp(-c t)` for
some `C, c > 0` and all `t ≥ 0`. For single crossovers (each block of a positive-rate partition
is an interval), separation of neighbours suffices. The all-pairs condition corrects the
neighbour-only hypothesis of Corollary 3.7 (not read; unverified). The source does not prove
the corrected convergence claim or the explicit bound stated here.

Source: [E. Baake and M. Baake, *Ancestral lines under recombination* (§2, §3, Proposition 3.1
and Theorem 3.2; Corollary 3.7 for the neighbour-only version and exponential convergence)
(not read; unverified)][baakeBaake2021ancestral]. -/
public theorem_wanted solution_via_partitioning_process
    (ρ : 𝓟 → ℝ) (hρ : ∀ A, 0 ≤ ρ A) (hparents : ∀ A, 2 < A.parts.card → ρ A = 0)
    (p₀ : StdSimplex ℝ (∀ i, X i)) :
    let R (A : 𝓟) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) := ∏ B ∈ A.parts, marginalAt B p x
    let Q : Matrix 𝓟 𝓟 ℝ := Matrix.of fun P T =>
      ∑ B ∈ P.parts, ∑ A : 𝓟, ρ A *
        ((if T.parts = P.parts.erase B ∪ (A.restrict (subset_univ B)).parts then 1 else 0) -
          (if T = P then 1 else 0))
    let ω (t : ℝ) := ∑ A : 𝓟, ctmcTransition Q t ⊤ A • R A p₀.weights
    let solution (p : ℝ → (∀ i, X i) → ℝ) :=
      p 0 = p₀.weights ∧ ∀ t : ℝ, 0 ≤ t →
        (∀ x, 0 ≤ p t x) ∧ (∑ x, p t x = 1) ∧
        HasDerivWithinAt p (∑ A : 𝓟, ρ A • (R A (p t) - p t)) (Set.Ici 0) t
    let separated (i j : Fin (n + 1)) := ∃ A : 𝓟, 0 < ρ A ∧ A.part i ≠ A.part j
    let singleCrossover :=
      ∀ A : 𝓟, 0 < ρ A → ∀ B ∈ A.parts, Set.OrdConnected (B : Set (Fin (n + 1)))
    IsRateMatrix Q ∧ solution ω ∧ (∀ p, solution p → Set.EqOn p ω (Set.Ici 0)) ∧
      (((∀ i j, i ≠ j → separated i j) ∨
        (singleCrossover ∧ ∀ i j, i.val + 1 = j.val → separated i j)) →
        (∀ t : ℝ, 0 ≤ t → ctmcTransition Q t ⊥ ⊥ = 1) ∧
        Tendsto (fun t => ctmcTransition Q t ⊤ ⊥) atTop (𝓝 1) ∧
        Tendsto ω atTop (𝓝 (R ⊥ p₀.weights)) ∧
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
          ∑ x, |ω t x - R ⊥ p₀.weights x| ≤ C * Real.exp (-c * t))

end WantedExt.Biology.RecombinationPartitioningWanted
