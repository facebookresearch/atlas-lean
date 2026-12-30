/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Set.Card
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# Counting nondegenerate equilibria of corank-one mass-action networks
-/

namespace MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

/-- **Equilibrium bounds for corank-one mass-action networks.** Consider $n$ reactions on
$n$ species, with nonnegative integer source and product vectors. Let $S$ be the span of the
product-minus-source vectors and suppose $\dim S + 1 = n$. For any strictly positive rate
constants, count the zeros of the mass-action field in each translate of $S$ intersected with
the strictly positive orthant, counting only zeros where the derivative maps $S$ onto $S$.

Each such class contains at most $n$ of these equilibria, and at most two if all classes are
bounded. If every source has total degree at most two, the bound is also two, whether or not
the classes are bounded. In this quadratic case the bound improves to one if the matrix $A$
with one source row per reaction satisfies $Aq = \mathbf{1}$ for some real vector $q$ and a
nonzero coordinatewise nonnegative vector annihilates $S$. Among quadratic networks of the
specified rank and size pattern, three is the least number of species for which some positive
rates and some class attain two.

Source: [M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*
(Theorem 4.16, Corollaries 4.17 and 5.13)][banaji2026positive] (not read; unverified). -/
theorem_wanted corankOne_equilibrium_bounds :
    let positiveClass := fun {n : ℕ} (N : ReactionNetwork (Fin n) (Fin n)) (x₀ : Fin n → ℝ) =>
      {x ∈ N.stoichiometricCompatibilityClass x₀ | ∀ i, 0 < x i}
    let count := fun {n : ℕ} (N : ReactionNetwork (Fin n) (Fin n)) (κ x₀ : Fin n → ℝ) =>
      let S := N.stoichiometricSubspace
      {x ∈ positiveClass N x₀ | N.massActionField κ x = 0 ∧
        S.map (fderiv ℝ (N.massActionField κ) x).toLinearMap = S}.encard
    let quadratic := fun {n : ℕ} (N : ReactionNetwork (Fin n) (Fin n)) =>
      ∀ j, ∑ i, N.src j i ≤ 2
    (∀ (n : ℕ) (N : ReactionNetwork (Fin n) (Fin n)) (κ x₀ : Fin n → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace + 1 = n → (∀ j, 0 < κ j) →
      count N κ x₀ ≤ n ∧
      ((∀ y, Bornology.IsBounded (positiveClass N y)) → count N κ x₀ ≤ 2) ∧
      (quadratic N → count N κ x₀ ≤ 2 ∧
        ((∃ q : Fin n → ℝ, ∀ j, ∑ i, (N.src j i : ℝ) * q i = 1) →
          (∃ ω : Fin n → ℝ, ω ≠ 0 ∧ (∀ i, 0 ≤ ω i) ∧
            ∀ v ∈ N.stoichiometricSubspace, ∑ i, ω i * v i = 0) →
          count N κ x₀ ≤ 1))) ∧
    IsLeast {n : ℕ | ∃ (N : ReactionNetwork (Fin n) (Fin n)) (κ x₀ : Fin n → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace + 1 = n ∧ (∀ j, 0 < κ j) ∧
      quadratic N ∧ count N κ x₀ = 2} 3

end MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
