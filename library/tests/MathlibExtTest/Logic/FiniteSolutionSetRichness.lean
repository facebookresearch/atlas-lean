/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.FiniteSolutionSetRichness

/-! Tests for the richness predicate of a finite solution set. -/

namespace MathlibExtTest.Logic.FiniteSolutionSetRichness

open MathlibExt.Logic.FiniteSolutionSetRichnessWanted
open scoped Matrix

/-- The supplied predicate unfolds to its three-part characterization. -/
example (n : ℕ) (P Q : List (MvPolynomial (Fin n) ℝ)) (S : Finset (Fin n → ℝ))
    (hS : S.Nonempty) (hzeros : ∀ a ∈ S, ∀ p ∈ P, MvPolynomial.eval a p = 0)
    (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (richUpToDegree n P Q S hS hzeros d δ hδ k ε hε).1 ↔
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (uniformMomentMatrix n d S)) μ →
        μ ≠ 0 → δ ≤ μ) ∧
      (∀ c : degreeMonomials n d → ℝ, uniformMomentMatrix n d S *ᵥ c = 0 →
        ∃ multipliers : Fin P.length → MvPolynomial (Fin n) ℝ,
          (∑ m : degreeMonomials n d, MvPolynomial.monomial m.val (c m)) =
            ∑ i : Fin P.length, multipliers i * P[i] ∧
          ∀ i : Fin P.length, multipliers i * P[i] ≠ 0 →
            (multipliers i * P[i]).totalDegree ≤ k) ∧
      (∀ a ∈ S, ∀ q ∈ Q, ε < MvPolynomial.eval a q) :=
  (richUpToDegree n P Q S hS hzeros d δ hδ k ε hε).2

/-- The moment matrix of the empty set is zero. -/
example (n d : ℕ) (i j : degreeMonomials n d) :
    uniformMomentMatrix n d ∅ i j = 0 := by
  simp [uniformMomentMatrix]

/-- Evaluating the zero exponent vector gives `1`. -/
example (n d : ℕ) (a : Fin n → ℝ) (m : degreeMonomials n d) (hm : m.val = 0) :
    monomialVector n d a m = 1 := by
  simp [monomialVector, hm]

end MathlibExtTest.Logic.FiniteSolutionSetRichness
