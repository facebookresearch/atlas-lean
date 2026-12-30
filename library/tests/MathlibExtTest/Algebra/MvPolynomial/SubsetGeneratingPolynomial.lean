/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MvPolynomial.SubsetGeneratingPolynomial
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Tests for the generating polynomial of masses on subsets

The masses that put `a` on the empty set and nothing elsewhere have the constant polynomial `a` as
generating polynomial. The masses that put `1` on the subsets with `k` elements and nothing
elsewhere have the elementary symmetric polynomial of degree `k` as generating polynomial. For
complex masses on the subsets of `Fin n`, the generating polynomial is of degree at most one in
every variable and its coefficient of the product of the variables indexed by `S` is the mass at
`S`.
-/

namespace MathlibExtTest.Algebra.MvPolynomial.SubsetGeneratingPolynomial

open _root_.MvPolynomial

/-- The masses that put `a` on the empty set and nothing elsewhere have the constant polynomial `a`
as generating polynomial. -/
theorem subsetGeneratingPolynomial_empty_mass {n : ℕ} (a : ℂ) :
    subsetGeneratingPolynomial (fun S : Finset (Fin n) => if S = ∅ then a else 0) = C a := by
  rw [subsetGeneratingPolynomial_eq, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    simp [hS]
  · simp

/-- The masses that put `1` on the subsets with `k` elements and nothing elsewhere have the
elementary symmetric polynomial of degree `k` as generating polynomial. -/
theorem subsetGeneratingPolynomial_card_eq {σ R : Type*} [Fintype σ] [CommSemiring R] (k : ℕ) :
    subsetGeneratingPolynomial (fun S : Finset σ => if S.card = k then (1 : R) else 0) =
      esymm σ R k := by
  classical
  rw [subsetGeneratingPolynomial_eq, esymm, Finset.powersetCard_eq_filter, Finset.powerset_univ,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

/-- For complex masses on the subsets of `Fin n`, the generating polynomial is of degree at most one
in every variable, and its coefficient of the product of the variables indexed by `S` is the mass at
`S`. -/
theorem subsetGeneratingPolynomial_complex {n : ℕ} (c : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    (∀ i, (subsetGeneratingPolynomial c).degreeOf i ≤ 1) ∧
      (subsetGeneratingPolynomial c).coeff (∑ j ∈ S, Finsupp.single j 1) = c S :=
  ⟨degreeOf_subsetGeneratingPolynomial_le_one c, coeff_subsetGeneratingPolynomial c S⟩

example {n : ℕ} :
    (X 0 + X 1 : MvPolynomial (Fin (n + 2)) ℂ) =
      subsetGeneratingPolynomial fun S => (X 0 + X 1 : MvPolynomial (Fin (n + 2)) ℂ).coeff
        (∑ j ∈ S, Finsupp.single j 1) := by
  refine eq_subsetGeneratingPolynomial_of_degreeOf_le_one fun i => ?_
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_) <;>
    rw [degreeOf_X] <;> split_ifs <;> simp

end MathlibExtTest.Algebra.MvPolynomial.SubsetGeneratingPolynomial
