/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.QTSPP
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the q-TSPP theorem

The theorem determines the generating polynomials of the boxes of size `1`, `2` and `3`, hence the
numbers `5` and `16` of totally symmetric plane partitions in the last two. The partition with one
cell and a set that is not symmetric check the definitions.
-/

public section

namespace MathlibExtTest.Combinatorics.QTSPP

open Polynomial MathlibExt.Combinatorics.QTSPPWanted.QTSPP

private lemma one_sub_ne (k : ℕ) (hk : k ≠ 0) : (1 - X ^ k : ℤ[X]) ≠ 0 := fun h => by
  have h' := congrArg (Polynomial.eval 0) h
  simp [hk] at h'

private lemma prod_two (f : ℕ → ℤ[X]) :
    ∏ c ∈ sortedTriples 2, f (coordinateSum c) = f 0 * (f 1 * (f 2 * f 3)) := by
  have h : sortedTriples 2 = {(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

private lemma prod_three (f : ℕ → ℤ[X]) :
    ∏ c ∈ sortedTriples 3, f (coordinateSum c) =
      f 0 * (f 1 * (f 2 * (f 2 * (f 3 * (f 4 * (f 3 * (f 4 * (f 5 * f 6)))))))) := by
  have h : sortedTriples 3 = {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2), (0, 2, 2),
      (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

/-- In the box of size `1` the generating polynomial is `1 + q`. -/
theorem generatingPolynomial_one : generatingPolynomial 1 = 1 + X := by
  have h := q_tspp 1
  have h1 : sortedTriples 1 = {(0, 0, 0)} := by decide
  rw [h1, Finset.prod_singleton, Finset.prod_singleton] at h
  change _ * (1 - X ^ 1) = 1 - X ^ 2 at h
  refine mul_right_cancel₀ (one_sub_ne 1 (by decide)) ?_
  linear_combination h

/-- In the box of size `2` the generating polynomial is `1 + q + q ^ 2 + q ^ 3 + q ^ 4`. -/
theorem generatingPolynomial_two :
    generatingPolynomial 2 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  have h := q_tspp 2
  rw [prod_two fun s => 1 - X ^ (s + 1), prod_two fun s => 1 - X ^ (s + 2)] at h
  refine mul_right_cancel₀ (mul_ne_zero (one_sub_ne 1 (by decide)) (mul_ne_zero
    (one_sub_ne 2 (by decide)) (mul_ne_zero (one_sub_ne 3 (by decide))
      (one_sub_ne 4 (by decide))))) ?_
  linear_combination h

/-- In the box of size `3` the generating polynomial is
`(1 + q ^ 3) (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 + q ^ 7)`. -/
theorem generatingPolynomial_three :
    generatingPolynomial 3 =
      (1 + X ^ 3) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) := by
  have h := q_tspp 3
  rw [prod_three fun s => 1 - X ^ (s + 1), prod_three fun s => 1 - X ^ (s + 2)] at h
  have n (k : ℕ) : (1 - X ^ (k + 1) : ℤ[X]) ≠ 0 := one_sub_ne (k + 1) (Nat.succ_ne_zero k)
  refine mul_right_cancel₀ (mul_ne_zero (n 0) (mul_ne_zero (n 1) (mul_ne_zero (n 2)
    (mul_ne_zero (n 2) (mul_ne_zero (n 3) (mul_ne_zero (n 4) (mul_ne_zero (n 3)
      (mul_ne_zero (n 4) (mul_ne_zero (n 5) (n 6)))))))))) ?_
  linear_combination h

private lemma eval_one (n : ℕ) :
    Polynomial.eval 1 (generatingPolynomial n) = ((tspps n).card : ℤ) := by
  rw [generatingPolynomial, eval_finsetSum]
  simp

/-- There are five totally symmetric plane partitions in the box of size `2`. -/
theorem card_tspps_two : (tspps 2).card = 5 := by
  have h := eval_one 2
  have e : Polynomial.eval 1 (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℤ[X]) = 5 := by simp
  rw [generatingPolynomial_two, e] at h
  exact_mod_cast h.symm

/-- There are sixteen totally symmetric plane partitions in the box of size `3`. -/
theorem card_tspps_three : (tspps 3).card = 16 := by
  have h := eval_one 3
  have e : Polynomial.eval 1 ((1 + X ^ 3) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) : ℤ[X]) = 16 := by
    simp
  rw [generatingPolynomial_three, e] at h
  exact_mod_cast h.symm

/-- The partition with one cell is counted, with one orbit. -/
example : ({(0, 0, 0)} : Finset Cell) ∈ tspps 2 ∧ orbitCount {(0, 0, 0)} = 1 := by
  refine ⟨?_, by decide⟩
  simp only [tspps, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨by decide, fun a b hba ha => ?_, fun i j k h => ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha ⊢
    subst ha
    exact le_antisymm hba (zero_le (a := b))
  · simp only [Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    omega

/-- A finite set that fails symmetry is not counted in `tspps 2`. -/
example : ({(0, 0, 0), (0, 0, 1)} : Finset Cell) ∉ tspps 2 := by
  simp only [tspps, Finset.mem_filter, not_and]
  intro _ h
  exact absurd (h.2 0 0 1 (by decide)).1 (by decide)

end MathlibExtTest.Combinatorics.QTSPP
