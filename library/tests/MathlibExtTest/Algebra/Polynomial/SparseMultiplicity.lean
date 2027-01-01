/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.SparseMultiplicity
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! # Sharp multiplicity bounds and the excluded point -/

open Polynomial

variable {K : Type*} [Field K]

/-- At zero even a single term can have multiplicity five. -/
example : rootMultiplicity (0 : K) (X ^ 5) = 5 := by
  simpa using rootMultiplicity_X_sub_C_pow (0 : K) 5

variable [CharZero K] [IsAlgClosed K]

/-- For `X^5 + C a`, subtracting its value at a unit gives a simple root there for every `a`. -/
example (a : K) (b : Kˣ) :
    let p := X ^ 5 + C a
    rootMultiplicity (b : K) (p - C (p.eval (b : K))) = 1 := by
  intro p
  have hs : p.support.erase 0 = {5} := by
    ext j
    cases j <;> simp [p]
  obtain ⟨h, hle⟩ := SparseMultiplicity.bound p b 1 le_rfl (by rw [hs, Finset.card_singleton])
  refine le_antisymm hle (h.2 ?_)
  change (X - C (b : K)) ^ 1 ∣ p - C (p.eval (b : K))
  rw [pow_one]
  exact X_sub_C_dvd_sub_C_eval

/-- Subtracting the value of `X² - 2X` at one produces a double root there. -/
example :
    let p : K[X] := X ^ 2 + C (-2) * X
    rootMultiplicity 1 (p - C (p.eval 1)) = 2 := by
  intro p
  have hs : p.support = {2, 1} := by
    simpa [p] using support_binomial (k := 2) (m := 1) (by decide)
      (one_ne_zero : (1 : K) ≠ 0) (neg_ne_zero.mpr two_ne_zero)
  obtain ⟨h, hle⟩ := SparseMultiplicity.bound p 1 2 (by decide) (by rw [hs]; decide)
  refine le_antisymm hle (h.2 ?_)
  change (X - C (1 : K)) ^ 2 ∣ p - C (p.eval 1)
  apply dvd_of_eq
  simp [p, C_ofNat]
  ring
