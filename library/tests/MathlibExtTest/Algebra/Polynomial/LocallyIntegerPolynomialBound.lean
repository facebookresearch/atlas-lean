/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.Tactic.NormNum

/-! # Tests for the polynomial growth criterion for LIP functions -/

open MetaMathlibExt Polynomial

-- The linear polynomial represented by the evaluation map takes the expected signed values.
example :
    let f := polynomialToLIP Set.univ (C 3 * X + C 2)
    (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨-2, Set.mem_univ _⟩ = -4 ∧
      (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨3, Set.mem_univ _⟩ = 11 := by
  norm_num [polynomialToLIP_apply]

-- Compute the degree-zero growth bound without the criterion.
private theorem constant_bound (x : (Set.univ : Set ℤ)) :
    |((polynomialToLIP Set.univ (C (-3)) : _ → ℤ) x : ℝ)| ≤ 3 * |((x : ℤ) : ℝ)| ^ 0 := by
  norm_num [polynomialToLIP_apply]

-- Independently exhibit the integer polynomial witness for the same constant function.
example :
    (⟨fun _ => (-3 : ℤ), mem_lipSubring_iff.mpr (fun _ => ⟨C (-3), by simp⟩)⟩ :
      lipSubring (Set.univ : Set ℤ)) ∈ (polynomialToLIP Set.univ).range := by
  refine ⟨C (-3), Subtype.ext (funext fun x => ?_)⟩
  simp only [polynomialToLIP_apply, eval_C]

-- A client of the public criterion with the independently computed bound.
example : polynomialToLIP Set.univ (C (-3)) ∈ (polynomialToLIP Set.univ).range := by
  have := (Set.infinite_univ (α := ℤ)).to_subtype
  exact mem_range_polynomialToLIP_of_bound 3 0 _
    ((Set.infinite_univ (α := (Set.univ : Set ℤ))).mono fun x _ => constant_bound x)
