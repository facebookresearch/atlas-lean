/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MSTDCardEight

/-! Tests cover reflection, nonzero integer dilation, and exclusion of an eight-point interval. -/

open scoped Pointwise
open MetaMathlibExt

private def conway : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}

set_option maxRecDepth 8192 in
example : (conway + conway).card = 26 ∧ (conway - conway).card = 25 := by decide

example : IsMSTDSet (({0, 2, 3, 7, 10, 11, 12, 14} : Finset ℤ).image ((↑) : ℤ → ℝ)) := by
  apply (isMSTDSet_int_of_card_eq_eight_iff _ (by decide)).2
  exact ⟨-1, 14, by decide, by decide⟩

example (a b : ℤ) (ha : a ≠ 0) :
    IsMSTDSet ((conway.image (fun s => a * s + b)).image ((↑) : ℤ → ℝ)) := by
  have injective : Function.Injective (fun s : ℤ => a * s + b) :=
    (add_left_injective b).comp (mul_right_injective₀ ha)
  apply (isMSTDSet_int_of_card_eq_eight_iff _ ?_).2 ⟨a, b, ha, rfl⟩
  rw [Finset.card_image_of_injective _ injective]
  decide

-- A nonconstant image would put two points at least fourteen units apart in this interval.
example : ¬ IsMSTDSet (({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ).image ((↑) : ℤ → ℝ)) := by
  let A : Finset ℤ := {0, 1, 2, 3, 4, 5, 6, 7}
  intro h
  obtain ⟨a, b, ha, hA⟩ := (isMSTDSet_int_of_card_eq_eight_iff A (by decide)).mp h
  have mem (s : ℤ) (hs : s ∈ conway) : a * s + b ∈ A := by
    rw [hA]
    exact Finset.mem_image_of_mem _ hs
  have bound (x : ℤ) (hx : x ∈ A) : 0 ≤ x ∧ x ≤ 7 := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have h₀ := bound _ (mem 0 (by decide))
  have h₁₄ := bound _ (mem 14 (by decide))
  omega

example (A : Finset ℤ) (hA : A.card = 8) (h : IsMSTDSet (A.image ((↑) : ℤ → ℝ))) :
    ∃ a b : ℤ, a ≠ 0 ∧ A = conway.image (fun s => a * s + b) :=
  (isMSTDSet_int_of_card_eq_eight_iff A hA).mp h
