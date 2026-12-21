/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsFinite
import Mathlib.Tactic.NormNum

/-!
# Tests for finiteness of solutions of the Lehmer equation

The solutions with two variables and multiplier two form a finite set.
The spoof factorization tests check membership for two copies of $3^1$ and exclude a singleton.
-/

namespace MathlibExtTest.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsFinite

open MetaMathlibExt

example : {x : Fin 2 → ℕ | (∀ i, 2 ≤ x i) ∧
    (2 : ℤ) * ∏ i, ((x i : ℤ) - 1) = ∏ i, (x i : ℤ) - 1}.Finite := by
  have h := MetaMathlibExt.lehmerEquation_solutions_finite 2 (by decide)
  apply (h.image Prod.snd).subset
  intro x hx
  exact ⟨(2, x), ⟨show (0 : ℤ) < 2 from by decide, hx⟩, rfl⟩

-- Two copies of `(3, 1)` give `2 * ((3 - 1) * (3 - 1)) = 3 * 3 - 1`.
example : ({(3, 1), (3, 1)} : Multiset (ℕ × ℕ)) ∈
    {F : Multiset (ℕ × ℕ) | F.card = 2 ∧
      (∃ k : ℤ, IsSpoofLehmer k F) ∧ ¬ IsTrivialSpoof F} := by
  have h := (isSpoofLehmer_nontrivial_iff_of_exponents_eq_one
    {(3, 1), (3, 1)} 2 (by simp)).2 (by norm_num)
  exact ⟨by simp, ⟨2, h.1⟩, h.2⟩

-- A one-factor exponent-one example fails the size requirement, though `1 * (3 - 1) = 3 - 1`.
example : ¬ (IsSpoofLehmer 1 {(3, 1)} ∧ ¬ IsTrivialSpoof {(3, 1)}) := by
  rw [isSpoofLehmer_nontrivial_iff_of_exponents_eq_one _ _ (by simp)]
  simp

-- Client example: retaining only the solutions with multiplier `2` preserves finiteness.
example : {F : Multiset (ℕ × ℕ) | F.card = 2 ∧ IsSpoofLehmer 2 F ∧ ¬ IsTrivialSpoof F}.Finite :=
  (spoofLehmer_finite 2).subset fun _ hF => ⟨hF.1, ⟨2, hF.2.1⟩, hF.2.2⟩

end MathlibExtTest.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsFinite
