/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaDangerSuccessor
import MathlibExt.NumberTheory.Digits.CommaParent

/-!
# Tests for paths in the comma-child graph
-/

namespace MetaMathlibExt

-- In base two the comma-numbers 01 and 11 give the consecutive children 5 and 8.
-- In this window they are in fact the comma successors, as checked by the public criterion.
example : IsCommaSucc 2 4 5 ∧ IsCommaSucc 2 5 8 := by
  exact ⟨(isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)).2
      (Or.inl ⟨by decide, by decide⟩),
    (isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)).2
      (Or.inr ⟨by decide, by decide⟩)⟩

-- The parent theorem alone gives a two-edge decimal path ending at 300.
-- Each step is at most 99, so the preceding vertices are at least 201 and 102.
example : ∃ u v : ℕ, 102 ≤ u ∧ 201 ≤ v ∧
    (∃ y : Fin 10, IsCommaCandidate 10 u y ∧ v = u + 10 * (u % 10) + y.val) ∧
    ∃ z : Fin 10, IsCommaCandidate 10 v z ∧ 300 = v + 10 * (v % 10) + z.val := by
  obtain ⟨v, _, z, hz, h300⟩ := exists_commaParent_of_sq_le 10 300 (by decide) (by decide)
  have hzlt := z.isLt
  have hv : 201 ≤ v := by omega
  obtain ⟨u, _, y, hy, h⟩ := exists_commaParent_of_sq_le 10 v (by decide) (by omega)
  have hylt := y.isLt
  exact ⟨u, v, by omega, hv, ⟨y, hy, h⟩, z, hz, h300⟩

-- The public existence theorem supplies a path at the smallest allowed base.
example : ∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧
    ∀ i, ∃ y : Fin 2, IsCommaCandidate 2 (a i) y ∧ a (i + 1) = a i + 2 * (a i % 2) + y.val :=
  exists_infinite_commaChild_path 2 (by decide)

end MetaMathlibExt
