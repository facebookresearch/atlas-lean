/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoRectangleSourceCoding

namespace InformationTheory

-- The four vertices are (±1,0) and (0,±1).
private abbrev DiamondCode (m n : ℕ) : Prop :=
  ∃ (ex : Fin 2 ⊕ Unit → Fin m) (ey : Unit ⊕ Fin 2 → Fin n)
    (dec : Fin m × Fin n → (Fin 2 × Unit) ⊕ (Unit × Fin 2)),
    (∀ a c, dec (ex (.inl a), ey (.inl c)) = .inl (a, c)) ∧
    (∀ b d, dec (ex (.inr b), ey (.inr d)) = .inr (b, d))

private lemma diamondCriterion (m n : ℕ) :
    DiamondCode m n ↔ (3 ≤ m ∧ 2 ≤ n) ∨ (2 ≤ m ∧ 3 ≤ n) := by
  apply (two_rectangle_source_coding (Fin 2) Unit Unit (Fin 2) (Fin m) (Fin n)).trans
  simp; omega

-- Four joint message pairs are not sufficient. A third label on either side suffices.
example : ¬ DiamondCode 2 2 ∧ DiamondCode 2 3 ∧ DiamondCode 3 2 := by
  simp only [diamondCriterion]
  decide

end InformationTheory
