/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SylverCoinageFourNumericalSemigroupFourPseudoSymmetricIff

open MetaMathlibExt

-- For consecutive odd generators, reflection works in both directions across the midpoint.
example {a F : ℕ} (ha : 4 < a) (ho : Odd a)
    (hmin : a ∉ AddSubmonoid.closure ({4} : Set ℕ))
    (hnext : a + 2 ∉ AddSubmonoid.closure ({4, a} : Set ℕ))
    (hg : F ∉ AddSubmonoid.closure ({4, a, a + 2} : Set ℕ))
    (hm : ∀ n, F < n → n ∈ AddSubmonoid.closure ({4, a, a + 2} : Set ℕ)) :
    Even F ∧ ∀ x < F / 2, x ∉ AddSubmonoid.closure ({4, a, a + 2} : Set ℕ) ↔
      F - x ∈ AddSubmonoid.closure ({4, a, a + 2} : Set ℕ) := by
  obtain ⟨he, hr⟩ := (numericalSemigroup_four_pseudoSymmetric_iff ha (by omega)
    hmin hnext hg hm).mpr ⟨ho, rfl⟩
  refine ⟨he, fun x hx => ?_⟩
  exact (hr x (by omega) hx.ne).not.trans not_not

-- In particular pseudo-symmetry puts the larger generator in the other odd residue class.
example {a b F : ℕ} (ha : 4 < a) (hab : a < b)
    (hmin : a ∉ AddSubmonoid.closure ({4} : Set ℕ))
    (hnext : b ∉ AddSubmonoid.closure ({4, a} : Set ℕ))
    (hg : F ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (hm : ∀ n, F < n → n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (he : Even F) (hr : ∀ x ≤ F, x ≠ F / 2 →
      (x ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) ↔
        F - x ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ))) :
    Odd b ∧ a % 4 ≠ b % 4 := by
  obtain ⟨⟨k, hk⟩, eq⟩ :=
    (numericalSemigroup_four_pseudoSymmetric_iff ha hab hmin hnext hg hm).mp ⟨he, hr⟩
  exact ⟨⟨k + 1, by omega⟩, by omega⟩
