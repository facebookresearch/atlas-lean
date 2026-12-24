/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOneBase
import Mathlib.Tactic.NormNum

/-! # Tests for bases of a spoof Lehmer factorization not being one modulo one another

The factorizations `3 · 3` (a `2`-Lehmer factorization) and `2 · 2` (a `3`-Lehmer factorization)
are nontrivial, so no base is one modulo a base. The trivial factorization `1 · 1` is a `k`-Lehmer
factorization for every `k` and its base `1` is one modulo itself, so the nontriviality hypothesis
cannot be dropped.
-/

namespace MathlibExtTest.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOneBase

open MetaMathlibExt

private theorem threeThree_not_trivial : ¬ IsTrivialSpoof (spoofOfBases {3, 3}) := by
  intro h
  have hm : (3, 1) ∈ spoofOfBases {3, 3} := by
    rw [spoofOfBases_three_three]
    simp
  have eq := h (3, 1) hm
  norm_num at eq

private theorem twoTwo_map : spoofOfBases ({2, 2} : Multiset ℕ) = {(2, 1), (2, 1)} := by
  simp [spoofOfBases]

private theorem twoTwo_lehmer : IsSpoofLehmer 3 (spoofOfBases {2, 2}) := by
  rw [twoTwo_map]
  refine ⟨by simp [IsSpoofFactorization], by norm_num [spoofEval, spoofTotient], Or.inl (by simp)⟩

private theorem twoTwo_not_trivial : ¬ IsTrivialSpoof (spoofOfBases {2, 2}) := by
  intro h
  have hm : (2, 1) ∈ spoofOfBases {2, 2} := by
    rw [twoTwo_map]
    simp
  have eq := h (2, 1) hm
  norm_num at eq

/-- In `3 · 3` the base `3` is not one modulo itself (the case `i = j`). -/
example : ¬ 3 ≡ 1 [MOD 3] :=
  spoofLehmer_base_not_modEq_one_base {3, 3} 2
    (spoofOfBases_three_three ▸ isSpoofLehmer_three_three) threeThree_not_trivial
    3 (by simp) 3 (by simp)

/-- In `2 · 2` the base `2` is not one modulo itself. -/
example : ¬ 2 ≡ 1 [MOD 2] :=
  spoofLehmer_base_not_modEq_one_base {2, 2} 3 twoTwo_lehmer twoTwo_not_trivial
    2 (by simp) 2 (by simp)

/-- The trivial factorization `1 · 1` is `k`-Lehmer for every `k`, and its base `1` is one modulo
itself, so the conclusion fails without the nontriviality hypothesis. -/
example (k : ℤ) : IsSpoofLehmer k (spoofOfBases {1, 1}) ∧ 1 ≡ 1 [MOD 1] := by
  have hmap : spoofOfBases ({1, 1} : Multiset ℕ) = {(1, 1), (1, 1)} := by
    simp [spoofOfBases]
  rw [hmap]
  exact ⟨isSpoofLehmer_one_one k Nat.one_pos Nat.one_pos, rfl⟩

end MathlibExtTest.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOneBase
