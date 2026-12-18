/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexAdd
import MathlibExt.NumberTheory.LexMinimalExtensionMonoidFixedPrefixBasis

open MetaMathlibExt

-- The empty prefix has only the zero extension, so the basis is empty.
example (B : Set (ℕ → ℕ)) :
    IsAddMonoidBasis
        (AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 0} : Set (ℕ → ℕ)) B ↔
      B = ∅ := by
  rw [isAddMonoidBasis_closure_lexMinimalExtensionsOf_iff]
  suffices {η : ℕ → ℕ | IsAtomicBinomidIndex η ∧ IsLexMinimalExtensionOf η 0} = ∅ by
    rw [this]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro η ⟨hatom, hη⟩
  exact hatom.2.1 (hη.eq_of_prefix_eq (isLexMinimalExtensionOf_zero 0) (by simp))

private theorem const_isLexMinimalExtensionOf_one (c : ℕ) :
    IsLexMinimalExtensionOf (fun _ => c) 1 := by
  simpa using isLexMinimalExtensionOf_of_sum_period (isBinomidIndex_const c)
    (p := 1) (N := 0) Nat.one_pos (by simp [Nat.add_mul])

-- At prefix length one, constant one is the unique basis element.
example : IsAddMonoidBasis
    (AddSubmonoid.closure {η : ℕ → ℕ | IsLexMinimalExtensionOf η 1} : Set (ℕ → ℕ))
    {fun _ : ℕ => 1} := by
  apply (isAddMonoidBasis_closure_lexMinimalExtensionsOf_iff 1 _).mpr
  ext η
  constructor
  · rintro (rfl : η = fun _ => 1)
    exact ⟨isAtomicBinomidIndex_one, const_isLexMinimalExtensionOf_one 1⟩
  · rintro ⟨hatom, hη⟩
    have heq : η = fun _ => η 0 :=
      hη.eq_of_prefix_eq (const_isLexMinimalExtensionOf_one (η 0)) (by
        intro i hi
        have : i = 0 := Nat.lt_one_iff.mp hi
        simp [this])
    have hpos : 0 < η 0 := Nat.pos_of_ne_zero fun h => hatom.2.1 (heq.trans (by
      funext i
      exact h))
    have hsplit : η = (fun _ => 1) + fun _ => η 0 - 1 := by
      funext i
      have hi := congrFun heq i
      change η i = η 0 at hi
      change η i = 1 + (η 0 - 1)
      omega
    obtain h | h := hatom.2.2 _ _ (isBinomidIndex_const 1) (isBinomidIndex_const (η 0 - 1)) hsplit
    · exact (Nat.one_ne_zero (congrFun h 0)).elim
    · have hsub : η 0 - 1 = 0 := congrFun h 0
      rw [Set.mem_singleton_iff]
      exact heq.trans (by rw [show η 0 = 1 by omega])
