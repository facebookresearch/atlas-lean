/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.Arithmetic
import CSLibExt.Logics.Hoare.ForwardAssignment

/-!
# Test for forward assignment in arithmetic

The formula for the assignment of the successor of a variable initially equal to zero
holds precisely when the new value is one, regardless of the other variable's value.
-/

namespace CSLibExtTest.Logics.Hoare.ForwardAssignment

open FirstOrder.Language Cslib.Logic.FOL Cslib.StrongestPostcondition Function

example (t : Bool → ℕ) :
    let x : ArithmeticLanguage.Term Bool := .var false
    let e : ArithmeticLanguage.Term Bool := .func .succ (fun _ ↦ x)
    let ρ := update id false true
    let bindZ : Bool → Bool ⊕ Fin 1 := update Sum.inl true (Sum.inr 0)
    Formula.Realize ((rename ρ (x.equal Arithmetic.zeroTerm) ⊓
      (Term.var (Sum.inl false)).bdEqual (renameTerm ρ (e.relabel Sum.inl))).relabel bindZ).ex t ↔
      t false = 1 := by
  intro x e ρ bindZ
  have rule := sp_assign (x.equal Arithmetic.zeroTerm) e false true (by decide)
    (by decide) (by decide) t
  refine rule.symm.trans ?_
  change (∃ s : Bool → ℕ, s false = 0 ∧ update s false (s false + 1) = t) ↔ _
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [update_self, hs]
  · intro ht
    refine ⟨update t false 0, update_self .., ?_⟩
    rw [update_self, update_idem, Nat.zero_add, ← ht, update_eq_self]

end CSLibExtTest.Logics.Hoare.ForwardAssignment
