/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.CommutativeActionLogic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! # Derivations in CommACTω -/

namespace MathlibExt.CommutativeActionLogic.Tests

open Formula

variable (a b c : Formula ℕ)

-- The axioms: identity, `0` on the left and `⊢ 1`.
example : Derivable {a} a := .ax a
example : Derivable {zero, a} c := .zeroL
example : Derivable (0 : Multiset (Formula ℕ)) one := .oneR

-- The right residual rule gives `⊢ a ⊸ a`, and the left one `a, a ⊸ b ⊢ b`.
example : Derivable 0 (imp a a) := .impR (.ax a)
example : Derivable {imp a b, a} b := .impL (Γ := 0) (.ax a) (.ax b)

-- The product commutes, since antecedents are multisets: `a · b ⊢ b · a`.
example : Derivable {mul a b} (mul b a) := by
  refine .mulL ?_
  have h := Derivable.mulR (.ax b) (.ax a)
  rw [Multiset.singleton_add] at h
  exact Multiset.cons_swap b a 0 ▸ h

-- The right star rule with no premises gives `⊢ a*`, and with two premises `a, a ⊢ a*`.
example : Derivable 0 (star a) := by
  simpa using Derivable.starR 0 (fun _ => 0) (a := a) (fun i => i.elim0)
example : Derivable {a, a} (star a) := by
  simpa [Finset.card_univ, Fintype.card_fin, Multiset.nsmul_singleton, Multiset.replicate_succ]
    using Derivable.starR 2 (fun _ => {a}) (fun _ => .ax a)

-- The ω-rule, with one premise `aⁿ ⊢ a*` for each `n`, gives `a* ⊢ a*`.
example : Derivable {star a} (star a) := by
  refine .starL fun n => ?_
  simpa [Finset.card_univ, Fintype.card_fin, Multiset.nsmul_singleton]
    using Derivable.starR n (fun _ => {a}) (fun _ => .ax a)

-- Cut composes `a ⊢ a ∨ b` and `a ∨ b ⊢ a ∨ b` into `a ⊢ a ∨ b`.
example : Derivable {a} (join a b) := by
  simpa using Derivable.cut (Γ := 0) (Derivable.joinR₁ (b := b) (.ax a)) (.ax (join a b))

-- Meet on the left picks either component.
example : Derivable {meet a b} b := .meetL₂ (.ax b)

end MathlibExt.CommutativeActionLogic.Tests
