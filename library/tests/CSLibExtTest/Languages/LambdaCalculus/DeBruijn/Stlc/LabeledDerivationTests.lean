/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.LabeledDerivation

/-!
# Tests for labeled implicational derivations
-/

namespace Cslib.Languages.LambdaCalculus.Stlc

open scoped CslibStlc

variable {Base : Type*} (A B : Ty Base)

-- Both -4 and 7 are fresh in the empty context. Renaming this binder and its one use
-- gives the same term in this example.
example :
    (LabeledDerivation.impI (Γ := ∅) (-4) A (B := A) (by simp) (.ass (-4) rfl)).toTm =
    (LabeledDerivation.impI (Γ := ∅) 7 A (B := A) (by simp) (.ass 7 rfl)).toTm := rfl

-- An inner introduction must not capture the leaf discharged by the outer one.
example :
    (LabeledDerivation.impI (Γ := ∅) 2 A (B := A ⇒ A) (by simp)
      (.impI 3 A (by simp [LabeledCtx.snoc, AList.mem_keys]) (.ass 2 rfl))).toTm =
      .lam (.lam (.var (.succ .zero))) := rfl

-- Even at equal types the free label stays distinct from the fresh binder. The
-- first discharge is vacuous; the second uses the new hypothesis instead.
example :
    (LabeledDerivation.impI (Γ := AList.singleton (-2) A) 3 A (B := A) (by simp [AList.mem_keys])
      (.ass (-2) rfl)).toTm = .lam (.var (.succ .zero)) := rfl

example :
    (LabeledDerivation.impI (Γ := AList.singleton (-2) A) 3 A (B := A) (by simp [AList.mem_keys])
      (.ass 3 rfl)).toTm = .lam (.var .zero) := rfl

-- Discharge two uses of the same label, one in each minor premise.
example :
    (LabeledDerivation.impI (Γ := AList.singleton 8 (A ⇒ A ⇒ B)) 4 A (B := B)
      (by simp [AList.mem_keys])
      (.impE (A := A) (.impE (A := A) (.ass 8 rfl) (.ass 4 rfl)) (.ass 4 rfl))).toTm =
      .lam (.app (.app (.var (.succ .zero)) (.var .zero)) (.var .zero)) := rfl

-- A name already in use is not fresh, and an undeclared name cannot label a leaf.
example : ¬ ((3 : ℤ) ∉ (AList.singleton 3 A : LabeledCtx Base)) := by simp [AList.mem_keys]

example : (AList.singleton (3 : ℤ) A : LabeledCtx Base).lookup 4 ≠ some B := by
  simp [AList.lookup, AList.singleton, List.dlookup_cons_ne]

end Cslib.Languages.LambdaCalculus.Stlc
