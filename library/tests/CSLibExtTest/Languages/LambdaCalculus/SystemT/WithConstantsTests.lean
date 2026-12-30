/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.SystemT.WithConstants

/-!
# Tests for System T with constants
-/

namespace Cslib.Languages.LambdaCalculus.SystemT.WithConstants.Tests

open scoped CslibStlc

/-- The partial application `R_nat 0 (λ n. λ r. r)` is a normal form of function type. -/
example (t : Tm [] (Ty.nat ⇒ Ty.nat)) :
    ¬ Step (.app (.app (.natRec .nat) .zero) (.lam (.lam (.var .zero)))) t := by
  intro h
  repeat' cases ‹Step _ _›

/-- A redex in the base can step even before the recursor receives its last argument. -/
example (v : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat)) :
    Step (.app (.app (.natRec .nat) (.app (.lam (.var .zero)) .zero)) v)
      (.app (.app (.natRec .nat) .zero) v) :=
  .appFun (.appArg .beta)

/-- The zero rule can return an unapplied successor at function type. -/
example (v : Tm [] (Ty.nat ⇒ (Ty.nat ⇒ Ty.nat) ⇒ Ty.nat ⇒ Ty.nat)) :
    Step (.app (.app (.app (.natRec _) .succ) v) .zero) .succ := .natRecZero

/-- At function type the predecessor and the recursive result cannot be interchanged. -/
example (v : Tm [Ty.nat] (Ty.nat ⇒ (Ty.nat ⇒ Ty.nat) ⇒ Ty.nat ⇒ Ty.nat)) :
    Step (.app (.app (.app (.natRec _) .succ) v) (.app .succ (.var .zero)))
      (.app (.app v (.var .zero)) (.app (.app (.app (.natRec _) .succ) v) (.var .zero))) :=
  .natRecSucc

/-- In `λ x. (λ y. λ z. y) x`, contracting under the outer binder does not capture `x`. -/
example : Step (.lam (.app (.lam (.lam (.var (.succ .zero)))) (.var .zero)) :
    Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat)) (.lam (.lam (.var (.succ .zero)))) :=
  .lam .beta

end Cslib.Languages.LambdaCalculus.SystemT.WithConstants.Tests
