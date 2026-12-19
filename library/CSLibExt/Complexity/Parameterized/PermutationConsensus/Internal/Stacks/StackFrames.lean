/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

/-! # Exact reverse-frame emission on two Boolean stacks -/

@[expose] public section

namespace Cslib.Complexity.Internal.StackFrames

open _root_.Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PolynomialEncoding

set_option autoImplicit false

/- Read a complete Boolean word and place its reversed delimiter frame above a suffix. -/
theorem emit_word {J L : Type} [DecidableEq J] {M : L → TM2.Stmt (fun _ : J => Bool) L Bool}
    {a b : J} {self next : L} (hp : M self = emitFrame a b some id self next) (hab : a ≠ b)
    (S : J → List Bool) (v : Bool) :
    RunLe M ((S a).length + 1) ⟨some self, v, S⟩
      ⟨some next, false, update (update S a []) b ((delimit (S a)).reverse ++ S b)⟩ := by
  obtain ⟨T, hr, ha, hb, hf⟩ := emitFrame_run hp hab id (fun _ => rfl)
    (S a) [] v S rfl (by simp)
  have ht : T = update (update S a []) b ((delimit (S a)).reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst k; simpa using hb
    rw [update_of_ne hkb]
    by_cases hka : k = a
    · subst k; simpa using ha
    rw [update_of_ne hka]
    exact hf k hka hkb
  exact (ht ▸ hr).le le_rfl

end Cslib.Complexity.Internal.StackFrames
