/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.IdealBlockChoiceOT
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Examples of the ideal block-choice transfer

The transfers of width one and two are the one-out-of-two and one-out-of-four transfers of bits.
Other examples check that a block is read as unsigned with its top bit most significant, what each
party's output depends on, that a mask on the whole table cancels, and the one-entry table at
width zero.
-/

@[expose] public section

namespace Cslib.Crypto.PPML

-- Width one: one-out-of-two transfer of the bits `m₀` and `m₁`.
private theorem one_out_of_two (m₀ m₁ : Bool) :
    idealBlockChoiceOT 1 ![m₀, m₁] 0 = ((), m₀) ∧
      idealBlockChoiceOT 1 ![m₀, m₁] 1 = ((), m₁) := ⟨rfl, rfl⟩

-- Width two: one-out-of-four transfer of the bits `t₀`, `t₁`, `t₂` and `t₃`.
private theorem one_out_of_four (t₀ t₁ t₂ t₃ : Bool) :
    idealBlockChoiceOT 2 ![t₀, t₁, t₂, t₃] 0 = ((), t₀) ∧
      idealBlockChoiceOT 2 ![t₀, t₁, t₂, t₃] 1 = ((), t₁) ∧
      idealBlockChoiceOT 2 ![t₀, t₁, t₂, t₃] 2 = ((), t₂) ∧
      idealBlockChoiceOT 2 ![t₀, t₁, t₂, t₃] 3 = ((), t₃) := ⟨rfl, rfl, rfl, rfl⟩

-- The block `110` has unsigned value 6, not the signed value -2 and not the reversed value 3.
private theorem unsigned_block (k : Fin (2 ^ 3)) :
    idealBlockChoiceOT 3 (fun j => decide (j = k)) (0b110#3).toFin = ((), decide (k = 6)) := by
  revert k
  decide

-- Two transfers have equal outputs exactly when the two selected bits agree: the outputs say
-- nothing else about the table or the choice.
private theorem outputs_eq_iff {w : ℕ} (b b' : Fin (2 ^ w) → Bool) (c c' : Fin (2 ^ w)) :
    idealBlockChoiceOT w b c = idealBlockChoiceOT w b' c' ↔ b c = b' c' := by
  simp [idealBlockChoiceOT]

-- The sender's output does not depend on the choice.
private theorem sender_output_eq {w : ℕ} (b : Fin (2 ^ w) → Bool) (c c' : Fin (2 ^ w)) :
    (idealBlockChoiceOT w b c).1 = (idealBlockChoiceOT w b c').1 := rfl

-- The receiver's output does depend on it.
private theorem receiver_output_ne :
    (idealBlockChoiceOT 2 ![false, true, true, false] 1).2 ≠
      (idealBlockChoiceOT 2 ![false, true, true, false] 3).2 := by decide

-- If the sender masks every entry of a table `t` with one bit `a`, then `a` and the received bit
-- are XOR shares of the selected entry of `t`.
private theorem masked_table {w : ℕ} (a : Bool) (t : Fin (2 ^ w) → Bool) (c : Fin (2 ^ w)) :
    (a ^^ (idealBlockChoiceOT w (fun k => a ^^ t k) c).2) = t c := by
  simp [idealBlockChoiceOT]

-- Width zero: the table has one entry, which every choice selects.
private theorem width_zero (b : Fin (2 ^ 0) → Bool) (c : Fin (2 ^ 0)) :
    idealBlockChoiceOT 0 b c = ((), b 0) := by
  revert b c
  decide

end Cslib.Crypto.PPML
