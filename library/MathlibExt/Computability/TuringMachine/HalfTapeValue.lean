/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Nat.Digits.Defs

/-!
# The numerical value of a half-tape

For a positive alphabet size `p`, a half-tape over `Fin p` is a finite string of digits
padded with zeros. The digit nearest the head is least significant. A head move pops a digit
from one half-tape and pushes the scanned digit onto the other. The lemmas below express these
operations as division with remainder and multiplication with addition, respectively.
-/

@[expose] public section

namespace Turing.ListBlank

variable {p : ℕ} [hp : NeZero p]

/-- For positive `p`, read a zero-padded half-tape over `Fin p` in base `p`, starting with the
least significant digit. For `p = 1` the only tape has value zero. -/
def radixValue (s : ListBlank (Fin p)) : ℕ :=
  s.liftOn (fun l ↦ Nat.ofDigits p (l.map Fin.val)) <| by
    rintro l _ ⟨n, rfl⟩
    rw [List.map_append, List.map_replicate]
    exact (Nat.ofDigits_append_replicate_zero _).symm

/-- For positive `p`, pushing a digit `a` of `Fin p` onto a zero-padded half-tape multiplies
its value by `p` and adds `a`. -/
theorem radixValue_cons (a : Fin p) (s : ListBlank (Fin p)) :
    (s.cons a).radixValue = a.val + p * s.radixValue := by
  induction s using ListBlank.induction_on with
  | h l => rfl

/-- For positive `p`, the first digit of a zero-padded half-tape over `Fin p` is the remainder
of its value modulo `p`. -/
theorem head_val_eq_radixValue_mod (s : ListBlank (Fin p)) :
    s.head.val = s.radixValue % p := by
  obtain ⟨a, t, rfl⟩ := s.exists_cons
  rw [head_cons, radixValue_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

/-- For positive `p`, dropping the first digit of a zero-padded half-tape over `Fin p` divides
its value by `p`, rounding down. -/
theorem radixValue_tail (s : ListBlank (Fin p)) :
    s.tail.radixValue = s.radixValue / p := by
  obtain ⟨a, t, rfl⟩ := s.exists_cons
  rw [tail_cons, radixValue_cons, Nat.add_mul_div_left _ _ (NeZero.pos p),
    Nat.div_eq_of_lt a.isLt, zero_add]

/-- For positive `p`, the value determines the entire zero-padded half-tape over `Fin p`. -/
theorem radixValue_injective : Function.Injective (radixValue (p := p)) := by
  intro s t h
  apply ListBlank.ext
  intro i
  induction i generalizing s t with
  | zero =>
    apply Fin.ext
    rw [nth_zero, nth_zero, head_val_eq_radixValue_mod, head_val_eq_radixValue_mod, h]
  | succ i ih =>
    rw [nth_succ, nth_succ]
    exact ih (by rw [radixValue_tail, radixValue_tail, h])

end Turing.ListBlank
