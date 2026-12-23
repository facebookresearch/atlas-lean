/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Measure

/-!
# Tests: time polynomial in a size measure

The word of `2 ^ n` ones is computable from `n` in unary in time polynomial in `2 ^ n`, although
its length is not bounded by a polynomial in the length of the input.
-/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

private theorem foldl_double (k j : ℕ) :
    (List.replicate k true).foldl (fun s _ => s ++ s) (List.replicate j true) =
      List.replicate (j * 2 ^ k) true := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, List.replicate_append_replicate, ih, pow_succ',
      ← mul_assoc, mul_two]

private theorem isPolyTimeIn_double : IsPolyTimeIn (fun n : ℕ => 2 ^ n)
    (fun n => bitEncode (List.replicate n true, List.replicate 1 true))
    (fun n => bitEncode (List.replicate (2 ^ n) true)) := by
  have h := IsPolyTimeIn.foldl (m := fun n : ℕ => 2 ^ n)
    (g := fun q : Bool × List Bool => q.2 ++ q.2)
    (PolyTime.comp2 PolyTime.snd PolyTime.snd PolyTime.append) (fun n => List.replicate n true)
    (fun _ => List.replicate 1 true) (Polynomial.C 3 * Polynomial.X)
    (fun n => by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      rw [PolyTime.len_bits, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega)
    (fun n k => by
      have : 2 ^ min k n ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (min_le_right _ _)
      rw [List.take_replicate, foldl_double, PolyTime.len_bits, List.length_replicate,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  simpa only [foldl_double, one_mul] using h

/-- One machine writes `2 ^ n` ones within `C * 2 ^ (c * n)` steps. -/
example : ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ k, Finite (M.tm.Γ k)) ∧
    ∃ C c : ℕ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, Nonempty (Turing.TM2OutputsInTime M.tm
      ((bitEncode (List.replicate n true, List.replicate 1 true)).map M.inputAlphabet.symm)
      (some ((bitEncode (List.replicate (2 ^ n) true)).map M.outputAlphabet.symm))
      (C * 2 ^ (c * n))) :=
  isPolyTimeIn_double.exists_two_pow

/-- With the input length as measure, the notion contains every polynomial-time function. -/
example {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTimeIn (fun x => (bitEncode x).length) (fun x => bitEncode x)
      (fun x => bitEncode (f x)) :=
  .of_polyTime hf id Polynomial.X fun _ => by rw [Polynomial.eval_X]; rfl
