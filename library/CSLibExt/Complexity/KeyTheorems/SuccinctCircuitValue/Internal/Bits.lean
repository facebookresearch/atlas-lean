/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.QMA.Hardness.PolyTime
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Fixed-length binary expansions in polynomial time

The number with the first `n` bits of `i` is `i % 2 ^ n` (`scvBitsToNum_scvBitsOf`). Fixed-length
binary expansions (`polyRaw_scvBitsOf`), the numbers with given bits (`polyRaw_scvBitsToNum`) and
the powers of two whose exponents are lengths of lists (`polyRaw_two_pow`) are computed in
polynomial time.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Cslib.Complexity.PolynomialEncoding Computability MetaMathlibExt.BitstringEncoding

/-- The expansion of `i` to `n` bits has length `n`. -/
@[simp] theorem length_scvBitsOf (i n : ℕ) : (scvBitsOf i n).length = n := by simp [scvBitsOf]

private theorem scvBitsOf_succ (i n : ℕ) :
    scvBitsOf i (n + 1) = decide (i % 2 = 1) :: scvBitsOf (i / 2) n := by
  simp only [scvBitsOf, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero,
    Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- The number whose bits are the `n` lowest bits of `i` is `i % 2 ^ n`. -/
theorem scvBitsToNum_scvBitsOf (i n : ℕ) : scvBitsToNum (scvBitsOf i n) = i % 2 ^ n := by
  induction n generalizing i with
  | zero => simp [scvBitsOf, scvBitsToNum, Nat.mod_one]
  | succ n ih =>
    rw [scvBitsOf_succ, scvBitsToNum, ih, Nat.pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

private theorem scvBitsOf_eq_take (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    scvBitsOf i n = (encodeNat i ++ List.replicate m false).take n := by
  induction n generalizing i m with
  | zero => simp [scvBitsOf]
  | succ n ih =>
    rw [scvBitsOf_succ]
    by_cases hi : i = 0
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt h)
      subst hi
      rw [Nat.zero_div, ih 0 (Nat.le_of_succ_le_succ h), show encodeNat 0 = [] from rfl]
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hi, List.cons_append, List.take_succ_cons,
        ih _ (Nat.le_of_succ_le h)]

private theorem decodeNat_append (l : List Bool) :
    decodeNat (l ++ [true]) = scvBitsToNum l + 2 ^ l.length := by
  have h : (decodePosNum (l ++ [true]) : ℕ) = scvBitsToNum l + 2 ^ l.length := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      cases b <;> simp [decodePosNum, scvBitsToNum, PosNum.cast_bit0, PosNum.cast_bit1, ih,
        Nat.pow_succ] <;> ring
  rw [← h, decodeNat, decodeNum, ite_eq_right (by simp), PosNum.cast_to_num, Num.cast_pos]

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- If a number and a list are computed in polynomial time, then so is the expansion of the number
to as many bits as the length of the list. -/
theorem polyRaw_scvBitsOf {f : α → ℕ} {l : α → List Bool} (hf : PolyRaw f) (hl : PolyRaw l) :
    PolyRaw fun a => scvBitsOf (f a) (l a).length := by
  have hf : PolyRaw fun a => encodeNat (f a) := .comp hf (.of_nat ComplexityTheory.PolyTime.natBits)
  have h : PolyRaw fun a => (encodeNat (f a) ++ (l a).map fun _ => false).take (l a).length := by
    fun_prop
  exact h.congr fun a => by rw [List.map_const', scvBitsOf_eq_take _ le_rfl]

private theorem polyRaw_decodeNat {l : α → List Bool} (hl : PolyRaw l) :
    PolyRaw fun a => decodeNat (l a ++ [true]) := by
  have h : PolyRaw fun l : List Bool => decodeNat l := .of_bits ComplexityTheory.PolyTime.bitsNat
  exact .comp (.append hl (.const [true])) h

/-- If a list is computed in polynomial time, then so is the power of two whose exponent is the
length of the list; this is a corollary of `Cslib.Complexity.Classes.QMA.Hardness.polyRaw_two_pow`,
since the length is polynomially bounded. -/
theorem polyRaw_two_pow {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => 2 ^ (l a).length := by
  obtain ⟨r, hr⟩ := Cslib.Complexity.PolyTimeKit.polyLengthBound hl.isPolyTime
  exact Cslib.Complexity.Classes.QMA.Hardness.polyRaw_two_pow hl.length_comp r fun a =>
    (PolyRaw.length_le_encode_list (l a)).trans (hr a)

/-- The number with given bits is computed in polynomial time. -/
theorem polyRaw_scvBitsToNum : PolyRaw scvBitsToNum :=
  (PolyRaw.natSub (polyRaw_decodeNat .id) (polyRaw_two_pow .id)).congr fun l => by
    rw [decodeNat_append, Nat.add_sub_cancel]

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
