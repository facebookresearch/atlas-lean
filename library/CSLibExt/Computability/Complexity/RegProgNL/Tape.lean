/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Computability.Complexity.RegProgNL.Oracle
public import Mathlib.Data.Nat.Bits

/-!
# Bit lists on tapes and binary counters

`tapeOf l` writes the bit list `l` on cells `1, …, |l|` of a tape and leaves every other cell
blank. Every work tape of the log-space interpreter holds a list in this way, so a step that
writes a cell changes the list by appending, dropping or replacing its bit at that cell.

The interpreter also keeps binary counters, least significant bit first: `incBits` (of
`Cslib.Complexity.ClosestBinarySucc`) adds one and `decBits` subtracts one. Mathlib's `Nat.bits n`
is the binary representation of `n` without high zero bits;
it has `Nat.log 2 n + 1` bits for `n ≥ 1`.

## Main definitions

- `Cslib.Complexity.RegProgNL.tapeOf`: a bit list on a tape.
- `Cslib.Complexity.RegProgNL.decBits`: binary decrement.

## Main results

- `Cslib.Complexity.RegProgNL.incBits_bits`: `incBits` sends `Nat.bits n` to `Nat.bits (n + 1)`.
- `Cslib.Complexity.RegProgNL.length_bits`: the number of bits of `Nat.bits n`.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open Function

/-! ### Bit lists on tapes -/

/-- **A bit list on a tape.** Cell $z \ge 1$ of `tapeOf l` holds `l[z - 1]` when $z \le |l|$; all
other cells are blank. -/
def tapeOf (l : List Bool) (z : ℤ) : Option Bool :=
  if 0 < z then l[(z - 1).toNat]? else none

/-- Cells at or before `0` of `tapeOf l` are blank. -/
theorem tapeOf_of_nonpos {l : List Bool} {z : ℤ} (hz : z ≤ 0) : tapeOf l z = none := by
  simp [tapeOf, show ¬ 0 < z by omega]

/-- Cells after `|l|` of `tapeOf l` are blank. -/
theorem tapeOf_of_gt {l : List Bool} {z : ℤ} (hz : (l.length : ℤ) < z) : tapeOf l z = none := by
  simp only [tapeOf, show (0 : ℤ) < z by omega, ↓reduceIte]
  exact List.getElem?_eq_none (by omega)

/-- The empty list leaves every cell blank. -/
theorem tapeOf_nil : tapeOf [] = fun _ => none := by
  funext z
  by_cases hz : 0 < z <;> simp [tapeOf, hz]

/-- Cell `z` of `tapeOf l` holds bit `z - 1` of `l` for $1 \le z \le |l|$. -/
theorem tapeOf_of_le {l : List Bool} {z : ℤ} (h₁ : 1 ≤ z) (h₂ : z ≤ l.length) :
    tapeOf l z = some (l[(z - 1).toNat]'(by omega)) := by
  simp only [tapeOf, show (0 : ℤ) < z by omega, ↓reduceIte]
  exact List.getElem?_eq_getElem _

/-- Cell `z` of `tapeOf l` is not blank exactly when $1 \le z \le |l|$. -/
theorem tapeOf_isSome {l : List Bool} {z : ℤ} :
    (tapeOf l z).isSome ↔ 1 ≤ z ∧ z ≤ l.length := by
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.mp hc with hc | hc
    · rw [tapeOf_of_nonpos (by omega)] at h; simp at h
    · rw [tapeOf_of_gt (by omega)] at h; simp at h
  · rintro ⟨h₁, h₂⟩
    simp [tapeOf_of_le h₁ h₂]

private theorem tapeOf_eq_none {l : List Bool} {z : ℤ} :
    tapeOf l z = none ↔ z ≤ 0 ∨ (l.length : ℤ) < z := by
  rw [← Option.not_isSome_iff_eq_none, tapeOf_isSome]
  omega

private theorem tapeOf_append_cell (l : List Bool) (b : Bool) :
    tapeOf (l ++ [b]) (l.length + 1) = some b := by
  have h : ((l ++ [b]).length : ℤ) = l.length + 1 := by simp
  rw [tapeOf_of_le (l := l ++ [b]) (z := l.length + 1) (by omega) (by omega)]
  simp

/-- The cell of the last bit holds `l.getLast?`. -/
theorem tapeOf_length (l : List Bool) : tapeOf l l.length = l.getLast? := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
  · rfl
  · simp only [List.concat_eq_append]
    have h : ((l ++ [b]).length : ℤ) = l.length + 1 := by simp
    rw [h, tapeOf_append_cell]
    simp

/-- Writing `b` just after the last bit appends `b`. -/
theorem update_tapeOf_append (l : List Bool) (b : Bool) :
    update (tapeOf l) ((l.length : ℤ) + 1) (some b) = tapeOf (l ++ [b]) := by
  funext z
  by_cases hz : z = (l.length : ℤ) + 1
  · subst hz; rw [update_self, tapeOf_append_cell]
  · rw [update_of_ne hz]
    unfold tapeOf
    split_ifs with h₁
    · by_cases h₂ : (z - 1).toNat < l.length
      · rw [List.getElem?_append_left h₂]
      · have h : (l ++ [b]).length = l.length + 1 := by simp
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rfl

/-- Blanking the cell of the last bit drops it. -/
theorem update_tapeOf_dropLast (l : List Bool) :
    update (tapeOf l) (l.length : ℤ) none = tapeOf l.dropLast := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
  · funext z
    by_cases hz : z = 0
    · subst hz; simp [tapeOf]
    · simp [update_of_ne hz, tapeOf_nil]
  · simp only [List.concat_eq_append]
    have h : (((l ++ [b]).length : ℕ) : ℤ) = (l.length : ℤ) + 1 := by simp
    rw [List.dropLast_concat, h, ← update_tapeOf_append, update_idem]
    funext z
    by_cases hz : z = (l.length : ℤ) + 1
    · subst hz; rw [update_self, tapeOf_of_gt (by omega)]
    · rw [update_of_ne hz]

/-- Writing `b` on the cell of bit `j` sets bit `j`. -/
private theorem update_tapeOf_set (l : List Bool) (j : ℕ) (hj : j < l.length) (b : Bool) :
    update (tapeOf l) ((j : ℤ) + 1) (some b) = tapeOf (l.set j b) := by
  funext z
  by_cases hz : z = (j : ℤ) + 1
  · subst hz
    have h : ((l.set j b).length : ℤ) = l.length := by simp
    rw [update_self, tapeOf_of_le (l := l.set j b) (z := j + 1) (by omega) (by omega)]
    simp
  · rw [update_of_ne hz]
    by_cases h₁ : 0 < z
    · simp only [tapeOf, h₁, ↓reduceIte]
      rw [List.getElem?_set_ne (by omega)]
    · rw [tapeOf_of_nonpos (by omega), tapeOf_of_nonpos (by omega)]

/-- Writing `b'` on the cell of a bit `b` replaces that bit. -/
theorem update_tapeOf_mid (pre l : List Bool) (b b' : Bool) :
    update (tapeOf (pre ++ b :: l)) ((pre.length : ℤ) + 1) (some b') = tapeOf (pre ++ b' :: l) := by
  rw [update_tapeOf_set _ pre.length (by simp)]
  congr 1
  simp [List.set_append_right]

private theorem tapeOf_append_of_le {l l' : List Bool} {z : ℤ} (h₁ : 1 ≤ z) (h₂ : z ≤ l.length) :
    tapeOf (l ++ l') z = tapeOf l z := by
  simp only [tapeOf, show (0 : ℤ) < z by omega, ↓reduceIte]
  rw [List.getElem?_append_left (by omega)]

/-- Cell `|l| + 1` of `tapeOf (l ++ b :: l')` holds `b`. -/
theorem tapeOf_append_cons (l l' : List Bool) (b : Bool) :
    tapeOf (l ++ b :: l') (l.length + 1) = some b := by
  simp only [tapeOf, show (0 : ℤ) < l.length + 1 by omega, ↓reduceIte]
  simp

/-- `tapeOf (replicate m b)` holds `b` on cells `1, …, m` and the blank elsewhere. -/
theorem tapeOf_replicate (m : ℕ) (b : Bool) (z : ℤ) :
    tapeOf (List.replicate m b) z = if 1 ≤ z ∧ z ≤ m then some b else none := by
  split_ifs with h
  · rw [tapeOf_of_le h.1 (by simpa using h.2)]; simp
  · exact tapeOf_eq_none.2 (by simp; omega)

/-! ### Binary counters -/

-- **Binary increment, least significant bit first.**
export Cslib.Complexity.ClosestBinarySucc (incBits)

/-- **Binary decrement, least significant bit first.** On a list denoting $0$ (all bits false)
it sets every bit. -/
def decBits : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decBits l

private theorem addrVal_incBits (l : List Bool) : addrVal (incBits l) = addrVal l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incBits, addrVal, ih] <;> omega

/-- `decBits` decrements a nonzero value by one. -/
theorem addrVal_decBits {l : List Bool} (h : addrVal l ≠ 0) :
    addrVal (decBits l) = addrVal l - 1 := by
  induction l with
  | nil => simp [addrVal] at h
  | cons b l ih =>
    cases b
    · have h' : addrVal l ≠ 0 := by simp [addrVal] at h; omega
      simp [decBits, addrVal, ih h']
      omega
    · simp [decBits, addrVal]

/-- `decBits` keeps the length. -/
theorem length_decBits (l : List Bool) : (decBits l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [decBits, ih]

/-- **Binary representation, least significant bit first.** For $n \ge 1$,
`Nat.bits n = (n odd) :: Nat.bits (n / 2)`; `Nat.bits 0 = []` is `Nat.zero_bits`. -/
private theorem bits_pos {n : ℕ} (h : n ≠ 0) :
    Nat.bits n = (n % 2 == 1) :: Nat.bits (n / 2) := by
  have h2 : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> simp [Nat.bit, h'] <;> omega
  conv_lhs => rw [← h2]
  exact Nat.bits_append_bit _ _ fun h0 => by
    have : n % 2 = 1 := by omega
    simp [this]

/-- `incBits` sends the binary representation of `n` to that of `n + 1`. -/
theorem incBits_bits (n : ℕ) : incBits (Nat.bits n) = Nat.bits (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_bits, bits_pos (by omega), Nat.zero_bits]; rfl
    · rw [bits_pos (by omega), bits_pos (show n + 1 ≠ 0 by omega)]
      obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
      · have h1 : 2 * j % 2 = 0 := by omega
        have h2 : (2 * j + 1) % 2 = 1 := by omega
        have h3 : (2 * j + 1) / 2 = 2 * j / 2 := by omega
        simp [h1, h2, h3, incBits]
      · have h1 : (2 * j + 1) % 2 = 1 := by omega
        have h2 : (2 * j + 1 + 1) % 2 = 0 := by omega
        have h3 : (2 * j + 1 + 1) / 2 = (2 * j + 1) / 2 + 1 := by omega
        simp only [h1, h2, h3, beq_self_eq_true, incBits]
        simp [ih ((2 * j + 1) / 2) (by omega)]

private theorem incBits_iterate (n : ℕ) : incBits^[n] [] = Nat.bits n := by
  induction n with
  | zero => rw [Nat.zero_bits]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, incBits_bits]

/-- The binary representation of $n \ge 1$ has $\lfloor \log_2 n \rfloor + 1$ bits. -/
theorem length_bits {n : ℕ} (h : n ≠ 0) : (Nat.bits n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bits_pos h, List.length_cons]
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this
      simp [Nat.zero_bits]
    · rw [ih (n / 2) (by omega) (by omega), Nat.log_of_one_lt_of_le (b := 2) (n := n) (by omega)
        (by omega)]

/-- The binary representation of $m \le n$ has at most $\lfloor \log_2 n \rfloor + 1$ bits. -/
theorem length_bits_le {m n : ℕ} (h : m ≤ n) : (Nat.bits m).length ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.zero_bits]
  · rw [length_bits (by omega)]
    have := Nat.log_mono_right (b := 2) h
    omega

end Cslib.Complexity.RegProgNL
