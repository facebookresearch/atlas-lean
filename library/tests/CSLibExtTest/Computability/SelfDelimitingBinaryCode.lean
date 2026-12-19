/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.SelfDelimitingBinaryCode
import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

open CSLibExt.Computability

namespace CSLibExtTest.Computability.SelfDelimitingBinaryCode

/-- Zero has no binary digits, so its code is the single bit `0`. -/
example : selfDelimitingBinaryCode 0 = [false] := rfl

example : selfDelimitingBinaryCode 0 = [false] := by
  simp [selfDelimitingBinaryCode]

/-- Small positive values: `1` (`1`), `2` (`0, 1`), `6` (`0, 1, 1`), `8` (`0, 0, 0, 1`). -/
example : selfDelimitingBinaryCode 1 = [true, false, true] := by decide

example : selfDelimitingBinaryCode 2 = [true, true, false, false, true] := by decide

example : selfDelimitingBinaryCode 6 = [true, true, true, false, false, true, true] := by decide

example : selfDelimitingBinaryCode 8 =
    [true, true, true, true, false, false, false, false, true] := by decide

/-- Length formula on zero and positive values. -/
example : (selfDelimitingBinaryCode 0).length = 1 := by
  rw [length_selfDelimitingBinaryCode]
  decide

example : (selfDelimitingBinaryCode 6).length = 7 := by
  rw [length_selfDelimitingBinaryCode]
  decide

example : (selfDelimitingBinaryCode 8).length = 9 := by
  rw [length_selfDelimitingBinaryCode]
  decide

/-- The payload digits evaluate to `n` in base 2, least significant bit first. -/
example (n : ℕ) : Nat.ofDigits 2 ((Nat.bits n).map fun b => cond b 1 0) = n := by
  rw [← Nat.digits_two_eq_bits, Nat.ofDigits_digits]

/-- Every positive natural number has `1` as its last (most significant) digit in `Nat.bits`. -/
example {n : ℕ} (hn : n ≠ 0) :
    (Nat.bits n).getLast (by
      intro h
      have := Nat.digits_two_eq_bits n
      rw [h] at this
      exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn) this) = true := by
  have hlast := Nat.getLast_digit_ne_zero 2 hn
  have hmap : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) =
      cond ((Nat.bits n).getLast (by
        intro h
        have := Nat.digits_two_eq_bits n
        rw [h] at this
        exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn) this)) 1 0 := by
    simp only [Nat.digits_two_eq_bits, List.getLast_map]
  cases hb : (Nat.bits n).getLast _
  · exfalso
    rw [hb] at hmap
    exact hlast hmap
  · rfl

/-- Unique prefix parsing separates a codeword from any suffix, including empty suffixes, suffixes
beginning with `1`, suffixes beginning with `0`, and concatenated codewords. -/
example {m n : ℕ} {u v : List Bool}
    (h : selfDelimitingBinaryCode m ++ u = selfDelimitingBinaryCode n ++ v) :
    m = n ∧ u = v :=
  selfDelimitingBinaryCode_append_inj h

example {n : ℕ} {v : List Bool}
    (h : selfDelimitingBinaryCode 0 ++ [] = selfDelimitingBinaryCode n ++ v) :
    n = 0 ∧ v = [] := by
  obtain ⟨rfl, rfl⟩ := selfDelimitingBinaryCode_append_inj h
  exact ⟨rfl, rfl⟩

example {n : ℕ} {v : List Bool}
    (h : selfDelimitingBinaryCode 0 ++ [false, true] = selfDelimitingBinaryCode n ++ v) :
    n = 0 ∧ v = [false, true] := by
  obtain ⟨rfl, rfl⟩ := selfDelimitingBinaryCode_append_inj h
  exact ⟨rfl, rfl⟩

example {n : ℕ} {v : List Bool}
    (h : selfDelimitingBinaryCode 0 ++ [true, true] = selfDelimitingBinaryCode n ++ v) :
    n = 0 ∧ v = [true, true] := by
  obtain ⟨rfl, rfl⟩ := selfDelimitingBinaryCode_append_inj h
  exact ⟨rfl, rfl⟩

example {n : ℕ} {v : List Bool}
    (h : selfDelimitingBinaryCode 6 ++ [true, false] = selfDelimitingBinaryCode n ++ v) :
    n = 6 ∧ v = [true, false] := by
  obtain ⟨rfl, rfl⟩ := selfDelimitingBinaryCode_append_inj h
  exact ⟨rfl, rfl⟩

example {m₁ m₂ n₁ n₂ : ℕ} {u v : List Bool}
    (h : selfDelimitingBinaryCode m₁ ++ selfDelimitingBinaryCode m₂ ++ u =
      selfDelimitingBinaryCode n₁ ++ selfDelimitingBinaryCode n₂ ++ v) :
    m₁ = n₁ ∧ m₂ = n₂ ∧ u = v := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨rfl, hrest⟩ := selfDelimitingBinaryCode_append_inj h
  obtain ⟨rfl, rfl⟩ := selfDelimitingBinaryCode_append_inj hrest
  exact ⟨rfl, rfl, rfl⟩

/-- Prefix-freeness and injectivity probes, including `0` against positive values. -/
example : ¬ (selfDelimitingBinaryCode 0 <+: selfDelimitingBinaryCode 6) :=
  isPrefixFree_selfDelimitingBinaryCode (by decide)

example : ¬ (selfDelimitingBinaryCode 1 <+: selfDelimitingBinaryCode 3) :=
  isPrefixFree_selfDelimitingBinaryCode (by decide)

example {m n : ℕ} (h : selfDelimitingBinaryCode m = selfDelimitingBinaryCode n) : m = n :=
  selfDelimitingBinaryCode_injective h

end CSLibExtTest.Computability.SelfDelimitingBinaryCode
