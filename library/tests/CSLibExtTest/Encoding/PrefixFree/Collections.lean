/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.PrefixFree.Collections

/-! Codewords and exact counts for lists, functions on known inputs and finite sets. -/

namespace Cslib.Encoding.PrefixFree

/-! ## What the unary length prefix buys, and what it costs

Plain concatenation can't separate `[0]` from `[0, 0]`, since the first codeword extends
the second. The list code separates them, and the counts show the one bit per element that
the prefix charges. -/

example : encodeEach expGolombCode [0] = some [true] := by decide
example : encodeEach expGolombCode [0, 0] = some [true, true] := by decide
example : [true] <+: [true, true] := ⟨[true], rfl⟩

example : listCode expGolombCode [] = some [true] := by decide
example : listCode expGolombCode [0] = some [false, true, true] := by decide
example : listCode expGolombCode [0, 0] = some [false, false, true, true, true] := by decide
example :
    listCode expGolombCode [0, 1] = some [false, false, true, true, false, true, false] := by
  decide

example : bitCount (listCode expGolombCode ([] : List ℕ)) = 1 := by decide
example : bitCount (listCode expGolombCode [0, 1, 2]) = 11 := by decide

example (xs : List ℕ) :
    bitCount (listCode expGolombCode xs) =
      xs.length + 1 + (xs.map fun x => (2 * Nat.log2 (x + 1) + 1 : ℕ∞)).sum := by
  rw [bitCount_listCode]
  congr 2
  apply List.map_congr_left
  intro x _
  rw [bitCount_expGolombCode]

-- The fixed-length code knows the length already, so it charges nothing for it and has no
-- codeword at other lengths.
example : fixedListCode expGolombCode 2 [0, 1] = some [true, false, true, false] := by decide
example : fixedListCode expGolombCode 2 [0] = none := by decide
example : fixedListCode expGolombCode 0 [] = some [] := by decide
example : bitCount (fixedListCode expGolombCode 2 [0]) = ⊤ := by decide

-- One unencodable element loses the whole list, wherever it sits.
example : listCode (boundedNatCode 2) [1, 2] = none := by decide
example : listCode (boundedNatCode 2) [2, 1] = none := by decide
example : bitCount (listCode (boundedNatCode 2) [1, 2]) = ⊤ := by decide
example : listCode (boundedNatCode 2) [1, 0] = some [false, false, true, true, false] := by
  decide

-- Nested lists need nothing new, and the empty inner list still costs its prefix.
example : listCode (listCode expGolombCode) [[], [0]] =
    some [false, false, true, true, false, true, true] := by decide

example : IsEncoding (listCode (listCode intCode)) :=
  isEncoding_intCode.listCode.listCode

/-! ## Functions on a known list of inputs -/

/-- The function that's `1` at `0`, `2` at `2` and `0` elsewhere. -/
private def sampleFunction : {f : ℕ → ℕ // ∀ a ∉ [0, 2], f a = 0} :=
  ⟨fun n => if n = 0 then 1 else if n = 2 then 2 else 0, by
    intro a ha
    simp only [List.mem_cons, not_or] at ha
    simp [ha.1, ha.2]⟩

-- Only the two values appear, with no length prefix in front of them.
example :
    functionOnListCode [0, 2] 0 expGolombCode sampleFunction =
      some [false, true, false, false, true, true] := by decide

example : bitCount (functionOnListCode [0, 2] 0 expGolombCode sampleFunction) = 6 := by decide

example : IsEncoding (functionOnListCode [0, 2] 0 expGolombCode) :=
  isEncoding_expGolombCode.functionOnListCode _ _

-- The default value is the caller's choice, and an empty list of inputs leaves exactly one
-- function, which gets the empty codeword.
example : functionOnListCode ([] : List ℕ) 7 expGolombCode ⟨fun _ => 7, fun _ _ => rfl⟩ =
    some [] := by decide

-- Repeated inputs aren't an error; the value is simply recorded, and charged, twice.
example :
    bitCount (functionOnListCode [0, 0] 0 expGolombCode
      ⟨fun n => if n = 0 then 1 else 0, by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        simp [ha.1]⟩) = 6 := by decide

/-! ## Finite sets, where the order of insertion doesn't survive -/

/-- `Finset.sort` doesn't reduce under `decide`, since it goes through a quotient, so the
concrete sorts below go through sortedness and membership instead. -/
private theorem sort_eq_list {α : Type*} [LinearOrder α] {s : Finset α} {xs : List α}
    (h : xs.SortedLT) (hmem : ∀ a, a ∈ s ↔ a ∈ xs) : s.sort (· ≤ ·) = xs :=
  (Finset.sortedLT_sort s).eq_of_mem_iff h fun a => by rw [Finset.mem_sort]; exact hmem a

example : finsetCode expGolombCode (∅ : Finset ℕ) = some [true] := by
  simp only [finsetCode, comp_apply, Finset.sort_empty]
  decide

example : finsetCode expGolombCode {2, 0, 1} = finsetCode expGolombCode {0, 1, 2} :=
  congrArg _ (by ext a; simp; tauto)

example :
    finsetCode expGolombCode {2, 0, 1} =
      some [false, false, false, true, true, false, true, false, false, true, true] := by
  have hsort : ({2, 0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1, 2] :=
    sort_eq_list (by decide) (by intro a; simp; tauto)
  simp only [finsetCode, comp_apply, hsort]
  decide

example : bitCount (finsetCode expGolombCode {0, 1, 2}) = 11 := by
  rw [bitCount_finsetCode]
  decide +kernel

example : bitCount (finsetCode expGolombCode (∅ : Finset ℕ)) = 1 := by
  rw [bitCount_finsetCode]
  simp

example (s : Finset ℕ) :
    bitCount (finsetCode expGolombCode s) =
      s.card + 1 + ∑ x ∈ s, (2 * Nat.log2 (x + 1) + 1 : ℕ∞) := by
  rw [bitCount_finsetCode]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [bitCount_expGolombCode]

-- A set containing an unencodable element has no codeword, even when the rest encode.
example : finsetCode (boundedNatCode 2) {0, 2} = none := by
  have hsort : ({0, 2} : Finset ℕ).sort (· ≤ ·) = [0, 2] :=
    sort_eq_list (by decide) (by intro a; simp)
  simp only [finsetCode, comp_apply, hsort]
  decide

example : bitCount (finsetCode (boundedNatCode 2) {0, 2}) = ⊤ := by
  rw [bitCount_finsetCode]
  simp [bitCount_boundedNatCode]

example : IsEncoding (finsetCode intCode) := isEncoding_intCode.finsetCode

example : finsetCode intCode {-1, 0, 1} =
    some [false, false, false, true, false, true, true, true, false, true, false] := by
  have hsort : ({-1, 0, 1} : Finset ℤ).sort (· ≤ ·) = [-1, 0, 1] :=
    sort_eq_list (by decide) (by intro a; simp)
  simp only [finsetCode, comp_apply, hsort]
  decide

end Cslib.Encoding.PrefixFree
