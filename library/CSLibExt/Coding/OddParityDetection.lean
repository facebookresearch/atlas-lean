/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Detection by one binary parity check

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.3, Algorithm 1.3.1 and Proposition 1.3.10, p. 12. The book gives
a five-bit parity check and its detection guarantee for an odd number of errors. Here the
characterization is bidirectional for a binary all-ones check on any finite coordinate set.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix

/-- **Odd-weight errors and parity checks.** Transmit a finite-length binary codeword satisfying the
all-ones parity check. After adding an error vector, the new word fails that check exactly
when the error weight is odd.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.3, Algorithm 1.3.1 and Proposition 1.3.10, p. 12, for detection
of odd-weight errors in the five-bit parity code. The converse and arbitrary length are proved
here. -/
theorem notMem_singleParityCheck_iff_odd {ι : Type*} [Fintype ι]
    {w : ι → ZMod 2} (hw : w ∈ ofParityCheck (fun (_ : Unit) (_ : ι) ↦ (1 : ZMod 2)))
    (e : ι → ZMod 2) :
    w + e ∉ ofParityCheck (fun (_ : Unit) (_ : ι) ↦ (1 : ZMod 2)) ↔ Odd (hammingNorm e) := by
  classical
  let H : Matrix Unit ι (ZMod 2) := fun _ _ ↦ 1
  change w + e ∉ ofParityCheck H ↔ _
  rw [mem_ofParityCheck, syndrome_add_of_mem (H := H) hw e]
  have h : syndrome H e () = (hammingNorm e : ZMod 2) := by
    rw [hammingNorm, card_filter, Nat.cast_sum]
    change (∑ i, (1 : ZMod 2) * e i) = _
    refine sum_congr rfl fun i _ ↦ ?_
    have hbit : ∀ b : ZMod 2, 1 * b = ((if b ≠ 0 then 1 else 0 : ℕ) : ZMod 2) := by decide
    exact hbit (e i)
  have hz : syndrome H e = 0 ↔ syndrome H e () = 0 :=
    ⟨fun he ↦ congrFun he (), fun he ↦ funext fun i ↦ by cases i; exact he⟩
  rw [hz, h, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]

end Cslib.CodingTheory.LinearCode
