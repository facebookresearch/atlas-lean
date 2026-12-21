/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Nonadaptive binary tests for at most one marked item

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.2, Proposition 22.2.1, pp. 415–416, and §22.3, Proposition
22.3.1, pp. 416–417.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.SingletonGroupTesting

variable {N t : ℕ}

/-- **Boolean OR outcome.** In a binary test matrix $A$, row $i$ reports the OR of its
entries in the marked columns $S$. The empty OR is false.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.1, the Boolean OR model preceding Definition 22.1.1, p. 414, for
nonadaptive Boolean
group-test outcomes. -/
def outcome (A : Fin t → Fin N → Bool) (S : Finset (Fin N)) (i : Fin t) : Bool := S.sup (A i)

/-- **Component outcome.** Test $i$ is positive exactly when it contains some item of $S$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.1, the Boolean OR model preceding Definition 22.1.1, p. 414.
-/
theorem outcome_eq_true_iff (A : Fin t → Fin N → Bool) (S : Finset (Fin N)) (i : Fin t) :
    outcome A S i = true ↔ ∃ j ∈ S, A i j = true := Finset.sup_eq_top_iff

/-- **Binary test matrix.** Column $j$ is the little-endian binary expansion of $j+1$,
using $t=\lceil\log_2(N+1)\rceil$ rows. The all-zero column is reserved for no mark.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Proposition 22.3.1, pp. 416–417, for the nonzero binary
labels. This formulation uses the exact width for $N+1$ possibilities. -/
def binaryMatrix (N : ℕ) (i : Fin (Nat.clog 2 (N + 1))) (j : Fin N) : Bool :=
  (j.val + 1).testBit i.val

/-- **Binary decoder.** Interpret the row outcomes as a little-endian integer. A value
in $1,\ldots,N$ names the item one less than that value; zero or an unused value gives `none`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Proposition 22.3.1, pp. 416–417, for decoding valid
singleton and empty-set responses. Returning no mark on unused labels is a convention here. -/
def decode (N : ℕ) (b : Fin t → Bool) : Option (Fin N) :=
  match (BitVec.ofBoolListLE (List.ofFn b)).toNat with
  | 0 => none
  | j + 1 => if h : j < N then some ⟨j, h⟩ else none

private lemma read_bits {x : ℕ} (hx : x < 2 ^ t) :
    (BitVec.ofBoolListLE (List.ofFn (fun i : Fin t ↦ x.testBit i.val))).toNat = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  by_cases hi : i < t
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (hx.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]

/-- **Recovery of zero or one mark.** For every $N$ and every empty or singleton marked
set, the decoder of the binary matrix's OR outcomes returns exactly the original mark.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Proposition 22.3.1, pp. 416–417, for the binary-label upper
bound. The width here sharpens its stated bound by one row. -/
theorem decode_outcome (mark : Option (Fin N)) :
    decode N (outcome (binaryMatrix N) mark.toFinset) = mark := by
  cases mark with
  | none =>
    have he : outcome (binaryMatrix N) (.none : Option (Fin N)).toFinset =
        fun i ↦ (0 : ℕ).testBit i.val := by funext i; simp [outcome]
    rw [he, decode, read_bits (Nat.two_pow_pos _)]
  | some j =>
    have he : outcome (binaryMatrix N) (some j).toFinset =
        fun i ↦ (j.val + 1).testBit i.val := by funext i; simp [outcome, binaryMatrix]
    rw [he, decode, read_bits ((Nat.succ_lt_succ j.isLt).trans_le
      (Nat.le_pow_clog (by decide : 1 < 2) (N + 1)))]
    simp [j.isLt]

/-- **Necessary number of tests.** If a decoder distinguishes no mark and each of $N$
possible single marks from $t$ Boolean OR outcomes, then $N+1\le 2^t$ and
$\lceil\log_2(N+1)\rceil\le t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.2, proof of Proposition 22.2.1, pp. 415–416, for the counting
argument; the sharp bound including the empty set is proved here. -/
theorem tests_lower_bound (A : Fin t → Fin N → Bool) (D : (Fin t → Bool) → Option (Fin N))
    (h : ∀ mark : Option (Fin N), D (outcome A mark.toFinset) = mark) :
    N + 1 ≤ 2 ^ t ∧ Nat.clog 2 (N + 1) ≤ t := by
  have hinj : Function.Injective (fun mark : Option (Fin N) ↦ outcome A mark.toFinset) :=
    Function.LeftInverse.injective h
  have hc : N + 1 ≤ 2 ^ t := by simpa using Fintype.card_le_of_injective _ hinj
  exact ⟨hc, Nat.clog_le_of_le_pow hc⟩

end MathlibExt.Combinatorics.Coding.SingletonGroupTesting
