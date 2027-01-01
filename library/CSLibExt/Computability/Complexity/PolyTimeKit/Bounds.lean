/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding

/-!
# The polynomial-time kit: encoding lengths from component sizes

Bounded loops need a polynomial bound on the encoding length of every intermediate state. This
module computes and bounds the canonical encoding lengths of pairs, lists and Booleans from the
sizes of their components, so that such a bound can be assembled from bounds on the numbers and
list lengths in a state. A natural number $n$ is written in binary with $\mathrm{size}(n)$ bits
(`BinaryNatEncoding.length_bitEncode`), and $\mathrm{size}(n) \le k$ exactly when
$n < 2^k$ (`Nat.size_le`).

The encoding of a pair $(a, b)$ is $\delta(e(a))\,e(b)$, where
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ is the
self-delimiting form of a bit string, so it has length $2|e(a)| + 1 + |e(b)|$. A list is the
concatenation of the self-delimiting forms of its elements' encodings.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt BitstringEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-! ### Exact encoding lengths -/

/-- **Encoding length of a pair.** For types $\alpha$ and $\beta$ with canonical bitstring
encodings $e$, the encoding of $(a, b) \in \alpha \times \beta$ has length
$2|e(a)| + 1 + |e(b)|$. -/
theorem length_bitEncode_prod (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

/-- **Encoding length of a list with a head.** The encoding of the list with head $a$ and tail $l$
has length $2|e(a)| + 1 + |e(l)|$. -/
theorem length_bitEncode_cons (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  change (delimit (bitEncode a) ++ bitEncode l).length = _
  rw [List.length_append, length_delimit]

/-- **Encoding length of a Boolean.** A Boolean is encoded by one bit. -/
@[simp] theorem length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

/-! ### Bounds -/

/-- **A list is shorter than its encoding.** The length of a list is at most the length of its
encoding. -/
theorem length_le_length_bitEncode (l : List α) : l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [length_bitEncode_cons, List.length_cons]; omega

/-- **Elements are shorter than the list.** If $a$ is an element of a list $l$, then
$2|e(a)| + 1 \le |e(l)|$. -/
theorem length_bitEncode_le_of_mem {a : α} {l : List α} (h : a ∈ l) :
    2 * (bitEncode a).length + 1 ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [length_bitEncode_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- **Encoding length of a sublist.** If $l_1$ is a sublist of $l_2$, then
$|e(l_1)| \le |e(l_2)|$. -/
theorem length_bitEncode_sublist {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (bitEncode l₁).length ≤ (bitEncode l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [length_bitEncode_cons]; omega
  | cons_cons a _ ih => rw [length_bitEncode_cons, length_bitEncode_cons]; omega

/-- **Encoding length of a suffix.** For a list $l$ and $j \in \mathbb{N}$, the list obtained from
$l$ by dropping its first $j$ elements has an encoding no longer than the encoding of $l$. -/
theorem length_bitEncode_drop_le (l : List α) (j : ℕ) :
    (bitEncode (l.drop j)).length ≤ (bitEncode l).length :=
  length_bitEncode_sublist (List.drop_sublist j l)

/-- **Encoding length of the tail.** Removing the first element of a list, if any, does not lengthen
its encoding. -/
theorem length_bitEncode_tail_le (l : List α) :
    (bitEncode l.tail).length ≤ (bitEncode l).length :=
  length_bitEncode_sublist (List.tail_sublist l)

/-- **Encoding length of a list from a bound on its elements.** If every element $a$ of a list $l$
has $|e(a)| \le m$, then $|e(l)| \le |l| (2m + 1)$. -/
theorem length_bitEncode_list_le {l : List α} {m : ℕ} (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [length_bitEncode_cons, List.length_cons]
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Size is at most the value.** $\mathrm{size}(n) \le n$. -/
theorem size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

end Cslib.Complexity.PolyTimeKit
