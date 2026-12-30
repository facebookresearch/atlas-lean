/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Palindrome
public import MathlibExt.Combinatorics.Words.LyndonWord

/-! # Palindromic rotations of a primitive palindrome -/

public section

namespace MetaMathlibExt

open Classical in
/-- Let $w$ be a nonempty palindrome over any alphabet, not a proper power, of length $n$.
Moving the first $i$ letters to the end, for $0 \le i < n$, gives a palindrome exactly when
$i = 0$ or $2i = n$. The number of such indices is two for even $n$ and one for odd $n$.

Source: C. Guo, J. Shallit and A. M. Shur, *On the Combinatorics of Palindromes and
Antipalindromes*, arXiv preprint (2015), palindromes in a conjugacy class (not read; unverified). -/
theorem palindromic_rotations_of_primitive {α : Type*} {w : List α}
    (hw : IsPrimitiveWord w) (hp : w.Palindrome) :
    (∀ i < w.length, (w.rotate i).Palindrome ↔ i = 0 ∨ 2 * i = w.length) ∧
    ((Finset.range w.length).filter fun i => (w.rotate i).Palindrome).card =
      if 2 ∣ w.length then 2 else 1 := by
  obtain ⟨hne, hnd⟩ := isPrimitiveWord_iff_nodup_cyclicPermutations.mp hw
  have hlen := List.length_cyclicPermutations_of_ne_nil w hne
  have pos := List.length_pos_of_ne_nil hne
  have criterion (i : ℕ) (hi : i < w.length) :
      (w.rotate i).Palindrome ↔ i = 0 ∨ 2 * i = w.length := by
    by_cases hz : i = 0
    · simp [hz, hp]
    rw [List.Palindrome.iff_reverse_eq, List.reverse_rotate, hp.reverse_eq, Nat.mod_eq_of_lt hi]
    let j : Fin w.cyclicPermutations.length := ⟨w.length - i, by omega⟩
    let k : Fin w.cyclicPermutations.length := ⟨i, by omega⟩
    have h := hnd.get_inj_iff (i := j) (j := k)
    rw [List.get_cyclicPermutations, List.get_cyclicPermutations, Fin.ext_iff] at h
    change w.rotate (w.length - i) = w.rotate i ↔ w.length - i = i at h
    rw [h]
    omega
  refine ⟨criterion, ?_⟩
  let s := (Finset.range w.length).filter fun i => (w.rotate i).Palindrome
  have mem (i : ℕ) : i ∈ s ↔ i < w.length ∧ (i = 0 ∨ 2 * i = w.length) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right (criterion i)
  split
  · have he : s = {0, w.length / 2} := by
      ext i
      rw [mem, Finset.mem_insert, Finset.mem_singleton]
      omega
    change s.card = 2
    rw [he, Finset.card_pair (by omega)]
  · have ho : s = {0} := by
      ext i
      rw [mem, Finset.mem_singleton]
      omega
    change s.card = 1
    rw [ho, Finset.card_singleton]

end MetaMathlibExt
