/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Algebra.Order.Group.Nat

/-!
# Long palindromic borders force palindromes

If a palindrome `p` is both a prefix and a suffix of a list `u` and `|u| < 2 |p|`, then `u` is
itself a palindrome: the prefix and suffix copies of `p` overlap, and reflecting through each of
them identifies `u` with its reverse.

## Main results

* `List.reverse_eq_self_of_isPrefix_of_isSuffix_of_palindrome`
-/

@[expose] public section

namespace List

/-- If `p = p.reverse`, `p <+: u`, `p <:+ u` and `u.length < 2 * p.length`, then
`u = u.reverse`. -/
theorem reverse_eq_self_of_isPrefix_of_isSuffix_of_palindrome {α : Type*} (u p : List α)
    (hp : p = p.reverse)
    (hpre : p <+: u)
    (hsuf : p <:+ u)
    (hlen : u.length < 2 * p.length) :
    u = u.reverse := by
  obtain ⟨s, hs⟩ := hpre
  obtain ⟨t, ht⟩ := hsuf
  have hlu : p.length + s.length = u.length := by rw [← hs, length_append]
  have hlu2 : t.length + p.length = u.length := by rw [← ht, length_append]
  have hsrev : s.reverse ++ p = u.reverse := by rw [← hs, reverse_append, ← hp]
  have htrev : p ++ t.reverse = u.reverse := by rw [← ht, reverse_append, ← hp]
  have htp : t <+: p := prefix_of_prefix_length_le ⟨p, ht⟩ ⟨s, hs⟩ (by omega)
  have hsp : s.reverse <+: p :=
    prefix_of_prefix_length_le ⟨p, hsrev⟩ ⟨t.reverse, htrev⟩ (by rw [length_reverse]; omega)
  have hts : t.length = s.reverse.length := by rw [length_reverse]; omega
  rw [← hsrev, ← (prefix_of_prefix_length_le htp hsp hts.le).eq_of_length hts, ht]

end List
