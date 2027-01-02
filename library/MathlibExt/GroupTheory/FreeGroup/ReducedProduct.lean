/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The reduced word of a product in a free group
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The reduced word of a product in a free group

The reduced word of a product `x * y` in a free group is the reduced word of `x` without its last
`c` letters followed by the reduced word of `y` without its first `c` letters, where `c` is the
length of the longest common prefix of the reduced words of `x⁻¹` and `y`.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- **The reduced word of a product in a free group.** Let the reduced words of `x⁻¹` and `y` have
the same first `c` letters, and let them not have the same letter at position `c`, counted from
`0`. Then the reduced word of `x * y` is the reduced word of `x` without its last `c` letters
followed by the reduced word of `y` without its first `c` letters.

Source: derived here. -/
public theorem toWord_mul_eq_take_append_drop {x y : FreeGroup α} {c : ℕ}
    (h : x⁻¹.toWord.take c = y.toWord.take c) (hc : ∀ a ∈ x⁻¹.toWord[c]?, a ∉ y.toWord[c]?) :
    (x * y).toWord = x.toWord.take (x.toWord.length - c) ++ y.toWord.drop c := by
  rw [toWord_inv] at h hc
  set u := x.toWord with hu
  set v := y.toWord with hv
  -- The last `c` letters of `u` cancel with the first `c` letters of `v`.
  have hmk : x * y = mk (u.take (u.length - c) ++ v.drop c) := by
    have e : v.take c = invRev (u.drop (u.length - c)) := by
      rw [← h, invRev, invRev, List.take_reverse, List.length_map, List.map_drop]
    rw [← mk_toWord (x := x), ← mk_toWord (x := y), ← hu, ← hv, ← mul_mk]
    nth_rw 1 [← List.take_append_drop (u.length - c) u]
    nth_rw 1 [← List.take_append_drop c v]
    rw [e, ← mul_mk, ← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
  -- The two letters at the junction are not inverse to each other.
  have hred : IsReduced (u.take (u.length - c) ++ v.drop c) := by
    refine List.IsChain.append (isReduced_toWord.infix (List.take_prefix _ _).isInfix)
      (isReduced_toWord.infix (List.drop_suffix _ _).isInfix) fun a ha b hb hab => ?_
    rw [List.head?_drop] at hb
    rw [List.getLast?_take] at ha
    split_ifs at ha with h0
    · simp at ha
    have hn : u.length - c - 1 < u.length := by omega
    have ha' : u[u.length - 1 - c]? = some a := by
      rw [Nat.sub_right_comm]
      simpa [List.getElem?_eq_getElem hn] using ha
    by_contra hne
    refine hc b ?_ hb
    rw [invRev, List.getElem?_reverse (by rw [List.length_map]; omega), List.length_map,
      List.getElem?_map, ha']
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    cases a₂ <;> cases b₂ <;> simp_all
  rw [hmk, toWord_mk, hred.reduce_eq]

end FreeGroup
