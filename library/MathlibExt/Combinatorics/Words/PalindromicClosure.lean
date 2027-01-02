/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Palindrome
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image

/-! # Shortest right palindromic closure -/

public section

namespace List

/-- Every finite word $w$ over any alphabet has a decomposition $w = up$ with $p$ a longest
palindromic suffix, allowing the empty suffix. The unique shortest palindrome having prefix $w$
is $w$ followed by the reversal of $u$. This includes the empty word.

Source: X. Droubay, J. Justin and G. Pirillo, *Episturmian words and some constructions of de
Luca and Rauzy*, Theoretical Computer Science 255 (2001), 539–553 (not read; unverified). -/
theorem exists_shortest_palindromic_closure {α : Type*} (w : List α) :
    ∃ u p : List α, w = u ++ p ∧ p.Palindrome ∧
      (∀ q, q <:+ w → q.Palindrome → q.length ≤ p.length) ∧
      (w ++ u.reverse).Palindrome ∧
      ∀ v, w <+: v → v.Palindrome → v = w ++ u.reverse ∨ (w ++ u.reverse).length < v.length := by
  classical
  let s := w.tails.toFinset.filter Palindrome
  have mem (q : List α) : q ∈ s ↔ q <:+ w ∧ q.Palindrome := by
    simp only [s, Finset.mem_filter, mem_toFinset, mem_tails]
  obtain ⟨p, hmem, hmax⟩ := Finset.exists_max_image s length
    ⟨[], (mem []).2 ⟨nil_suffix, Palindrome.nil⟩⟩
  obtain ⟨⟨u, hu⟩, hp⟩ := (mem p).1 hmem
  have longest (q : List α) (hs : q <:+ w) (hq : q.Palindrome) : q.length ≤ p.length :=
    hmax q ((mem q).2 ⟨hs, hq⟩)
  refine ⟨u, p, hu.symm, hp, longest, ?_, ?_⟩
  · rw [← hu, Palindrome.iff_reverse_eq]
    simp only [reverse_append, reverse_reverse, hp.reverse_eq, append_assoc]
  rintro _ ⟨t, rfl⟩ hv
  by_cases ht : u.length < t.length
  · right
    simpa using ht
  left
  -- The two ends of the competitor determine its appended letters and leave a palindrome.
  let x := w.take t.length
  let y := w.drop t.length
  have cut : x ++ y = w := take_append_drop ..
  have lw : u.length + p.length = w.length := by simpa using congrArg length hu
  have lx : x.length = t.length := length_take_of_le (by omega)
  have eq : t.reverse ++ (y.reverse ++ x.reverse) = x ++ (y ++ t) := by
    simpa only [reverse_append, append_assoc] using (show ((x ++ y) ++ t).reverse =
      (x ++ y) ++ t by rw [cut, hv.reverse_eq])
  obtain ⟨hx, hy⟩ := append_inj eq (by rw [length_reverse, lx])
  have tx : x.reverse = t := by rw [← hx, reverse_reverse]
  rw [tx] at hy
  have ly := longest y ⟨x, cut⟩ (Palindrome.of_reverse_eq (append_cancel_right hy))
  have lcut : x.length + y.length = w.length := by simpa using congrArg length cut
  have xu := append_inj_left (cut.trans hu.symm) (by omega)
  rw [← xu, tx]

end List
