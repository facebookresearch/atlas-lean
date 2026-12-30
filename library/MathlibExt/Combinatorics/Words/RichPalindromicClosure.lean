/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RichWords

/-! # Right palindromic closure preserves richness -/

public section

namespace List

open Classical in
/-- Let $w$ be a finite word over any alphabet with $|w|+1$ distinct palindromic factors,
counting the empty word. If $v$ is a shortest palindrome with prefix $w$, then $v$ has
$|v|+1$ distinct palindromic factors, again including the empty word.

Source: A. Glen, J. Justin, S. Widmer and L. Q. Zamboni, *Palindromic richness*,
European Journal of Combinatorics 30 (2009), §2 (not read; unverified). -/
theorem rich_of_shortest_palindromic_closure {α : Type*} {w v : List α}
    (hw : ((NewFactors.factors w).filter Palindrome).card = w.length + 1)
    (pre : w <+: v) (pal : v.Palindrome)
    (shortest : ∀ z, w <+: z → z.Palindrome → v.length ≤ z.length) :
    ((NewFactors.factors v).filter Palindrome).card = v.length + 1 := by
  let rich (t : List α) := ((NewFactors.factors t).filter Palindrome).card = t.length + 1
  have extend (t : List α) (a : α) (q : List α) (ht : rich t) (hq : q.Palindrome)
      (hs : q <:+ t ++ [a]) (fresh : ¬q <:+: t) : rich (t ++ [a]) := by
    apply (card_palindromic_factors_le_and_eq_iff _).2.mpr
    intro z hz hn p hp hpal longest
    rcases prefix_concat_iff.mp hz with rfl | hz
    · rw [dropLast_concat]
      have sub := suffix_of_suffix_length_le hs hp (longest q hs hq)
      exact fun h => fresh (sub.isInfix.trans h)
    · exact (card_palindromic_factors_le_and_eq_iff t).2.mp ht z hz hn p hp hpal longest
  -- Carry the uniquely occurring suffix through each successive wrapping.
  have wrap (u p : List α) (hp : p.Palindrome) (hr : rich (u ++ p))
      (fresh : ¬p <:+: (u ++ p).dropLast) : rich (u ++ p ++ u.reverse) := by
    induction u using reverseRecOn generalizing p with
    | nil => simpa using hr
    | append_singleton u a ih =>
      let q := a :: (p ++ [a])
      have hq : q.Palindrome := Palindrome.cons_concat a hp
      have cut : u ++ q = (u ++ [a] ++ p) ++ [a] := by simp [q]
      have new : ¬q <:+: u ++ [a] ++ p := by
        rintro ⟨x, y, eq⟩
        have e : (x ++ [a]) ++ p ++ (a :: y) = u ++ [a] ++ p := by simpa [q] using eq
        apply fresh
        rw [← e, dropLast_append_cons]
        exact infix_append ..
      have nextRich := extend _ a q hr hq ⟨u, cut⟩ new
      rw [← cut] at nextRich
      have nextFresh : ¬q <:+: (u ++ q).dropLast := by rwa [cut, dropLast_concat]
      simpa [q] using ih q hq nextRich nextFresh
  by_cases hn : w = []
  · have e := pre.eq_of_length_le (shortest w (prefix_refl w) (by rw [hn]; exact .nil))
    rwa [← e]
  obtain ⟨u, p, cut, hp, longest, candidate, unique⟩ := exists_shortest_palindromic_closure w
  have fresh := (card_palindromic_factors_le_and_eq_iff w).2.mp hw w (prefix_refl w) hn
    p ⟨u, cut.symm⟩ hp longest
  have eq := (unique v pre pal).resolve_right (not_lt.mpr (shortest _ (prefix_append ..) candidate))
  rw [eq, cut]
  exact wrap u p hp (cut ▸ hw) (cut ▸ fresh)

end List
