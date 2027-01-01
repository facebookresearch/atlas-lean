/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.NovelPrefixFactorIncrement
public import MathlibExt.Combinatorics.Words.PalindromicClosure

/-! # Distinct palindromes and rich words -/

public section

namespace List

variable {α : Type*}

-- A shorter palindromic suffix also occurs at the start of the longer one.
private theorem shorter_palindrome_infix {u p q w : List α} {a : α}
    (h : u ++ p = w ++ [a]) (hp : p.Palindrome) (hq : q.Palindrome)
    (hs : q <:+ p) (hne : q ≠ p) : q <:+: w := by
  have pre : q <+: p := by simpa only [hp.reverse_eq, hq.reverse_eq] using hs.reverse
  have sub : u ++ q <+: w ++ [a] := h ▸ (prefix_append_right_inj u).2 pre
  have old : u ++ q <+: w := by
    refine (prefix_concat_iff.mp sub).resolve_left ?_
    exact fun he => hne (append_cancel_left (he.trans h.symm))
  exact (suffix_append u q).isInfix.trans old.isInfix

open Classical in
/-- A word $w$ of length $n$ over any alphabet has at most $n+1$ distinct palindromic
contiguous factors, including the empty word. Equality (richness) holds exactly when the
longest palindromic suffix of each nonempty prefix occurs only at the end of that prefix,
not anywhere in the prefix with its final letter removed. The empty word is rich.

Source: X. Droubay, J. Justin and G. Pirillo, *Episturmian words and some constructions of de
Luca and Rauzy*, Theoretical Computer Science 255 (2001), 539–553 (not read; unverified). -/
theorem card_palindromic_factors_le_and_eq_iff (w : List α) :
    ((NewFactors.factors w).filter Palindrome).card ≤ w.length + 1 ∧
    (((NewFactors.factors w).filter Palindrome).card = w.length + 1 ↔
      ∀ v, v <+: w → v ≠ [] → ∀ p, p <:+ v → p.Palindrome →
        (∀ q, q <:+ v → q.Palindrome → q.length ≤ p.length) → ¬p <:+: v.dropLast) := by
  let pals (v : List α) := (NewFactors.factors v).filter Palindrome
  induction w using reverseRecOn with
  | nil => simp [NewFactors.factors, Finset.filter_singleton, Palindrome.nil]
  | append_singleton w a ih =>
    obtain ⟨u, p, cut, hp, longest, _, _⟩ := exists_shortest_palindromic_closure (w ++ [a])
    have hs : p <:+ w ++ [a] := ⟨u, cut.symm⟩
    have mem (v q : List α) : q ∈ pals v ↔ q <:+: v ∧ q.Palindrome := by
      rw [Finset.mem_filter, (NewFactors.growth a w).1 v q]
    -- Only the longest palindromic suffix can be new.
    have step : pals (w ++ [a]) = insert p (pals w) := by
      ext q
      rw [mem, infix_concat_iff, Finset.mem_insert, mem]
      constructor
      · rintro ⟨hq | hq, hpal⟩
        · by_cases he : q = p
          · exact Or.inl he
          have sub := suffix_of_suffix_length_le hq hs (longest q hq hpal)
          exact Or.inr ⟨shorter_palindrome_infix cut.symm hp hpal sub he, hpal⟩
        · exact Or.inr ⟨hq, hpal⟩
      · rintro (rfl | ⟨hq, hpal⟩)
        · exact ⟨Or.inl hs, hp⟩
        · exact ⟨Or.inr hq, hpal⟩
    have oldBound : (pals w).card ≤ w.length + 1 := ih.1
    have bounds : (pals (w ++ [a])).card ≤ (w ++ [a]).length + 1 ∧
        ((pals (w ++ [a])).card = (w ++ [a]).length + 1 ↔
          (pals w).card = w.length + 1 ∧ ¬p <:+: w) := by
      rw [step, length_append, length_singleton]
      by_cases h : p <:+: w
      · rw [Finset.card_insert_of_mem ((mem w p).2 ⟨h, hp⟩)]
        refine ⟨by omega, fun he => False.elim (by omega), fun he => (he.2 h).elim⟩
      · rw [Finset.card_insert_of_notMem (fun hm => h ((mem w p).1 hm).1)]
        exact ⟨Nat.succ_le_succ oldBound, fun he => ⟨Nat.succ.inj he, h⟩,
          fun he => congrArg Nat.succ he.1⟩
    refine ⟨bounds.1, bounds.2.trans ?_⟩
    constructor
    · rintro ⟨hw, fresh⟩ v hv hn q hq hpal hmax
      rcases prefix_concat_iff.mp hv with rfl | hv
      · have eq := (suffix_of_suffix_length_le hq hs (longest q hq hpal)).eq_of_length_le
          (hmax p hs hp)
        rwa [dropLast_concat, eq]
      · exact ih.2.mp hw v hv hn q hq hpal hmax
    · intro hall
      refine ⟨ih.2.mpr (fun v hv => hall v (prefix_append_of_prefix hv)), ?_⟩
      simpa only [dropLast_concat] using hall _ (prefix_refl _) (by simp) p hs hp longest

end List
