/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RichWords
import Mathlib.Data.Finset.Max

/-! # Richness and complete returns to palindromes -/

public section

namespace List

variable {α : Type*}

-- Between the last earlier occurrence of p and its final occurrence there is no other start.
private theorem last_earlier_return {v p : List α} (hn : v ≠ []) (hs : p <:+ v)
    (he : p <:+: v.dropLast) :
    ∃ r, r <:+ v ∧ p.length < r.length ∧ p <+: r ∧ p <:+ r ∧
      ∀ i, 0 < i → i < r.length - p.length → ¬p <+: r.drop i := by
  classical
  let starts := (Finset.range (v.length - p.length)).filter fun i => p <+: v.drop i
  have mem (i : ℕ) : i ∈ starts ↔ i < v.length - p.length ∧ p <+: v.drop i := by
    rw [Finset.mem_filter, Finset.mem_range]
  have ne : starts.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := infix_iff_prefix_suffix.mp he
    have lt := ht.length_le
    have le := ht'.length_le
    have pos := length_pos_of_ne_nil hn
    refine ⟨v.dropLast.length - t.length, (mem _).mpr ⟨?_, ht.trans ?_⟩⟩
    · rw [length_dropLast] at *
      omega
    · conv => lhs; rw [suffix_iff_eq_drop.mp ht']
      exact (dropLast_prefix v).drop _
  let j := starts.max' ne
  obtain ⟨hj, pre⟩ := (mem j).mp (Finset.max'_mem starts ne)
  have len : p.length < (v.drop j).length := by rw [length_drop]; omega
  refine ⟨v.drop j, drop_suffix j v, len, pre,
    suffix_of_suffix_length_le hs (drop_suffix j v) len.le, ?_⟩
  intro i hi hi' hocc
  rw [drop_drop] at hocc
  have hle : j + i ≤ j := Finset.le_max' starts _ ((mem _).mpr ⟨by
    rw [length_drop] at hi'
    omega, hocc⟩)
  omega

open Classical in
/-- A finite word $w$ over any alphabet is rich (has $|w|+1$ distinct palindromic factors,
including the empty word) if and only if every complete return in $w$ to a nonempty palindrome
is a palindrome. A complete return to $p$ is a factor strictly longer than $p$ in which $p$
occurs at the start and end and nowhere else. The two occurrences can overlap.

Source: A. Glen, J. Justin, S. Widmer and L. Q. Zamboni, *Palindromic richness*,
European Journal of Combinatorics 30 (2009), §2 (not read; unverified). -/
theorem rich_iff_palindromic_complete_returns (w : List α) :
    ((NewFactors.factors w).filter Palindrome).card = w.length + 1 ↔
      ∀ r, r <:+: w → ∀ p, p ≠ [] → p.Palindrome → p.length < r.length →
        p <+: r → p <:+ r → (∀ i, 0 < i → i < r.length - p.length → ¬p <+: r.drop i) →
        r.Palindrome := by
  constructor
  · intro hw r hr p hn hp lt pre suf only
    let rich (v : List α) := ((NewFactors.factors v).filter Palindrome).card = v.length + 1
    have pref {x y : List α} (h : x <+: y) (hy : rich y) : rich x := by
      apply (card_palindromic_factors_le_and_eq_iff x).2.mpr
      exact fun v hv => (card_palindromic_factors_le_and_eq_iff y).2.mp hy v (hv.trans h)
    have rev (v : List α) : rich v.reverse ↔ rich v := by
      have mem := (NewFactors.growth (p.head hn) v).1
      have eq : (NewFactors.factors v.reverse).filter Palindrome =
          (NewFactors.factors v).filter Palindrome := by
        ext q
        rw [Finset.mem_filter, Finset.mem_filter, mem, mem]
        exact and_congr_left fun hq => by simpa only [hq.reverse_eq] using
          (reverse_infix (l₁ := q) (l₂ := v))
      simp only [rich, eq, length_reverse]
    have hrich : rich r := by
      obtain ⟨t, ht, ht'⟩ := infix_iff_suffix_prefix.mp hr
      exact (rev r).mp (pref ht.reverse ((rev t).mpr (pref ht' hw)))
    obtain ⟨u, q, cut, hq, longest, _, _⟩ := exists_shortest_palindromic_closure r
    have qs : q <:+ r := ⟨u, cut.symm⟩
    have pq := suffix_of_suffix_length_le suf qs (longest p suf hp)
    have fresh := (card_palindromic_factors_le_and_eq_iff r).2.mp hrich r (prefix_refl r)
      (ne_nil_of_length_pos (by omega)) q qs hq longest
    have longer : p.length < q.length := by
      by_contra! h
      have earlier := prefix_of_prefix_length_le pre (dropLast_prefix r) (by
        rw [length_dropLast]; omega)
      exact fresh ((pq.eq_of_length_le h) ▸ earlier.isInfix)
    have start : p <+: q := by simpa only [hp.reverse_eq, hq.reverse_eq] using pq.reverse
    -- The longer suffix begins with p, and its start cannot be an interior occurrence.
    have lu : r.length = u.length + q.length := by simpa using congrArg length cut
    by_cases h : u = []
    · simpa only [cut, h, nil_append] using hq
    apply (only u.length (length_pos_of_ne_nil h) (by omega) ?_).elim
    rw [cut, drop_left]
    exact start
  · intro returns
    apply (card_palindromic_factors_le_and_eq_iff w).2.mpr
    intro v hv hn p hs hp longest he
    have pn : p ≠ [] := by
      induction v using reverseRecOn with
      | nil => contradiction
      | append_singleton v a _ =>
        have h := longest [a] (suffix_append v [a]) (.singleton a)
        exact ne_nil_of_length_pos h
    obtain ⟨r, hr, lt, pre, suf, only⟩ := last_earlier_return hn hs he
    have pal := returns r (hr.isInfix.trans hv.isInfix) p pn hp lt pre suf only
    exact lt.not_ge (longest r hr pal)

end List
