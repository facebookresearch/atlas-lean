/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping

/-!
# Gaps between word lengths in context-free languages
-/

public section

namespace Cslib.Language

variable {α : Type*} {L : Language α}

/-- **Bounded gaps below long context-free words.** For a context-free language $L$ there is a
positive integer $p$ such that each word $w\in L$ of length at least $p$ has a shorter word
$t\in L$ with $|w|-|t|\le p$. The shorter word need not be a prefix of $w$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
A. Maheshwari and M. Smid, *Introduction
to Theory of Computation*, 29 August 2024, Theorem 3.8.1, p. 124,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The pumping lemma
permits deleting both repeated parts of a sufficiently long word, whose combined length is
positive and at most the pumping length. The bounded gap below the length of each sufficiently
long word is proved here. -/
theorem IsContextFree.exists_shorter_length (h : L.IsContextFree) :
    ∃ p : ℕ, 0 < p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ t ∈ L, t.length < w.length ∧ w.length ≤ t.length + p := by
  obtain ⟨p, hp, pump⟩ := IsContextFree.pumping h
  refine ⟨p, hp, fun w hw hl => ?_⟩
  obtain ⟨u, v, x, y, z, he, hpos, hbound, hall⟩ := pump w hw hl
  refine ⟨u ++ x ++ z, by simpa using hall 0, ?_, ?_⟩ <;>
    have hv : 0 < (v ++ y).length := List.length_pos_iff.mpr hpos <;>
    simp only [he, List.length_append] at * <;> omega

/-- **Lengths that are powers of a fixed base are not context-free.** Over a nonempty
alphabet, for every natural base $b\ge2$, the words of length $b^k$ for some $k\ge0$ do not form
a context-free language.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
A. Maheshwari and M. Smid, *Introduction
to Theory of Computation*, 29 August 2024, Theorem 3.8.1, p. 124,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The pumping lemma
permits deleting both repeated parts of a sufficiently long word, whose combined length is
positive and at most the pumping length. The exclusion of all fixed-base power-length languages
on nonempty alphabets is proved here. -/
theorem not_isContextFree_length_powers [Nonempty α] {b : ℕ} (hb : 2 ≤ b) :
    ¬ Language.IsContextFree {w : List α | ∃ k : ℕ, w.length = b ^ k} := by
  intro h
  obtain ⟨p, _, shorter⟩ := IsContextFree.exists_shorter_length h
  have hp : p < b ^ p := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb p)
  let w := List.replicate (b ^ (p + 1)) (Classical.arbitrary α)
  have hw : w.length = b ^ (p + 1) := List.length_replicate
  have hgap : b ^ p + p < b ^ (p + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (b ^ p) hb
    omega
  obtain ⟨t, ⟨k, hk⟩, hlt, hnear⟩ := shorter w ⟨p + 1, hw⟩ (by omega)
  have hk' : k ≤ p := by
    by_contra! hx
    have := Nat.pow_le_pow_right (by omega : 0 < b) (show p + 1 ≤ k by omega)
    omega
  have := Nat.pow_le_pow_right (by omega : 0 < b) hk'
  omega

end Cslib.Language
