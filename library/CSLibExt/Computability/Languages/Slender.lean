/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Data.Set.Card

/-!
# Slender languages

Slenderness bounds the number of distinct words of each length uniformly. Letter-boundedness
instead restricts the order of the letters to a prescribed sequence of unary blocks; requiring the
letters of the blocks to be distinct gives the languages that Kutrib and Malcher call bounded. We
use extended cardinality so that a length fiber over an infinite alphabet cannot be mistaken for
an empty fiber.

## References

* O. H. Ibarra, I. McQuillan, and B. Ravikumar, [On counting functions and slenderness of
  languages][imr], Section 2, for the counting function, slenderness, and letter-boundedness.
* Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
  Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
  Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer
  Science 3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the
  definitions of Section 2 (bounded languages), for letter-boundedness with distinct letters.

[imr]: https://arxiv.org/abs/1903.03504v1
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability ENat

variable {α : Type*}

/-- The words in `L` of length exactly `n`. -/
def lengthFiber (L : Language α) (n : ℕ) : Set (List α) :=
  {w | w ∈ L ∧ w.length = n}

/-- Number of distinct words in `L` of length `n`, with `⊤` for an infinite fiber. -/
noncomputable def countAtLength (L : Language α) (n : ℕ) : ℕ∞ := (lengthFiber L n).encard

/-- `L` is `k`-slender when `k` is positive and each length has at most `k` words. -/
def IsKSlender (L : Language α) (k : ℕ) : Prop :=
  0 < k ∧ ∀ n, countAtLength L n ≤ k

/-- `L` is thin when it is `1`-slender. -/
def IsThin (L : Language α) : Prop := IsKSlender L 1

/-- `L` is slender when some positive bound works for all lengths. -/
def IsSlender (L : Language α) : Prop := ∃ k, IsKSlender L k

/-- The product of the singleton-letter stars in the prescribed order. A block may be empty;
for an empty list of letters the language contains just the empty word. -/
def letterBlockLanguage (letters : List α) : Language α :=
  (letters.map fun a => ({[a]} : Language α)∗).prod

/-- `L` is letter-bounded if it is contained in some finite product of singleton-letter stars. -/
def IsLetterBounded (L : Language α) : Prop := ∃ letters : List α, L ≤ letterBlockLanguage letters

/-- **Letter-bounded language with distinct letters.** A language $L$ over an alphabet $\alpha$ is
letter-bounded with distinct letters if $L \subseteq a_1^* a_2^* \cdots a_k^*$ for some $k \ge 0$
and some pairwise distinct letters $a_1, \dots, a_k$ of $\alpha$, where $a_1^* a_2^* \cdots a_k^*$
is the set of the words $a_1^{m_1} a_2^{m_2} \cdots a_k^{m_k}$ with $m_1, \dots, m_k \ge 0$, which
is $\{\varepsilon\}$ for $k = 0$. Kutrib and Malcher call such a language bounded.

Source: Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse
Communication", in *Proceedings of the Eleventh International Workshop on Descriptional
Complexity of Formal Systems (DCFS 2009)*, Electronic Proceedings in Theoretical Computer Science
3, 2009, pp. 163–172, doi:10.4204/EPTCS.3.15; read in arXiv:0907.5128v1, the definitions of
Section 2 (bounded languages). -/
def IsDistinctLetterBounded (L : Language α) : Prop :=
  ∃ letters : List α, letters.Nodup ∧ L ≤ letterBlockLanguage letters

/-- **Letter-bounded with distinct letters implies letter-bounded.** If a language $L$ is
letter-bounded with distinct letters, that is, $L \subseteq a_1^* \cdots a_k^*$ for some pairwise
distinct letters $a_1, \dots, a_k$, then $L$ is letter-bounded: $L \subseteq b_1^* \cdots b_m^*$ for
some letters $b_1, \dots, b_m$, not necessarily distinct.

Source: derived here. -/
theorem IsDistinctLetterBounded.isLetterBounded {L : Language α}
    (h : IsDistinctLetterBounded L) : IsLetterBounded L :=
  let ⟨letters, _, hL⟩ := h
  ⟨letters, hL⟩

/-- A word belongs to a length fiber exactly when it is in the language and has that length. -/
theorem mem_lengthFiber {L : Language α} {n : ℕ} {w : List α} :
    w ∈ lengthFiber L n ↔ w ∈ L ∧ w.length = n := Iff.rfl

/-- Restricting a language cannot increase its number of words at any length. -/
theorem countAtLength_mono {L M : Language α} (h : L ≤ M) (n : ℕ) :
    countAtLength L n ≤ countAtLength M n :=
  Set.encard_le_encard fun _ hw => ⟨h hw.1, hw.2⟩

/-- Each length fiber of a `k`-slender language is finite, even for an infinite alphabet. -/
theorem IsKSlender.finite_fiber {L : Language α} {k : ℕ} (h : IsKSlender L k) (n : ℕ) :
    (lengthFiber L n).Finite := Set.finite_of_encard_le_coe (h.2 n)

/-- Thinness means that any two words of the same length belonging to the language are equal. -/
theorem isThin_iff {L : Language α} :
    IsThin L ↔ ∀ u v : List α, u ∈ L → v ∈ L → u.length = v.length → u = v := by
  constructor
  · intro h u v hu hv huv
    have hn : (lengthFiber L u.length).encard ≤ 1 := h.2 u.length
    exact Set.encard_le_one_iff.mp hn u v ⟨hu, rfl⟩ ⟨hv, huv.symm⟩
  · intro h
    refine ⟨by decide, fun n => ?_⟩
    exact Set.encard_le_one_iff.mpr (fun u v hu hv => h u v hu.1 hv.1 (hu.2.trans hv.2.symm))

/-- The union of a `k`-slender and an `m`-slender language is `(k + m)`-slender. -/
theorem IsKSlender.union {L M : Language α} {k m : ℕ} (hL : IsKSlender L k)
    (hM : IsKSlender M m) : IsKSlender (L + M) (k + m) := by
  refine ⟨Nat.add_pos_left hL.1 m, fun n => ?_⟩
  have hf : lengthFiber (L + M) n = lengthFiber L n ∪ lengthFiber M n := by
    ext w
    simp only [mem_lengthFiber, Language.mem_add, Set.mem_union]
    exact or_and_right
  change (lengthFiber (L + M) n).encard ≤ ((k + m : ℕ) : ℕ∞)
  rw [hf, Nat.cast_add]
  exact (Set.encard_union_le _ _).trans (add_le_add (hL.2 n) (hM.2 n))

/-- The union of two slender languages is slender. -/
theorem IsSlender.union {L M : Language α} (hL : IsSlender L) (hM : IsSlender M) :
    IsSlender (L + M) := by
  obtain ⟨k, hk⟩ := hL
  obtain ⟨m, hm⟩ := hM
  exact ⟨k + m, hk.union hm⟩

private theorem replicate_mem_singleLetter_star (a : α) (n : ℕ) :
    List.replicate n a ∈ ({[a]} : Language α)∗ := by
  rw [← List.flatten_replicate_singleton (n := n) (a := a)]
  exact Language.join_mem_kstar fun _ hw =>
    Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hw)

/-- Two consecutive, distinct letter blocks already admit at least `n + 1` words at length `n`. -/
theorem le_countAtLength_two_blocks {a b : α} (hab : a ≠ b) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ countAtLength (letterBlockLanguage [a, b]) n := by
  classical
  let g (i : ℕ) := List.replicate i a ++ List.replicate (n - i) b
  have hg (i : ℕ) : (g i).count a = i := by
    simp [g, List.count_append, List.count_replicate, Ne.symm hab]
  have hi : Function.Injective g := by
    intro i j hij
    rw [← hg i, ← hg j, hij]
  have hsub : g '' {i : ℕ | i < n + 1} ⊆ lengthFiber (letterBlockLanguage [a, b]) n := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨?_, ?_⟩
    · change g i ∈ ({[a]} : Language α)∗ * (({[b]} : Language α)∗ * 1)
      rw [mul_one]
      exact Language.append_mem_mul
        (replicate_mem_singleLetter_star a i) (replicate_mem_singleLetter_star b (n - i))
    · change i < n + 1 at hi
      simp only [g, List.length_append, List.length_replicate]
      omega
  have hc := Set.encard_le_encard hsub
  rw [hi.encard_image, Set.Nat.encard_range] at hc
  exact hc

/-- Letter-boundedness does not imply slenderness: for two distinct letters the language
`a* b*` has unboundedly many words per length. -/
theorem not_isSlender_two_blocks {a b : α} (hab : a ≠ b) :
    ¬ IsSlender (letterBlockLanguage [a, b]) := by
  rintro ⟨k, hk⟩
  have h := (le_countAtLength_two_blocks hab k).trans (hk.2 k)
  exact (Nat.not_succ_le_self k) (by exact_mod_cast h)

end Cslib.Language
