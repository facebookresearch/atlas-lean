/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Basic

/-! # Alternations in binary words avoiding a scattered pattern -/

@[expose] public section

namespace List.BinaryAlternation

/-- **Alternating binary prefix of a given length.** For a bit $b$ and a natural number $n$,
write $n$ letters, beginning with $b$ and flipping at each subsequent position. At length zero
the word is empty, independently of the initial bit.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The length-indexed
alternating prefix for either starting bit and at length zero is defined here. -/
def alternating (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: alternating (!b) n

/-- **Alternating length needed to embed a binary pattern.** Fix a starting bit $b$ for a
strictly alternating word. To embed a binary pattern by selecting positions in order, its next
letter costs one position if it matches the available bit, two otherwise. After selecting that
letter the available bit is its opposite. The empty pattern costs zero positions.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The recursive
minimum-length cost for a prescribed first available bit is defined here; the book does not
claim minimality of its completion. -/
def embeddingLength (b : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if b = x then 1 else 2) + embeddingLength (!x) xs

/-- **Exact length threshold for embedding in an alternating word.** For an arbitrary finite
binary pattern $p$, starting bit $b$ and length $n$, the alternating word contains $p$ as a
scattered subword exactly when $n$ covers its embedding cost from $b$. A scattered subword
keeps selected positions in their original order and may omit intervening positions.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The necessary and
sufficient length threshold for each starting bit is proved here. -/
theorem sublist_alternating_iff (p : List Bool) (b : Bool) (n : ℕ) :
    p <+ alternating b n ↔ embeddingLength b p ≤ n := by
  induction n generalizing p b with
  | zero => cases p with
    | nil => simp [alternating, embeddingLength]
    | cons x xs => simp [alternating, embeddingLength]; split <;> omega
  | succ n ih =>
    cases p with
    | nil => simp [embeddingLength]
    | cons x xs =>
      by_cases eq : b = x
      · subst x; rw [alternating, cons_sublist_cons, ih]; simp [embeddingLength]; omega
      · have opp : (!b) = x := by cases b <;> cases x <;> simp_all
        rw [alternating, cons_sublist_cons', or_iff_left (by simp [Ne.symm eq]), ih]
        simp [embeddingLength, eq, opp]; omega

private def following (b : Bool) : List Bool → ℕ
  | [] => 0
  | c :: cs => (if b = c then 0 else 1) + following c cs

/-- **Number of changes between consecutive binary letters.** In a finite bit word count the
adjacent pairs whose letters differ. A constant word and an empty word both have count zero.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The recursive
finite-word count, including empty and constant words, implements the text's adjacent-change
convention. -/
@[no_expose] def changes : List Bool → ℕ
  | [] => 0
  | b :: bs => following b bs

private theorem extract (b : Bool) (w : List Bool) : alternating (!b) (following b w) <+ w := by
  induction w generalizing b with
  | nil => simp [following, alternating]
  | cons c cs ih =>
    by_cases eq : b = c
    · subst c; simpa [following] using (ih b).cons b
    · have opp : (!b) = c := by cases b <;> cases c <;> simp_all
      rw [following, ite_eq_right eq, Nat.one_add, alternating, opp]
      exact (ih c).cons_cons c

private theorem full_changes (b : Bool) (n : ℕ) : following b (alternating (!b) n) = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [alternating, following, ite_eq_right (by cases b <;> decide), ih, Nat.one_add]

private theorem upper {a : Bool} {p w : List Bool} (h : ¬a::p <+ w) :
    changes w ≤ embeddingLength (!a) p := by
  cases w with
  | nil => simp [changes]
  | cons b bs =>
    have extracted : alternating b (following b bs + 1) <+ b::bs := (extract b bs).cons_cons b
    have missed : ¬ embeddingLength b (a::p) ≤ following b bs + 1 := by
      intro ok; exact h (((sublist_alternating_iff _ _ _).mpr ok).trans extracted)
    change following b bs ≤ _
    simp only [embeddingLength] at missed
    split at missed <;> omega

/-- **Sharp alternation bound for avoiding a binary scattered subword.** Fix a nonempty
binary pattern whose first bit is $a$ and whose remaining word is $p$. Let $m$ be the shortest
alternating length, starting at the opposite of $a$, in which $p$ embeds. Among all binary
words that omit the whole pattern as a scattered subword, the greatest number of adjacent
bit changes is exactly $m$. The bound also covers a one-letter pattern, where $m=0$.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The greatest
attainable change count for each nonempty forbidden pattern and the exact witness are proved
here, not claimed in the book. -/
theorem greatest_changes_avoiding (a : Bool) (p : List Bool) :
    IsGreatest {n | ∃ w : List Bool, ¬(a::p <+ w) ∧ changes w = n} (embeddingLength (!a) p) := by
  refine ⟨⟨alternating (!a) (embeddingLength (!a) p + 1), ?_, ?_⟩, ?_⟩
  · rw [sublist_alternating_iff]; cases a <;> simp [embeddingLength] <;> omega
  · change following (!a) (alternating (!(!a)) _) = _
    exact full_changes _ _
  · rintro n ⟨w, h, rfl⟩; exact upper h

/-- **Alternation ceiling for a proper binary subword closure.** Let $L$ be any set of finite
bit words and suppose no word of $L$ contains the nonempty pattern $ap$, with first bit $a$
and suffix $p$, as a scattered subword. Any scattered subword of any member of $L$ then has at
most $m$ adjacent bit changes, where $m$ is the least alternating length starting with the
opposite of $a$ that contains $p$ as a scattered subword. No regularity of $L$ is needed.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §2.10.2, Lemma 2.10.4 and its proof, p. 79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
Given an excluded binary word, the text completes it to an alternating word and uses the
length of that extension minus one to bound changes in the subword closure. The ceiling
specialized to the shortest completion and allowing arbitrary binary source sets, including
the empty set, is proved here. -/
theorem changes_subword_closure_le {L : Set (List Bool)} {a : Bool} {p : List Bool}
    (h : ∀ w ∈ L, ¬(a::p <+ w)) {x w : List Bool} (hw : w ∈ L) (hx : x <+ w) :
    changes x ≤ embeddingLength (!a) p := upper fun hp => h w hw (hp.trans hx)

end List.BinaryAlternation
