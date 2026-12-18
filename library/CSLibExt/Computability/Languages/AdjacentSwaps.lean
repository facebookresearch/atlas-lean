/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Data.List.Lemmas
public import Mathlib.Computability.DFA
import CSLibExt.Computability.Automata.Transducers.Sequential
import CSLibExt.Computability.Languages.Finite
import CSLibExt.Computability.Languages.RegularShuffle

/-!
# Adjacent swaps of words in a regular language

One operation swaps every disjoint pair starting at the left of the word; the other
chooses exactly one pair of neighbors, not necessarily starting at an even position.
-/

@[expose] public section

variable {α : Type*}

/-- **Swapping successive pairs of letters** interchanges the first two letters, then the next
two, and so on, leaving the last letter in place if the word has odd length.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4, Exercise 6(r), printed p. 19 (PDF p. 78),
for the finite-alphabet word operation. -/
def List.swapPairs : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: w => b :: a :: w.swapPairs

/-- **Swapping successive pairs twice restores the original word.**

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4, Exercise 6(r), printed p. 19 (PDF p. 78), for the word operation;
involutivity over an arbitrary alphabet is proved here. -/
@[simp] theorem List.swapPairs_swapPairs : ∀ w : List α, w.swapPairs.swapPairs = w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => congrArg (a :: b :: ·) (swapPairs_swapPairs w)

namespace Cslib.Language

open Cslib.Automata

-- The final output flushes the buffer even when no partner arrived.
private def pairBuffer : SequentialTransducer (Option α) α α where
  start := none
  accept := Set.univ
  initOut := []
  step
    | none, a => (some a, [])
    | some a, b => (none, [b, a])
  finalOut := Option.toList

private theorem pairBuffer_output : ∀ w : List α,
    pairBuffer.runOut none w ++ (pairBuffer.runState none w).toList = w.swapPairs
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => congrArg (b :: a :: ·) (pairBuffer_output w)

/-- **Swapping successive pairs preserves regularity.** Over a finite alphabet, the words
obtained from a regular language by swapping its words' first two letters, then their next two,
and so on, form a regular language. An unmatched final letter is unchanged.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(r), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity after swapping the disjoint pairs in every word of a regular language. The
finite-alphabet closure is proved here. -/
theorem IsRegular.swapPairs [Finite α] {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular (List.swapPairs '' L) := by
  suffices List.swapPairs '' L = pairBuffer.preimage L by
    rw [this]
    exact pairBuffer.isRegular_preimage hL
  rw [Set.image_eq_preimage_of_inverse List.swapPairs_swapPairs List.swapPairs_swapPairs]
  ext w
  change w.swapPairs ∈ L ↔ ∃ u ∈ L, True ∧
    pairBuffer.runOut none w ++ (pairBuffer.runState none w).toList = u
  simp only [true_and, pairBuffer_output, exists_eq_right']

/-- **The one-swap image of a language** consists of the words obtained by choosing exactly one
adjacent pair in a word of the language and interchanging its letters. The two letters may be equal;
words of length less than two offer no choice of pair.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4, Exercise 6(s), printed p. 19 (PDF p. 78),
for the finite-alphabet language operation. -/
def oneSwap (L : Language α) : Language α :=
  {w | ∃ u ∈ L, ∃ i : Fin (u.length - 1), u.swap i (i.val + 1) = w}

private theorem swap_after_prefix (x : List α) (a b : α) (y : List α) :
    (x ++ a :: b :: y).swap x.length (x.length + 1) = x ++ b :: a :: y := by
  induction x with
  | nil => rfl
  | cons c x ih => exact congrArg (c :: ·) ih

private theorem split_at_pair (u : List α) (i : ℕ) (hi : i + 1 < u.length) :
    ∃ x a b y, u = x ++ a :: b :: y ∧ x.length = i := by
  have hi' : i < u.length := by omega
  refine ⟨u.take i, u[i], u[i + 1], u.drop (i + 2), ?_, List.length_take_of_le hi'.le⟩
  rw [List.getElem_cons_drop hi, List.getElem_cons_drop hi', List.take_append_drop]

/-- **Membership in the one-swap image.** A word belongs to the one-swap image exactly when it has
the form $xbay$ with $xaby$ in the original language. Here $a,b$ are letters and $x,y$ are words,
possibly empty.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 4, Exercise 6(s), printed p. 19 (PDF p. 78),
for the finite-alphabet split characterization; the case of an arbitrary alphabet is proved here. -/
theorem mem_oneSwap_iff {L : Language α} {w : List α} :
    w ∈ oneSwap L ↔ ∃ x a b y, x ++ a :: b :: y ∈ L ∧ w = x ++ b :: a :: y := by
  constructor
  · rintro ⟨u, hu, ⟨i, hi⟩, rfl⟩
    obtain ⟨x, a, b, y, rfl, rfl⟩ := split_at_pair u i (by omega)
    exact ⟨x, a, b, y, hu, swap_after_prefix x a b y⟩
  · rintro ⟨x, a, b, y, h, rfl⟩
    exact ⟨_, h, ⟨x.length, by simp⟩, swap_after_prefix x a b y⟩

open RegularShuffle in
private theorem oneSwap_eq_iSup {σ : Type*} (M : DFA α σ) :
    oneSwap M.accepts = ⨆ t ∈ (Set.univ : Set (σ × α × α)),
      let (q, a, b) := t
      fromTo M M.start {q} * ({[b, a]} * fromTo M (M.step (M.step q a) b) M.accept) := by
  ext w
  simp only [mem_oneSwap_iff, Language.mem_iSup, Set.mem_univ, iSup_pos, Prod.exists,
    Language.mem_mul, mem_fromTo, Set.mem_singleton_iff, Language.mem_singleton]
  constructor
  · rintro ⟨x, a, b, y, h, rfl⟩
    refine ⟨M.eval x, a, b, x, rfl, _, ⟨[b, a], rfl, y, ?_, rfl⟩, rfl⟩
    simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_cons] using h
  · rintro ⟨q, a, b, x, rfl, _, ⟨_, rfl, y, hy, rfl⟩, rfl⟩
    exact ⟨x, a, b, y, by simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append,
      DFA.evalFrom_cons] using hy, rfl⟩

/-- **Swapping exactly one adjacent pair preserves regularity.** Over a finite alphabet, the
words obtained by interchanging one adjacent pair anywhere in a word of a regular language
form a regular language. Equal neighbors may be interchanged, but a swap must take place.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(s), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the image under exactly one adjacent swap. The finite-alphabet proof is given here. -/
theorem IsRegular.oneSwap [Finite α] {L : Language α} (hL : L.IsRegular) :
    (Cslib.Language.oneSwap L).IsRegular := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  rw [oneSwap_eq_iSup]
  exact IsRegular.iSup fun _ _ => IsRegular.mul (RegularShuffle.fromTo_isRegular M _ _)
    (IsRegular.mul (IsRegular.singleton_word _) (RegularShuffle.fromTo_isRegular M _ _))

end Cslib.Language
