/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Prod

/-!
# Synchronous images of regular languages

**Synchronous images** combine one letter from each of two words at every position. The input
words must have equal length. Bitwise AND, OR and XOR are the three binary-alphabet examples.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(a–c), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for closure under bitwise AND, OR and XOR on equal-length binary inputs. The
arbitrary letter map and the product-state proof are given here.
-/

@[expose] public section

namespace Cslib.Language

variable {α β γ : Type*}

/-- **Synchronous image of two languages.** For a letter map $f : A \to B \to C$, take all
words obtained by applying $f$ at corresponding positions of equal-length words in $L$ and $K$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(a–c), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines the three binary operations. The image for a general map on pairs of letters
from possibly different alphabets is defined here. -/
def synchronousImage (f : α → β → γ) (L : Language α) (K : Language β) : Language γ :=
  {w | ∃ x ∈ L, ∃ y ∈ K, x.length = y.length ∧ List.zipWith f x y = w}

private def synchronousNFA {σ τ : Type*} (M : DFA α σ) (N : DFA β τ) (f : α → β → γ) :
    NFA γ (σ × τ) where
  start := {(M.start, N.start)}
  accept := M.accept ×ˢ N.accept
  step s c := {t | ∃ a b, f a b = c ∧ (M.step s.1 a, N.step s.2 b) = t}

private theorem mem_synchronousNFA_evalFrom {σ τ : Type*} (M : DFA α σ) (N : DFA β τ)
    (f : α → β → γ) (s t : σ × τ) (w : List γ) :
    t ∈ (synchronousNFA M N f).evalFrom {s} w ↔
      ∃ x y, x.length = y.length ∧ List.zipWith f x y = w ∧
        (M.evalFrom s.1 x, N.evalFrom s.2 y) = t := by
  induction w generalizing s with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨[], [], rfl, rfl, rfl⟩
    · rintro ⟨x, y, hlen, hz, h⟩
      rcases List.zipWith_eq_nil_iff.mp hz with rfl | rfl
      · obtain rfl : y = [] := List.length_eq_zero_iff.mp hlen.symm
        exact h.symm
      · obtain rfl : x = [] := List.length_eq_zero_iff.mp hlen
        exact h.symm
  | cons c w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨s', ⟨a, b, rfl, rfl⟩, hr⟩
      obtain ⟨x, y, hlen, rfl, ht⟩ := (ih _).mp hr
      exact ⟨a :: x, b :: y, congrArg Nat.succ hlen, rfl, ht⟩
    · rintro ⟨x, y, hlen, hz, ht⟩
      obtain ⟨a, x, b, y, rfl, rfl, rfl, rfl⟩ := List.zipWith_eq_cons_iff.mp hz
      exact ⟨_, ⟨a, b, rfl, rfl⟩, (ih _).mpr ⟨x, y, Nat.succ.inj hlen, rfl, ht⟩⟩

/-- **Regular languages are closed under synchronous images.** If $L$ and $K$ are regular
languages, possibly over different alphabets, and $f$ maps a pair of letters to an output
letter, the words formed by applying $f$ to equal-length words of $L$ and $K$ position by
position form a regular language. The alphabets need not be finite.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(a–c), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks only about the three bitwise operations. Closure for arbitrary letter maps and
alphabets is proved here. -/
theorem IsRegular.synchronousImage {L : Language α} {K : Language β}
    (hL : L.IsRegular) (hK : K.IsRegular) (f : α → β → γ) :
    (synchronousImage f L K).IsRegular := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  obtain ⟨τ, _, N, rfl⟩ := hK
  refine ⟨Set (σ × τ), inferInstance, (synchronousNFA M N f).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext w
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨t, ht, hr⟩
    obtain ⟨x, y, hlen, hz, rfl⟩ := (mem_synchronousNFA_evalFrom M N f _ _ w).mp hr
    exact ⟨x, ht.1, y, ht.2, hlen, hz⟩
  · rintro ⟨x, hx, y, hy, hlen, hz⟩
    exact ⟨(M.eval x, N.eval y), ⟨hx, hy⟩,
      (mem_synchronousNFA_evalFrom M N f _ _ w).mpr ⟨x, y, hlen, hz, rfl⟩⟩

variable {L K : Language Bool}

/-- **Closure under bitwise AND.** The bitwise ANDs of equal-length words from two regular
binary languages form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(a), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity under bitwise AND of equal-length binary words. The proof here
specializes the synchronous-image theorem. -/
theorem IsRegular.bitwiseAnd (hL : L.IsRegular) (hK : K.IsRegular) :
    (Language.synchronousImage Bool.and L K).IsRegular :=
  IsRegular.synchronousImage hL hK Bool.and

/-- **Closure under bitwise OR.** The bitwise ORs of equal-length words from two regular
binary languages form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(b), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity under bitwise OR of equal-length binary words. The proof here
specializes the synchronous-image theorem. -/
theorem IsRegular.bitwiseOr (hL : L.IsRegular) (hK : K.IsRegular) :
    (Language.synchronousImage Bool.or L K).IsRegular :=
  IsRegular.synchronousImage hL hK Bool.or

/-- **Closure under bitwise XOR.** The bitwise exclusive ORs of equal-length words from two
regular binary languages form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 7(c), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity under bitwise XOR of equal-length binary words. The proof here
specializes the synchronous-image theorem. -/
theorem IsRegular.bitwiseXor (hL : L.IsRegular) (hK : K.IsRegular) :
    (Language.synchronousImage Bool.xor L K).IsRegular :=
  IsRegular.synchronousImage hL hK Bool.xor

end Cslib.Language
