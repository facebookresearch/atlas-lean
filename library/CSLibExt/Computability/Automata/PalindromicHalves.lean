/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Palindrome
public import Mathlib.SetTheory.Cardinal.Finite
import CSLibExt.Computability.Automata.SuffixNfaShortestCutBound
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-!
# Palindromes accepted by a nondeterministic automaton

`NFA.palindromicHalves` has one state for each ordered pair of states of the original
machine. Its initial pairs consist of a start state and an accepting state. Each letter
moves the first component forwards and the second backwards. A pair is accepting if its
components coincide or a single transition leads from the first to the second.

`NFA.palindromicHalves_spec` gives the state count, language and regularity of this machine.
`NFA.exists_short_accepted_palindrome` bounds the length of a shortest accepted palindrome.
-/

@[expose] public section

namespace NFA

variable {α σ : Type*} (M : NFA α σ)

def palindromicHalves : NFA α (σ × σ) where
  start := M.start ×ˢ M.accept
  step p a := M.step p.1 a ×ˢ M.reverse.step p.2 a
  accept := {p | ∃ c : List α, c.length ≤ 1 ∧ p.2 ∈ M.evalFrom {p.1} c}

-- The two runs cover the prefix and suffix outside the unexamined centre.
private theorem mem_eval_palindromicHalves (x : List α) (s t : σ) :
    (s, t) ∈ M.palindromicHalves.eval x ↔ s ∈ M.eval x ∧ x.reverse ∈ M.acceptsFrom {t} := by
  induction x using List.reverseRecOn generalizing s t with
  | nil => simp [palindromicHalves]
  | append_singleton x a ih =>
    rw [eval_append_singleton, eval_append_singleton, mem_stepSet, mem_stepSet,
      List.reverse_append, List.reverse_singleton, List.singleton_append, cons_mem_acceptsFrom,
      stepSet_singleton]
    constructor
    · rintro ⟨⟨u, v⟩, huv, hs, ht⟩
      obtain ⟨hu, w, hw, hv⟩ := (ih u v).mp huv
      exact ⟨⟨u, hu, hs⟩, w, hw, mem_evalFrom_iff_exists.mpr ⟨v, ht, hv⟩⟩
    · rintro ⟨⟨u, hu, hs⟩, w, hw, h⟩
      obtain ⟨v, ht, hv⟩ := mem_evalFrom_iff_exists.mp h
      exact ⟨(u, v), (ih u v).mpr ⟨hu, w, hw, hv⟩, hs, ht⟩

theorem mem_accepts_palindromicHalves {x : List α} :
    x ∈ M.palindromicHalves.accepts ↔
      ∃ c : List α, c.length ≤ 1 ∧ x ++ c ++ x.reverse ∈ M.accepts := by
  constructor
  · rintro ⟨⟨s, t⟩, ⟨c, hc, hst⟩, h⟩
    obtain ⟨hs, u, hu, htu⟩ := (M.mem_eval_palindromicHalves x s t).mp h
    refine ⟨c, hc, u, hu, ?_⟩
    rw [eval, evalFrom_append, evalFrom_append]
    exact mem_evalFrom_iff_exists.mpr ⟨t, mem_evalFrom_iff_exists.mpr ⟨s, hs, hst⟩, htu⟩
  · rintro ⟨c, hc, u, hu, h⟩
    rw [eval, evalFrom_append, evalFrom_append] at h
    obtain ⟨t, ht, htu⟩ := mem_evalFrom_iff_exists.mp h
    obtain ⟨s, hs, hst⟩ := mem_evalFrom_iff_exists.mp ht
    exact ⟨(s, t), ⟨c, hc, hst⟩, (M.mem_eval_palindromicHalves x s t).mpr ⟨hs, u, hu, htu⟩⟩

/-- **First halves of accepted palindromes.** Let $M$ be an $n$-state nondeterministic
finite automaton without silent transitions, over any alphabet. Its paired automaton has
$n^2$ states and accepts exactly those words $x$ for which $M$ accepts $xcx^R$ for some
word $c$ of length at most one, where $x^R$ denotes reversal. This language is regular.
The start and accepting sets of $M$ are arbitrary, possibly empty.

Source: T. Anderson, J. Loftus, N. Rampersad, N. Santean and J. Shallit,
*Detecting palindromes, patterns and borders in regular languages*, Information and
Computation 207 (2009), 1096–1118. -/
theorem palindromicHalves_spec [Finite σ] :
    Nat.card (σ × σ) = Nat.card σ ^ 2 ∧
    M.palindromicHalves.accepts =
      {x : List α | ∃ c : List α, c.length ≤ 1 ∧ x ++ c ++ x.reverse ∈ M.accepts} ∧
    M.palindromicHalves.accepts.IsRegular := by
  refine ⟨by rw [Nat.card_prod, pow_two], ?_, ?_⟩
  · ext x
    exact M.mem_accepts_palindromicHalves
  · exact Language.isRegular_iff.mpr
      ⟨Set (σ × σ), Fintype.ofFinite _, M.palindromicHalves.toDFA, toDFA_correct⟩

private theorem split_palindrome {w : List α} (hw : w.Palindrome) :
    ∃ x c : List α, c.length ≤ 1 ∧ w = x ++ c ++ x.reverse := by
  induction hw with
  | nil => exact ⟨[], [], Nat.zero_le _, rfl⟩
  | singleton a => exact ⟨[], [a], le_rfl, rfl⟩
  | cons_concat a _ ih =>
    obtain ⟨x, c, hc, rfl⟩ := ih
    exact ⟨a :: x, c, hc, by simp [List.append_assoc]⟩

/-- **A short accepted palindrome.** If a nondeterministic finite automaton with $n$ states
and no silent transitions accepts a palindrome, it accepts one of length strictly less than
$2n^2$. The alphabet and the sets of start and accepting states are arbitrary. A palindrome
is a word equal to its reversal, including the empty word.

Source: T. Anderson, J. Loftus, N. Rampersad, N. Santean and J. Shallit,
*Detecting palindromes, patterns and borders in regular languages*, Information and
Computation 207 (2009), 1096–1118. -/
theorem exists_short_accepted_palindrome [Finite σ] (h : ∃ w ∈ M.accepts, w.Palindrome) :
    ∃ w ∈ M.accepts, w.Palindrome ∧ w.length < 2 * Nat.card σ ^ 2 := by
  classical
  let _ := Fintype.ofFinite σ
  -- Minimise the length in the paired automaton, not in its determinisation.
  have hex : ∃ n, ∃ x ∈ M.palindromicHalves.accepts, x.length = n := by
    obtain ⟨w, hw, hp⟩ := h
    obtain ⟨x, c, hc, rfl⟩ := split_palindrome hp
    exact ⟨_, x, M.mem_accepts_palindromicHalves.mpr ⟨c, hc, hw⟩, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  have bound := NfaCuts.lower M.palindromicHalves x hx fun y hy =>
    hlen.trans_le (Nat.find_min' hex ⟨y, hy, rfl⟩)
  rw [← Nat.card_eq_fintype_card, M.palindromicHalves_spec.1] at bound
  obtain ⟨c, hc, hw⟩ := M.mem_accepts_palindromicHalves.mp hx
  refine ⟨_, hw, List.Palindrome.of_reverse_eq ?_, ?_⟩
  · have hrev : c.reverse = c := by
      match c with
      | [] | [_] => rfl
      | _ :: _ :: _ => simp at hc
    simp [hrev, List.append_assoc]
  · simp only [List.length_append, List.length_reverse]
    omega

end NFA
