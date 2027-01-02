/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.TermEvaluationTime

import CSLibExt.Computability.Automata.Tree.Determinization
import Mathlib.Tactic.Ring

/-!
# Membership in the language of a tree automaton in polynomial time

This file proves that one program of the random-access machine `Cslib.Decidability.ramExecN`
decides, for every bottom-up finite tree automaton, given by the lists of its final states and
rules, and every ground term, whether the automaton accepts the term, in a number of steps at most
cubic in the length of the input. The automaton need not be deterministic.

The program evaluates the term bottom-up with a stack of sets of states. At an occurrence of a
symbol it tries all rules and collects the targets of those whose symbol is the given one and whose
child states lie in the sets of the children.

## Main result

* `BottomUpTreeAutomaton.exists_ramAnswersWithin_mem_language`: membership is decided in cubic time.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008),
  Theorem 1.7.3 (uniform membership), <https://inria.hal.science/hal-03367725> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open Unification.FirstOrderTerms (Symbol)
open Cslib.Decidability
open Cslib.Decidability.RAMCmd

universe v

namespace MembershipTime

/-! ## The program

Registers: `0` start of the input; `1` and `2` the end of the unread words of the term and their
number; `3` the first free register of the stack; `4` the number `m` of states; `5` the first
register that is still free for sets of states; `6` the first rule; `7` the number of rules;
`8` and `10` the arity and the number of the current symbol; `11` and `12` the current rule and the
number of rules left; `9`, `13`, `14`, `15`, `16` temporary values. A set of states is a block of
`m` registers, where register `q` of the block is not `0` when `q` is in the set. The stack holds
the first registers of such blocks. -/

/-- Compares one child state of the current rule with the set for the corresponding child, and
sets register `14` to `1` if the state is not in the set. -/
private def checkChild : RAMCmd := block
  [set (.dir 16) (.ind 15) [], set (.dir 16) (.dir 16) [(true, .ind 9)],
    ifz (.ind 16) (set (.dir 14) (.imm 1) []) skip, set (.dir 9) (.dir 9) [(true, .imm 1)],
    set (.dir 15) (.dir 15) [(false, .imm 1)], set (.dir 13) (.dir 13) [(false, .imm 1)]]

/-- Compares the symbol of the current rule with the current symbol, and prepares the comparison
of its child states. -/
private def initRule : RAMCmd := block
  [set (.dir 13) (.ind 11) [(false, .dir 10)], set (.dir 14) (.dir 10) [(false, .ind 11)],
    set (.dir 14) (.dir 13) [(true, .dir 14)], set (.dir 9) (.dir 11) [(true, .imm 1)],
    set (.dir 13) (.ind 9) [], set (.dir 9) (.dir 9) [(true, .imm 2)],
    set (.dir 15) (.dir 3) [(false, .imm 1)]]

/-- Puts the target of the current rule into the new set if the rule applies, and goes to the
next rule. -/
private def finishRule : RAMCmd := block
  [ifz (.dir 14) (block [set (.dir 16) (.dir 11) [(true, .imm 2)],
      set (.dir 16) (.dir 5) [(true, .ind 16)], set (.ind 16) (.imm 1) []]) skip,
    set (.dir 11) (.dir 9) [], set (.dir 12) (.dir 12) [(false, .imm 1)]]

/-- Treats one rule at an occurrence of a symbol. -/
private def tryRule : RAMCmd := seq initRule (seq (.loop (.dir 13) checkChild) finishRule)

/-- Reads the last unread occurrence of a symbol, and goes to the first rule. -/
private def initNode : RAMCmd := block
  [set (.dir 9) (.dir 1) [(false, .imm 1)], set (.dir 8) (.ind 9) [],
    set (.dir 1) (.dir 1) [(false, .imm 2)], set (.dir 10) (.ind 1) [],
    set (.dir 2) (.dir 2) [(false, .imm 2)], set (.dir 11) (.dir 6) [], set (.dir 12) (.dir 7) []]

/-- Replaces the sets of the children on the stack by the new set. -/
private def finishNode : RAMCmd := block
  [set (.dir 3) (.dir 3) [(false, .dir 8)], set (.ind 3) (.dir 5) [],
    set (.dir 3) (.dir 3) [(true, .imm 1)], set (.dir 5) (.dir 5) [(true, .dir 4)]]

/-- Treats one occurrence of a symbol. -/
private def evalNode : RAMCmd := seq initNode (seq (.loop (.dir 12) tryRule) finishNode)

/-- Reads the number of states, goes to the first rule and reads the number of rules. -/
private def initRules : RAMCmd := block
  [set (.dir 4) (.dir 0) [(true, .imm 1)], set (.dir 4) (.ind 4) [],
    set (.dir 1) (.dir 0) [(true, .imm 2)], set (.dir 2) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .dir 2), (true, .imm 1)], set (.dir 7) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .imm 1)], set (.dir 6) (.dir 1) [], set (.dir 2) (.dir 7) []]

/-- Goes from one rule to the next. -/
private def skipRule : RAMCmd := block
  [set (.dir 8) (.dir 1) [(true, .imm 1)], set (.dir 1) (.dir 1) [(true, .ind 8), (true, .imm 3)],
    set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- Goes from the start of the term to its end, and sets up an empty stack after the input and
free registers after the stack. -/
private def initTerm : RAMCmd := block
  [set (.dir 3) (.dir 0) [(true, .dir 0), (false, .imm 17)],
    set (.dir 2) (.dir 3) [(false, .dir 1)], set (.dir 1) (.dir 3) [],
    set (.dir 5) (.dir 0) [(true, .dir 0), (true, .dir 0), (false, .imm 34)]]

/-- Changes the answer to `1` if the next final state is a root state, and goes to the next. -/
private def checkFinal : RAMCmd := block
  [set (.dir 10) (.dir 13) [(true, .ind 1)], ifz (.ind 10) skip (set (.dir 15) (.imm 1) []),
    set (.dir 1) (.dir 1) [(true, .imm 1)], set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- The program without the first part that moves the input. -/
private def decideMembership : RAMCmd :=
  seq initRules (seq (.loop (.dir 2) skipRule) (seq initTerm (seq (.loop (.dir 2) evalNode)
    (seq initFinals (.loop (.dir 2) checkFinal)))))

private theorem eval_checkChild {s : ℕ → ℕ} (h : 16 < s 9) :
    checkChild.eval s 9 = s 9 + 1 ∧ checkChild.eval s 15 = s 15 - 1 ∧
      checkChild.eval s 13 = s 13 - 1 ∧
      (s 14 ≠ 0 → checkChild.eval s 14 ≠ 0) ∧
      (16 < s (s 15) + s (s 9) →
        checkChild.eval s 14 = if s (s (s 15) + s (s 9)) = 0 then 1 else s 14) ∧
      ∀ x, x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → checkChild.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ s 9 = c := by omega
  obtain ⟨y, hy⟩ : ∃ y, s (s 15) + s (s 9) = y := ⟨_, rfl⟩
  have hv : ∀ x, checkChild.eval s x = if x = 13 then s 13 - 1 else if x = 15 then s 15 - 1 else
      if x = 9 then s 9 + 1 else if x = 14 then
        (if y ≠ 16 ∧ s y = 0 then 1 else s 14) else if x = 16 then y else s x := by
    intro x
    by_cases hy' : y = 16 <;> by_cases hx : x = 14
    · simp [checkChild, block, eval, dest, res, bump, Function.update_apply, hne, hy, hy', hx]
    · simp [checkChild, block, eval, dest, res, bump, Function.update_apply, hne, hy, hy', hx]
    all_goals by_cases h₀ : s y = 0 <;>
      simp [checkChild, block, eval, dest, res, bump, Function.update_apply, hne, hy, hy', hx, h₀]
  rw [hy]
  refine ⟨?_, ?_, ?_, fun h₁₄ ↦ ?_, fun hy' ↦ ?_, fun x h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv]
  · rw [hv]
    by_cases h₀ : y ≠ 16 ∧ s y = 0
    · simp [h₀]
    · simp [h₀, h₁₄]
  · simp [hv, show y ≠ 16 by omega]
  · simp [hv, h₁, h₂, h₃, h₄, h₅]

/-- The loop over the child states of a rule. -/
private theorem spec_checkChildren {s : ℕ → ℕ} {n c₀ p : ℕ} {ch : ℕ → ℕ} (h₉ : s 9 = c₀)
    (h₁₃ : s 13 = n) (h₁₅ : s 15 = p) (hc : 16 < c₀) (hch : ∀ i < n, s (c₀ + i) = ch i)
    (hbig : s 14 = 0 → ∀ i < n, 16 < p - i ∧ 16 < s (p - i) + ch i) :
    Spec (.loop (.dir 13) checkChild) s ((checkChild.size + 3) * n + 2) fun t ↦
      t 9 = c₀ + n ∧ (t 14 = 0 ↔ s 14 = 0 ∧ ∀ i < n, s (s (p - i) + ch i) ≠ 0) ∧
        ∀ x, x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t x = s x := by
  refine (Spec.loop (fun k t ↦ ∃ i ≤ n, k = n - i ∧ t 9 = c₀ + i ∧ t 13 = n - i ∧
    t 15 = p - i ∧ (t 14 = 0 ↔ s 14 = 0 ∧ ∀ j < i, s (s (p - j) + ch j) ≠ 0) ∧
      ∀ x, x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t x = s x) ?_
    ⟨0, Nat.zero_le _, rfl, h₉, h₁₃, h₁₅, by simp, fun _ _ _ _ _ _ ↦ rfl⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₉, t₁₃, t₁₅, t₁₄, ht⟩ hne
    have hne : t 13 ≠ 0 := hne
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₉, e₁₅, e₁₃, e₁₄, e₁₄', e⟩ := eval_checkChild (s := t) (by omega)
    generalize checkChild.eval t = t' at *
    refine ⟨n - (i + 1), by omega, i + 1, by omega, rfl, by omega, by omega, by omega, ?_,
      fun x h₁ h₂ h₃ h₄ h₅ ↦ (e x h₁ h₂ h₃ h₄ h₅).trans (ht x h₁ h₂ h₃ h₄ h₅)⟩
    by_cases hbad : t 14 = 0
    · obtain ⟨hs, hprev⟩ := t₁₄.mp hbad
      obtain ⟨hb₁, hb₂⟩ := hbig hs i (by omega)
      have hv₁ : t (t 15) = s (p - i) := by
        rw [t₁₅, ht _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hv₂ : t (t 9) = ch i := by
        rw [t₉, ht _ (by omega) (by omega) (by omega) (by omega) (by omega), hch i (by omega)]
      rw [hv₁, hv₂, ht _ (by omega) (by omega) (by omega) (by omega) (by omega)] at e₁₄'
      rw [e₁₄' hb₂, hbad]
      constructor
      · intro h
        split_ifs at h with h'
        exact ⟨hs, fun j hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hprev j hj
          · exact h'⟩
      · rintro ⟨_, h⟩
        rw [ite_eq_right (h i (by omega))]
    · have hbad' := e₁₄ hbad
      refine ⟨fun h ↦ absurd h hbad', fun h ↦ absurd (t₁₄.mpr ⟨h.1, fun j hj ↦ h.2 j ?_⟩) hbad⟩
      omega
  · rintro t ⟨_, _, ⟨i, hi, _, t₉, t₁₃, _, t₁₄, ht⟩, hz⟩
    have hz : t 13 = 0 := hz
    obtain rfl : i = n := by omega
    exact ⟨t₉, t₁₄, ht⟩

private theorem eval_initRule {s : ℕ → ℕ} (h : 16 < s 11) :
    initRule.eval s 9 = s 11 + 3 ∧ initRule.eval s 13 = s (s 11 + 1) ∧
      initRule.eval s 15 = s 3 - 1 ∧ (initRule.eval s 14 = 0 ↔ s (s 11) = s 10) ∧
      ∀ x, x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 15 → initRule.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ s 11 = c := by omega
  have hv : ∀ x, initRule.eval s x = if x = 15 then s 3 - 1 else if x = 9 then s 11 + 3 else
      if x = 13 then s (s 11 + 1) else
        if x = 14 then (s (s 11) - s 10) + (s 10 - s (s 11)) else s x := by
    intro x
    simp [initRule, block, eval, dest, res, bump, Function.update_apply, hne]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv]
  · simp only [hv]
    simp
    omega
  · simp [hv, h₁, h₂, h₃, h₄]

private theorem eval_finishRule {s : ℕ → ℕ} (h : 16 < s 11) (h₅ : 16 < s 5) :
    finishRule.eval s 11 = s 9 ∧ finishRule.eval s 12 = s 12 - 1 ∧
      ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 16 → finishRule.eval s x =
        if s 14 = 0 ∧ x = s 5 + s (s 11 + 2) then 1 else s x := by
  have hne : ∀ c ≤ 16, ¬ s 11 = c := by omega
  have hne' : ∀ c ≤ 16, ¬ c = s 5 + s (s 11 + 2) := by omega
  have hv : ∀ x, finishRule.eval s x = if x = 12 then s 12 - 1 else if x = 11 then s 9 else
      if s 14 = 0 ∧ x = s 5 + s (s 11 + 2) then 1 else
        if s 14 = 0 ∧ x = 16 then s 5 + s (s 11 + 2) else s x := by
    intro x
    by_cases h₀ : s 14 = 0 <;>
      simp [finishRule, block, eval, dest, res, bump, Function.update_apply, hne, hne', h₀]
  refine ⟨?_, ?_, fun x h₁ h₂ h₃ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv, h₁, h₂, h₃]

private theorem spec_tryRule {s : ℕ → ℕ} {a n q : ℕ} {ch : ℕ → ℕ} (h₁₁ : s 11 = a) (ha : 16 < a)
    (h₅ : 16 < s 5) (hn : s (a + 1) = n) (hq : s (a + 2) = q) (hch : ∀ i < n, s (a + 3 + i) = ch i)
    (hbig : s a = s 10 → ∀ i < n, 16 < s 3 - 1 - i ∧ 16 < s (s 3 - 1 - i) + ch i) :
    Spec tryRule s (38 + 22 * n) fun t ↦
      t 11 = a + n + 3 ∧ t 12 = s 12 - 1 ∧
        ∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t x =
          if (s a = s 10 ∧ ∀ i < n, s (s (s 3 - 1 - i) + ch i) ≠ 0) ∧ x = s 5 + q then 1
          else s x := by
  have h : Spec tryRule s (initRule.size + ((checkChild.size + 3) * n + 2 + finishRule.size))
      fun t ↦ t 11 = a + n + 3 ∧ t 12 = s 12 - 1 ∧
        ∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t x =
          if (s a = s 10 ∧ ∀ i < n, s (s (s 3 - 1 - i) + ch i) ≠ 0) ∧ x = s 5 + q then 1
          else s x := by
    obtain ⟨e₉, e₁₃, e₁₅, e₁₄, e⟩ := eval_initRule (s := s) (by omega)
    refine (Spec.of_loopFree rfl (Q := fun t ↦ t = initRule.eval s) rfl).seq ?_
    rintro _ rfl
    generalize initRule.eval s = t at *
    have ht : ∀ x, 16 < x → t x = s x := fun x hx ↦
      e x (by omega) (by omega) (by omega) (by omega)
    rw [h₁₁] at e₉ e₁₃ e₁₄
    refine (spec_checkChildren (ch := ch) e₉ (e₁₃.trans hn) e₁₅ (by omega)
      (fun i hi ↦ by rw [ht _ (by omega), hch i hi]) fun h i hi ↦ ?_).seq ?_
    · obtain ⟨hb₁, hb₂⟩ := hbig (e₁₄.mp h) i hi
      rw [ht _ hb₁]
      exact ⟨hb₁, hb₂⟩
    rintro t' ⟨t₉, t₁₄, ht'⟩
    have ht'' : ∀ x, 16 < x → t' x = s x := fun x hx ↦
      (ht' x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (ht x hx)
    have hr : ∀ x, x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t' x = s x :=
      fun x h₁ h₂ h₃ h₄ h₅ ↦ (ht' x h₁ h₂ h₃ h₄ h₅).trans (e x h₁ h₂ h₃ h₄)
    have t₁₁ : t' 11 = a := by rw [hr 11 (by simp) (by simp) (by simp) (by simp) (by simp), h₁₁]
    have t₅ : t' 5 = s 5 := hr 5 (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨f₁₁, f₁₂, f⟩ := eval_finishRule (s := t') (by omega) (by omega)
    refine Spec.of_loopFree rfl ⟨by omega, ?_, fun x h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦ ?_⟩
    · rw [f₁₂, hr 12 (by simp) (by simp) (by simp) (by simp) (by simp)]
    · have hiff : t' 14 = 0 ↔ s a = s 10 ∧ ∀ i < n, s (s (s 3 - 1 - i) + ch i) ≠ 0 := by
        rw [t₁₄, e₁₄]
        refine and_congr_right fun h ↦ forall₂_congr fun i hi ↦ ?_
        obtain ⟨hb₁, hb₂⟩ := hbig h i hi
        rw [ht _ hb₁, ht _ hb₂]
      simp only [f x h₂ h₃ h₇, t₁₁, t₅, ht'' (a + 2) (by omega), hq, hr x h₁ h₄ h₅ h₆ h₇, hiff]
  refine h.mono ?_ fun _ h ↦ h
  have h₁ : initRule.size = 20 := rfl
  have h₂ : checkChild.size = 19 := rfl
  have h₃ : finishRule.size = 16 := rfl
  rw [h₁, h₂, h₃]
  omega

/-- The loop over the rules collects the targets of the rules that apply in a new set. -/
private theorem spec_tryRules {s : ℕ → ℕ} {N c p fr W : ℕ} {ad sy n tg : ℕ → ℕ} {ch : ℕ → ℕ → ℕ}
    (h₃ : s 3 = p) (h₅ : s 5 = fr) (h₁₀ : s 10 = c) (h₁₁ : s 11 = ad 0) (h₁₂ : s 12 = N)
    (hstart : 16 < ad 0) (hnext : ∀ j < N, ad (j + 1) = ad j + n j + 3) (hstop : ad N ≤ fr)
    (hsy : ∀ j < N, s (ad j) = sy j) (hn : ∀ j < N, s (ad j + 1) = n j)
    (htg : ∀ j < N, s (ad j + 2) = tg j) (hch : ∀ j < N, ∀ i < n j, s (ad j + 3 + i) = ch j i)
    (hW : ∀ j < N, n j ≤ W) (hzero : ∀ x, fr ≤ x → s x = 0)
    (hbig : ∀ j < N, sy j = c → ∀ i < n j, (16 < p - 1 - i ∧ p - 1 - i < fr) ∧
      16 < s (p - 1 - i) + ch j i ∧ s (p - 1 - i) + ch j i < fr) :
    Spec (.loop (.dir 12) tryRule) s ((41 + 22 * W) * N + 2) fun t ↦
      (∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x < fr → t x = s x) ∧
        ∀ q, t (fr + q) ≠ 0 ↔
          ∃ j < N, (sy j = c ∧ ∀ i < n j, s (s (p - 1 - i) + ch j i) ≠ 0) ∧ tg j = q := by
  have hmono : ∀ i j, i < j → j ≤ N → ad i + n i + 3 ≤ ad j := by
    intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hij hj
      have := hnext j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · have := ih h (by omega)
        omega
      · omega
  have hfr : ∀ j < N, 16 < ad j ∧ ad j + n j + 3 ≤ fr := fun j hj ↦ by
    have := hmono j N hj le_rfl
    rcases Nat.eq_zero_or_pos j with rfl | h
    · omega
    · have := hmono 0 j h hj.le
      omega
  have hsp : 16 < fr := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · omega
    · have := hfr 0 h
      omega
  refine (Spec.loop (b := 38 + 22 * W) (fun k t ↦ ∃ i ≤ N, k = N - i ∧ t 11 = ad i ∧
    t 12 = N - i ∧
    (∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x < fr → t x = s x) ∧
      ∀ q, t (fr + q) ≠ 0 ↔
        ∃ j < i, (sy j = c ∧ ∀ i < n j, s (s (p - 1 - i) + ch j i) ≠ 0) ∧ tg j = q) ?_
    ⟨0, Nat.zero_le _, rfl, h₁₁, h₁₂, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun q ↦ by
      simp [hzero]⟩).mono (by
      rw [Nat.sub_zero, show 38 + 22 * W + 3 = 41 + 22 * W by omega]) ?_
  · rintro _ t ⟨i, hi, rfl, t₁₁, t₁₂, ht, hq⟩ hne
    have hne : t 12 ≠ 0 := hne
    have hiN : i < N := by omega
    obtain ⟨hf₁, hf₂⟩ := hfr i hiN
    have ht' : ∀ x, 16 < x → x < fr → t x = s x := fun x hx hx' ↦
      ht x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx'
    have t₃ : t 3 = p := (ht 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by omega)).trans h₃
    have t₅ : t 5 = fr := (ht 5 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by omega)).trans h₅
    have t₁₀ : t 10 = c := (ht 10 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by omega)).trans h₁₀
    have tsy : t (ad i) = sy i := (ht' _ hf₁ (by omega)).trans (hsy i hiN)
    refine (spec_tryRule (s := t) (n := n i) (q := tg i) (ch := ch i) t₁₁ hf₁ (by omega)
      ((ht' _ (by omega) (by omega)).trans (hn i hiN))
      ((ht' _ (by omega) (by omega)).trans (htg i hiN))
      (fun k hk ↦ (ht' _ (by omega) (by omega)).trans (hch i hiN k hk)) ?_).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hW i hiN)) _) ?_
    · intro hc k hk
      rw [tsy, t₁₀] at hc
      obtain ⟨hb₁, hb₂⟩ := hbig i hiN hc k hk
      rw [t₃, ht' _ hb₁.1 hb₁.2]
      exact ⟨hb₁.1, hb₂.1⟩
    · rintro t' ⟨e₁₁, e₁₂, e⟩
      have hfire : (t (ad i) = t 10 ∧ ∀ k < n i, t (t (t 3 - 1 - k) + ch i k) ≠ 0) ↔
          sy i = c ∧ ∀ k < n i, s (s (p - 1 - k) + ch i k) ≠ 0 := by
        rw [tsy, t₁₀, t₃]
        refine and_congr_right fun hc ↦ forall₂_congr fun k hk ↦ ?_
        obtain ⟨hb₁, hb₂⟩ := hbig i hiN hc k hk
        rw [ht' _ hb₁.1 hb₁.2, ht' _ hb₂.1 hb₂.2]
      simp only [hfire, t₅] at e
      refine ⟨N - (i + 1), by omega, i + 1, by omega, rfl, by rw [e₁₁, hnext i hiN], by omega,
        fun x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hx ↦ ?_, fun q ↦ ?_⟩
      · rw [e x h₁ h₂ h₃ h₄ h₅ h₆ h₇, ite_eq_right fun h ↦ by omega]
        exact ht x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hx
      · rw [e _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        by_cases h : (sy i = c ∧ ∀ k < n i, s (s (p - 1 - k) + ch i k) ≠ 0) ∧ fr + q = fr + tg i
        · rw [ite_eq_left h]
          exact ⟨fun _ ↦ ⟨i, by omega, h.1, by omega⟩, fun _ ↦ one_ne_zero⟩
        · rw [ite_eq_right h, hq]
          constructor
          · rintro ⟨j, hj, hj'⟩
            exact ⟨j, by omega, hj'⟩
          · rintro ⟨j, hj, hj'⟩
            refine ⟨j, ?_, hj'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hj
            · exact absurd ⟨hj'.1, by rw [hj'.2]⟩ h
  · rintro t ⟨_, _, ⟨i, hi, _, _, t₁₂, ht, hq⟩, hz⟩
    have hz : t 12 = 0 := hz
    obtain rfl : i = N := by omega
    exact ⟨ht, hq⟩

private theorem eval_initNode {s : ℕ → ℕ} {a : ℕ} (h : s 1 = a + 2) (ha : 16 < a) :
    initNode.eval s 1 = a ∧ initNode.eval s 2 = s 2 - 2 ∧ initNode.eval s 8 = s (a + 1) ∧
      initNode.eval s 10 = s a ∧ initNode.eval s 11 = s 6 ∧ initNode.eval s 12 = s 7 ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 →
        initNode.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ a = c := by omega
  have hv : ∀ x, initNode.eval s x = if x = 12 then s 7 else if x = 11 then s 6 else
      if x = 2 then s 2 - 2 else if x = 10 then s a else if x = 1 then a else
        if x = 8 then s (a + 1) else if x = 9 then a + 1 else s x := by
    intro x
    simp [initNode, block, eval, dest, res, bump, Function.update_apply, h, hne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦ ?_⟩
  iterate 6 simp [hv]
  simp [hv, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private theorem eval_finishNode {s : ℕ → ℕ} {p : ℕ} (h : s 3 - s 8 = p) (hp : 16 < p) :
    finishNode.eval s 3 = p + 1 ∧ finishNode.eval s 5 = s 5 + s 4 ∧
      ∀ x, x ≠ 3 → x ≠ 5 → finishNode.eval s x = if x = p then s 5 else s x := by
  have hne : ∀ c ≤ 16, ¬ c = p := by omega
  have hv : ∀ x, finishNode.eval s x = if x = 5 then s 5 + s 4 else if x = 3 then p + 1 else
      if x = p then s 5 else s x := by
    intro x
    simp [finishNode, block, eval, dest, res, bump, Function.update_apply, h, hne]
    split_ifs <;> omega
  refine ⟨?_, ?_, fun x h₁ h₂ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv, h₁, h₂]

section Node

open BottomUpTreeAutomaton

variable {L : FirstOrder.Language.{0, v}} [Finite (Symbol L)] {k m : ℕ}

/-- The state of the loop over the words of the term. The words from address `a` on are read, and
the stack, which starts at register `D`, holds the first registers of sets of states: for each term
in `l`, the set of the root states of the automaton `A` on this term. -/
private structure StackInv (A : BottomUpTreeAutomaton L (Fin m)) (u : ℕ → ℕ) (T₀ D F R N : ℕ)
    (s : ℕ → ℕ) (a : ℕ) (l : List (L.Term Empty)) : Prop where
  input : s 0 = u 0
  unread : s 1 = a
  count : s 2 = a - T₀
  top : s 3 = D + l.length
  states : s 4 = m
  rule : s 6 = R
  rules : s 7 = N
  free : F ≤ s 5
  room : l.length + a ≤ D
  frame : ∀ x, 16 < x → x < D → s x = u x
  zero : ∀ x, s 5 ≤ x → s x = 0
  sets : ∀ i (hi : i < l.length), F ≤ s (D + l.length - 1 - i) ∧
    s (D + l.length - 1 - i) + m ≤ s 5 ∧
      ∀ q : Fin m, s (s (D + l.length - 1 - i) + q) ≠ 0 ↔ q ∈ A.rootStates l[i]

/-- One round of the loop over the words of the term. -/
private theorem spec_evalNode (e : Symbol L ≃ Fin k) (finals : List (Fin m))
    (rules : List (TransitionRule L (Fin m))) {u : ℕ → ℕ} {T₀ D F R W : ℕ}
    (hR : 16 < R) (hT₀ : R + ruleOffset rules rules.length ≤ T₀) (hF : D + (D - T₀) ≤ F)
    (hu : ∀ j < rules.length, ∀ i < ruleWord e rules j 1 + 3,
      u (R + ruleOffset rules j + i) = ruleWord e rules j i)
    (hW : ∀ j < rules.length, ruleWord e rules j 1 ≤ W) {s : ℕ → ℕ} {a n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term Empty) (l : List (L.Term Empty)) (ha : T₀ ≤ a)
    (hf : u a = e ⟨n, f⟩) (hn : u (a + 1) = n)
    (I : StackInv (ofRules finals rules) u T₀ D F R rules.length s (a + 2) (List.ofFn ts ++ l)) :
    Spec evalNode s ((41 + 22 * W) * rules.length + 40) fun t ↦
      StackInv (ofRules finals rules) u T₀ D F R rules.length t a (.func f ts :: l) := by
  have hlen : (List.ofFn ts ++ l).length = n + l.length := by simp
  have hroom := I.room
  have hfree := I.free
  have htop := I.top
  rw [hlen] at hroom htop
  obtain ⟨e₁, e₂, e₈, e₁₀, e₁₁, e₁₂, e'⟩ := eval_initNode I.unread (by omega)
  have hsize : initNode.size = 17 := rfl
  have hsize' : finishNode.size = 11 := rfl
  refine Spec.mono (b := initNode.size + ((41 + 22 * W) * rules.length + 2 + finishNode.size)) ?_
    (by omega) fun _ h ↦ h
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t = initNode.eval s) rfl).seq ?_
  rintro _ rfl
  generalize initNode.eval s = t at *
  have ht : ∀ x, 16 < x → t x = s x := fun x hx ↦ e' x (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hsub : ∀ i < n, D + (List.ofFn ts ++ l).length - 1 - i = D + n + l.length - 1 - i :=
    fun i _ ↦ by omega
  have hsets : ∀ i (hi : i < n), F ≤ s (D + n + l.length - 1 - i) ∧
      s (D + n + l.length - 1 - i) + m ≤ s 5 ∧
      ∀ q : Fin m, s (s (D + n + l.length - 1 - i) + q) ≠ 0 ↔
        q ∈ (ofRules finals rules).rootStates (ts ⟨i, hi⟩) := fun i hi ↦ by
    have := I.sets i (by omega)
    rw [hsub i hi] at this
    simpa [hi] using this
  have hword : ∀ j < rules.length, R + ruleOffset rules j + ruleWord e rules j 1 + 3 ≤ T₀ :=
    fun j hj ↦ by
      have h₁ := ruleOffset_succ rules hj
      have h₂ := ruleOffset_mono rules (show j + 1 ≤ rules.length from hj)
      rw [ruleWord_one e rules hj]
      omega
  have hoff : ruleOffset rules 0 = 0 := by simp [ruleOffset]
  have hread : ∀ j < rules.length, ∀ i < ruleWord e rules j 1 + 3,
      t (R + ruleOffset rules j + i) = ruleWord e rules j i := fun j hj i hi ↦ by
    have := hword j hj
    rw [ht _ (by omega), I.frame _ (by omega) (by omega), hu j hj i hi]
  have hsame : ∀ j < rules.length, ruleWord e rules j 0 = e ⟨n, f⟩ → ruleWord e rules j 1 = n :=
    fun j hj h ↦ by
      rw [ruleWord_zero e rules hj] at h
      rw [ruleWord_one e rules hj]
      exact (Sigma.mk.inj_iff.mp (e.injective (Fin.ext h))).1
  have hstates : ∀ j < rules.length, ∀ i < ruleWord e rules j 1,
      ruleWord e rules j (3 + i) < m := fun j hj i hi ↦ by
    rw [ruleWord_one e rules hj] at hi
    rw [ruleWord_add_three e rules hj hi]
    exact Fin.isLt _
  refine (spec_tryRules (N := rules.length) (c := e ⟨n, f⟩) (p := D + n + l.length) (fr := s 5)
    (W := W) (ad := fun j ↦ R + ruleOffset rules j) (sy := (ruleWord e rules · 0))
    (n := (ruleWord e rules · 1)) (tg := (ruleWord e rules · 2))
    (ch := fun j i ↦ ruleWord e rules j (3 + i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hW ?_ ?_).seq ?_
  · rw [e' 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htop, add_assoc]
  · exact e' 5 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [e₁₀, I.frame _ (by omega) (by omega), hf]
  · rw [e₁₁, I.rule, hoff, add_zero]
  · rw [e₁₂, I.rules]
  · omega
  · intro j hj
    rw [ruleOffset_succ rules hj, ruleWord_one e rules hj]
    omega
  · omega
  · exact fun j hj ↦ hread j hj 0 (by omega)
  · exact fun j hj ↦ hread j hj 1 (by omega)
  · exact fun j hj ↦ hread j hj 2 (by omega)
  · intro j hj i hi
    rw [add_assoc, hread j hj (3 + i) (by omega)]
  · intro x hx
    rw [ht x (by omega), I.zero x hx]
  · intro j hj hsy i hi
    have hi' : i < n := hsame j hj hsy ▸ hi
    obtain ⟨h₁, h₂, -⟩ := hsets i hi'
    have := hstates j hj i hi
    rw [ht _ (by omega)]
    omega
  rintro t' ⟨g, gnew⟩
  have g' : ∀ x, 16 < x → x < s 5 → t' x = s x := fun x hx hx' ↦
    (g x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx').trans
      (ht x hx)
  have g'' : ∀ x, x < 9 → x ≠ 1 → x ≠ 2 → x ≠ 8 → t' x = s x := fun x hx h₁ h₂ h₈ ↦
    (g x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (e' x h₁ h₂ h₈ (by omega) (by omega) (by omega) (by omega))
  have t₁ : t' 1 = a := (g 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by omega)).trans e₁
  have t₂ : t' 2 = a - T₀ := by
    rw [g 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega), e₂,
      I.count]
    omega
  have t₈ : t' 8 = n := by
    rw [g 8 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega), e₈,
      I.frame _ (by omega) (by omega), hn]
  have t₃ : t' 3 = D + (n + l.length) := (g'' 3 (by simp) (by simp) (by simp) (by simp)).trans htop
  obtain ⟨f₃, f₅, f'⟩ := eval_finishNode (s := t') (p := D + l.length) (by omega) (by omega)
  rw [g'' 5 (by simp) (by simp) (by simp) (by simp), g'' 4 (by simp) (by simp) (by simp) (by simp),
    I.states] at f₅
  rw [g'' 5 (by simp) (by simp) (by simp) (by simp)] at f'
  refine Spec.of_loopFree rfl ?_
  generalize finishNode.eval t' = w at *
  have w' : ∀ x, 16 < x → x < s 5 → x ≠ D + l.length → w x = s x := fun x hx hx' hx'' ↦ by
    rw [f' x (by omega) (by omega), ite_eq_right hx'', g' x hx hx']
  have wnew : ∀ q : Fin m, w (s 5 + q) ≠ 0 ↔
      q ∈ (ofRules finals rules).rootStates (.func f ts) := by
    intro q
    rw [f' _ (by omega) (by omega), ite_eq_right (by omega), gnew, mem_rootStates_func]
    have hrule : ∀ j (hj : j < rules.length),
        ((ruleWord e rules j 0 = e ⟨n, f⟩ ∧ ∀ i < ruleWord e rules j 1,
          t (t (D + n + l.length - 1 - i) + ruleWord e rules j (3 + i)) ≠ 0) ∧
            ruleWord e rules j 2 = q) ↔ ∃ qs, rules[j] = ⟨n, f, qs, q⟩ ∧
              ∀ i, qs i ∈ (ofRules finals rules).rootStates (ts i) := by
      intro j hj
      refine Iff.trans ?_ (TransitionRule.eq_mk_iff e rules[j] f (fun i q ↦ ∀ hi : i < n,
        q ∈ (ofRules finals rules).rootStates (ts ⟨i, hi⟩)) q |>.trans
          (exists_congr fun qs ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
            ⟨fun h ↦ h i.isLt, fun h _ ↦ h⟩))
      refine and_congr ?_ (by rw [ruleWord_two e rules hj, Fin.val_inj])
      by_cases hsy : ruleWord e rules j 0 = e ⟨n, f⟩
      · have har := hsame j hj hsy
        rw [ruleWord_one e rules hj] at har ⊢
        refine and_congr (by rw [ruleWord_zero e rules hj, Fin.val_inj]) (forall₂_congr
          fun i hi ↦ ?_)
        obtain ⟨h₁, h₂, h₃⟩ := hsets i (har ▸ hi)
        rw [ht (D + n + l.length - 1 - i) (by omega), ruleWord_add_three e rules hj hi,
          ht _ (by omega), h₃]
        exact ⟨fun h _ ↦ h, fun h ↦ h _⟩
      · refine ⟨fun h ↦ absurd h.1 hsy, fun h ↦ absurd ?_ hsy⟩
        rw [ruleWord_zero e rules hj, h.1]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨qs, hr, hqs⟩ := (hrule j hj).mp h
      exact ⟨qs, show _ ∈ rules from hr ▸ List.getElem_mem hj, hqs⟩
    · rintro ⟨qs, hr, hqs⟩
      obtain ⟨j, hj, hr⟩ := List.getElem_of_mem (show (⟨n, f, qs, q⟩ : TransitionRule L (Fin m)) ∈
        rules from hr)
      exact ⟨j, hj, (hrule j hj).mpr ⟨qs, hr, hqs⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, fun x hx hx' ↦ ?_, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · rw [f' 0 (by simp) (by simp), ite_eq_right (by omega), g'' 0 (by simp) (by simp) (by simp)
      (by simp), I.input]
  · rw [f' 1 (by simp) (by simp), ite_eq_right (by omega), t₁]
  · rw [f' 2 (by simp) (by simp), ite_eq_right (by omega), t₂]
  · rw [f₃, List.length_cons, add_assoc]
  · rw [f' 4 (by simp) (by simp), ite_eq_right (by omega), g'' 4 (by simp) (by simp) (by simp)
      (by simp), I.states]
  · rw [f' 6 (by simp) (by simp), ite_eq_right (by omega), g'' 6 (by simp) (by simp) (by simp)
      (by simp), I.rule]
  · rw [f' 7 (by simp) (by simp), ite_eq_right (by omega), g'' 7 (by simp) (by simp) (by simp)
      (by simp), I.rules]
  · rw [List.length_cons]
    omega
  · rw [w' x hx (by omega) (by omega), I.frame x hx hx']
  · rw [f₅] at hx
    rw [f' x (by omega) (by omega), ite_eq_right (by omega)]
    obtain ⟨q, rfl⟩ : ∃ q, x = s 5 + q := ⟨x - s 5, by omega⟩
    by_contra h
    obtain ⟨j, hj, _, hq⟩ := (gnew q).mp h
    rw [ruleWord_two e rules hj] at hq
    have := rules[j].target.isLt
    omega
  · rcases i with _ | i
    · rw [show D + (FirstOrder.Language.Term.func f ts :: l).length - 1 - 0 =
          D + l.length by simp, f' _ (by omega) (by omega), ite_eq_left rfl, f₅]
      exact ⟨hfree, le_rfl, wnew⟩
    · have hi : i < l.length := by simpa using hi
      have hp : D + (FirstOrder.Language.Term.func f ts :: l).length - 1 - (i + 1) =
          D + l.length - 1 - i := by
        rw [List.length_cons]
        omega
      have hp' : D + (List.ofFn ts ++ l).length - 1 - (n + i) = D + l.length - 1 - i := by
        rw [hlen]
        omega
      obtain ⟨h₁, h₂, h₃⟩ := I.sets (n + i) (by omega)
      rw [hp'] at h₁ h₂ h₃
      rw [hp, w' _ (by omega) (by omega) (by omega), f₅]
      refine ⟨h₁, by omega, fun q ↦ ?_⟩
      rw [w' _ (by omega) (by omega) (by omega), h₃]
      simp

end Node

private theorem eval_skipRule {s : ℕ → ℕ} (h : 16 < s 1) :
    skipRule.eval s 1 = s 1 + s (s 1 + 1) + 3 ∧ skipRule.eval s 2 = s 2 - 1 ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 8 → skipRule.eval s x = s x := by
  have hne : ∀ c ≤ 16, ¬ s 1 = c := by omega
  have hv : ∀ x, skipRule.eval s x = if x = 2 then s 2 - 1 else
      if x = 1 then s 1 + s (s 1 + 1) + 3 else if x = 8 then s 1 + 1 else s x := by
    intro x
    simp [skipRule, block, eval, dest, res, bump, Function.update_apply, hne]
  refine ⟨?_, ?_, fun x h₁ h₂ h₃ ↦ ?_⟩
  · simp [hv]
  · simp [hv]
  · simp [hv, h₁, h₂, h₃]

/-- The loop that goes over all rules to the first word of the term. -/
private theorem spec_skipRules {s : ℕ → ℕ} {N : ℕ} {ad n : ℕ → ℕ} (h₁ : s 1 = ad 0) (h₂ : s 2 = N)
    (hstart : ∀ j < N, 16 < ad j) (hnext : ∀ j < N, ad (j + 1) = ad j + n j + 3)
    (hn : ∀ j < N, s (ad j + 1) = n j) :
    Spec (.loop (.dir 2) skipRule) s ((skipRule.size + 3) * N + 2) fun t ↦
      t 1 = ad N ∧ ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 8 → t x = s x := by
  refine (Spec.loop (fun k t ↦ ∃ i ≤ N, k = N - i ∧ t 1 = ad i ∧ t 2 = N - i ∧
    ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 8 → t x = s x) ?_
    ⟨0, Nat.zero_le _, rfl, h₁, h₂, fun _ _ _ _ ↦ rfl⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₁, t₂, ht⟩ hne
    have hne : t 2 ≠ 0 := hne
    have := hstart i (by omega)
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₁, e₂, e⟩ := eval_skipRule (s := t) (by omega)
    refine ⟨N - (i + 1), by omega, i + 1, by omega, rfl, ?_, by omega, fun x h₁ h₂ h₃ ↦
      (e x h₁ h₂ h₃).trans (ht x h₁ h₂ h₃)⟩
    rw [e₁, t₁, ht _ (by omega) (by omega) (by omega), hn i (by omega), hnext i (by omega)]
  · rintro t ⟨_, _, ⟨i, hi, _, t₁, t₂, ht⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = N := by omega
    exact ⟨t₁, ht⟩

private theorem eval_checkFinal {s : ℕ → ℕ} (h : 16 < s 13 + s (s 1)) :
    checkFinal.eval s 1 = s 1 + 1 ∧ checkFinal.eval s 2 = s 2 - 1 ∧
      checkFinal.eval s 13 = s 13 ∧
      checkFinal.eval s 15 = (if s (s 13 + s (s 1)) = 0 then s 15 else 1) ∧
      ∀ x, 16 < x → checkFinal.eval s x = s x := by
  have hne : ∀ b ≤ 16, ¬ s 13 + s (s 1) = b := by omega
  have hv : ∀ x, checkFinal.eval s x = if x = 2 then s 2 - 1 else if x = 1 then s 1 + 1 else
      if s (s 13 + s (s 1)) = 0 then if x = 10 then s 13 + s (s 1) else s x
      else if x = 15 then 1 else if x = 10 then s 13 + s (s 1) else s x := by
    intro x
    by_cases h₀ : s (s 13 + s (s 1)) = 0 <;>
      simp [checkFinal, block, eval, dest, res, bump, Function.update_apply, hne, h₀]
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 4 by_cases h₀ : s (s 13 + s (s 1)) = 0 <;> simp [hv, h₀]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  by_cases h₀ : s (s 13 + s (s 1)) = 0 <;> simp [hv, this, h₀]

/-- The last loop checks whether some listed final state is in the set of the root states. -/
private theorem spec_checkFinals {s : ℕ → ℕ} {F M r : ℕ} {fs : ℕ → ℕ} (hr : 16 < r)
    (hF : 16 < F) (hfs : ∀ i < M, s (F + i) = fs i) (h₁ : s 1 = F) (h₂ : s 2 = M)
    (h₁₃ : s 13 = r) (h₁₅ : s 15 = 0) :
    Spec (.loop (.dir 2) checkFinal) s ((checkFinal.size + 3) * M + 2) fun t ↦
      (∃ i < M, s (r + fs i) ≠ 0) ∧ t 15 = 1 ∨ ¬ (∃ i < M, s (r + fs i) ≠ 0) ∧ t 15 = 0 := by
  refine (Spec.loop (fun k t ↦ ∃ i ≤ M, k = M - i ∧ t 1 = F + i ∧ t 2 = M - i ∧ t 13 = r ∧
    (∀ x, 16 < x → t x = s x) ∧ ((∃ j < i, s (r + fs j) ≠ 0) ∧ t 15 = 1 ∨
        ¬ (∃ j < i, s (r + fs j) ≠ 0) ∧ t 15 = 0)) ?_
    ⟨0, Nat.zero_le _, rfl, h₁, h₂, h₁₃, fun _ _ ↦ rfl,
      Or.inr ⟨fun ⟨j, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _), h₁₅⟩⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, t₁, t₂, t₁₃, ht, hans⟩ hne
    have hne : t 2 ≠ 0 := hne
    have hi' : i < M := by omega
    have hval : t (t 1) = fs i := by rw [t₁, ht _ (by omega), hfs i hi']
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₁, e₂, e₁₃, e₁₅, e⟩ := eval_checkFinal (s := t) (by omega)
    generalize checkFinal.eval t = t' at *
    rw [hval, t₁₃, ht _ (by omega)] at e₁₅
    have harith : M - (i + 1) < M - i ∧ i + 1 ≤ M ∧ t' 1 = F + (i + 1) ∧ t' 2 = M - (i + 1) := by
      clear hans
      omega
    refine ⟨M - (i + 1), harith.1, i + 1, harith.2.1, rfl, harith.2.2.1, harith.2.2.2,
      e₁₃.trans t₁₃, fun x hx ↦ (e x hx).trans (ht x hx), ?_⟩
    by_cases h₀ : s (r + fs i) = 0
    · rw [ite_eq_left h₀] at e₁₅
      have hiff : (∃ j < i + 1, s (r + fs j) ≠ 0) ↔ ∃ j < i, s (r + fs j) ≠ 0 :=
        ⟨fun ⟨j, hj, h⟩ ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact ⟨j, hj, h⟩
          · exact absurd h₀ h, fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩⟩
      rw [hiff, e₁₅]
      exact hans
    · rw [ite_eq_right h₀] at e₁₅
      exact Or.inl ⟨⟨i, by omega, h₀⟩, e₁₅⟩
  · rintro t ⟨_, _, ⟨i, hi, _, _, t₂, _, _, hans⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = M := by
      clear hans
      omega
    exact hans

private theorem eval_initRules {s : ℕ → ℕ} {B M N m : ℕ} (h₀ : s 0 = B) (hB : 16 < B)
    (hm : s (B + 1) = m) (hM : s (B + 2) = M) (hN : s (B + 3 + M) = N) :
    initRules.eval s 0 = B ∧ initRules.eval s 1 = B + 4 + M ∧ initRules.eval s 2 = N ∧
      initRules.eval s 4 = m ∧ initRules.eval s 6 = B + 4 + M ∧ initRules.eval s 7 = N ∧
      ∀ x, 16 < x → initRules.eval s x = s x := by
  have hne : ∀ b ≤ 16, ¬ B = b := by omega
  have hN' : s (B + 2 + M + 1) = N := by rw [← hN]; congr 1; omega
  have hne' : ∀ b ≤ 16, ¬ B + 2 + M + 1 = b := by omega
  have hv : ∀ x, initRules.eval s x = if x = 2 then N else if x = 6 then B + 4 + M else
      if x = 1 then B + 4 + M else if x = 7 then N else if x = 4 then m else s x := by
    intro x
    simp [initRules, block, eval, dest, res, bump, Function.update_apply, h₀, hne, hm, hM, hN',
      hne']
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [hv, h₀]
  iterate 5 simp [hv]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  simp [hv, this]

private theorem eval_initTerm (s : ℕ → ℕ) :
    initTerm.eval s 1 = s 0 + s 0 - 17 ∧ initTerm.eval s 2 = s 0 + s 0 - 17 - s 1 ∧
      initTerm.eval s 3 = s 0 + s 0 - 17 ∧ initTerm.eval s 5 = s 0 + s 0 + s 0 - 34 ∧
      ∀ x, x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 5 → initTerm.eval s x = s x := by
  have hv : ∀ x, initTerm.eval s x = if x = 5 then s 0 + s 0 + s 0 - 34 else
      if x = 1 then s 0 + s 0 - 17 else if x = 2 then s 0 + s 0 - 17 - s 1 else
        if x = 3 then s 0 + s 0 - 17 else s x := by
    intro x
    simp [initTerm, block, eval, dest, res, bump, Function.update_apply]
  refine ⟨?_, ?_, ?_, ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
  iterate 4 simp [hv]
  simp [hv, h₁, h₂, h₃, h₄]

end MembershipTime

open FirstOrder

namespace BottomUpTreeAutomaton

/-- **Membership for tree automata in polynomial time.** There are a program of the random-access
machine `Cslib.Decidability.ramExecN` and a constant `C` with the following property. For every
finite ranked alphabet with `k` symbols, numbered by `e`, every bottom-up finite tree automaton
over it with states `0, …, m - 1`, given by a list of final states and a list of transition rules,
and every ground term `t` over the alphabet, the program decides whether the automaton accepts `t`:
started on the words of the automaton followed by the words of `t`, `w` words in all, it halts
within `C * (w + 1) ^ 3` steps with `1` in the accumulator if `t` is in the language of the
automaton and with `0` if it is not. The automaton need not be deterministic. The machine has
unit-cost instructions, direct and indirect addressing, addition and truncated subtraction, and
natural numbers in its registers. The program and the constant depend neither on the alphabet nor
on the automaton nor on the term. By `Cslib.Automata.length_automatonWords` and
`Cslib.Automata.length_termWords`, the number of words is `4` plus the number of listed final states
plus `n + 3` for each listed rule with an `n`-ary symbol plus twice the number of positions of `t`.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.7.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). The machine, the input words and
the exponent are chosen here. -/
theorem exists_ramAnswersWithin_mem_language :
    ∃ (prog : List RAMInstr) (C : ℕ), ∀ (L : Language.{0, v}) [Finite (Symbol L)] (k m : ℕ)
      (e : Symbol L ≃ Fin k) (finals : List (Fin m)) (rules : List (TransitionRule L (Fin m)))
      (t : L.Term Empty),
      RAMAnswersWithin prog (automatonWords e finals rules ++ termWords e t)
        (t ∈ (ofRules finals rules).language)
        (C * ((automatonWords e finals rules ++ termWords e t).length + 1) ^ 3) := by
  refine ⟨(seq (relocate 16) MembershipTime.decideMembership).compile 0 ++ [.load (.dir 15)],
    1000, ?_⟩
  intro L _ k m e finals rules t
  obtain ⟨w, hw⟩ : ∃ w, w = automatonWords e finals rules ++ termWords e t := ⟨_, rfl⟩
  have hlen : w.length = 4 + finals.length + ruleOffset rules rules.length +
      (termWords e t).length := by rw [hw, List.length_append, length_automatonWords]
  obtain ⟨hw₁, hw₂, hw₃, hw₄, hw₅, hw₆⟩ :=
    getD_automatonWords_append e finals rules (termWords e t)
  rw [← hw] at hw₁ hw₂ hw₃ hw₄ hw₅ hw₆ ⊢
  have hN := le_ruleOffset rules le_rfl
  have hW : ∀ j < rules.length, ruleWord e rules j 1 ≤ w.length := fun j hj ↦ by
    have h₁ := ruleOffset_succ rules hj
    have h₂ := ruleOffset_mono rules (show j + 1 ≤ rules.length from hj)
    rw [ruleWord_one e rules hj]
    omega
  suffices h : Spec (seq (relocate 16) MembershipTime.decideMembership)
      (ramInit (w.length :: w)).regs
      (14 * w.length + 5 * 16 + 13 + (MembershipTime.initRules.size +
        ((MembershipTime.skipRule.size + 3) * rules.length + 2 + (MembershipTime.initTerm.size +
          (((41 + 22 * w.length) * rules.length + 40 + 0 + 3) * (termWords e t).length + 2 +
            (initFinals.size +
              ((MembershipTime.checkFinal.size + 3) * finals.length + 2)))))))
      fun s ↦ t ∈ (ofRules finals rules).language ∧ s 15 = 1 ∨
          ¬ t ∈ (ofRules finals rules).language ∧ s 15 = 0 by
    obtain ⟨n, hn, h⟩ := h.ramAnswersWithin
    refine ⟨n, hn.trans ?_, h⟩
    have h₁ : MembershipTime.initRules.size = 23 := rfl
    have h₂ : MembershipTime.skipRule.size = 10 := rfl
    have h₃ : MembershipTime.initTerm.size = 14 := rfl
    have h₄ : initFinals.size = 15 := rfl
    have h₅ : MembershipTime.checkFinal.size = 14 := rfl
    rw [h₁, h₂, h₃, h₄, h₅]
    generalize w.length = W at *
    generalize ruleOffset rules rules.length = N' at *
    have h₆ : ((41 + 22 * W) * rules.length + 40 + 0 + 3) * (termWords e t).length ≤
        ((41 + 22 * W) * W + 40 + 0 + 3) * W := by
      have : rules.length ≤ W := by omega
      have : (termWords e t).length ≤ W := by omega
      gcongr
    have h₇ : ((41 + 22 * W) * W + 40 + 0 + 3) * W = 22 * W ^ 3 + 41 * W ^ 2 + 43 * W := by ring
    have h₈ : (W + 1) ^ 3 = W ^ 3 + 3 * W ^ 2 + 3 * W + 1 := by ring
    rw [h₈]
    omega
  refine (spec_relocate (by omega) w).seq ?_
  rintro u ⟨h₀, hu⟩
  generalize hB : w.length + 16 + 1 = B at *
  -- The addresses of the first rule, the term, the stack and the free registers.
  obtain ⟨R, hR⟩ : ∃ R, R = B + 4 + finals.length := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = R + ruleOffset rules rules.length := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = T₀ + (termWords e t).length := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = D + w.length := ⟨_, rfl⟩
  have hoff : ruleOffset rules 0 = 0 := by simp [ruleOffset]
  have hrules : ∀ j < rules.length, ∀ i < ruleWord e rules j 1 + 3,
      u (R + ruleOffset rules j + i) = ruleWord e rules j i := fun j hj i hi ↦ by
    rw [ruleWord_one e rules hj] at hi
    rw [show R + ruleOffset rules j + i = B + (4 + finals.length + ruleOffset rules j + i) by omega,
      hu, hw₅ j hj i hi]
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t = MembershipTime.initRules.eval u) rfl).seq ?_
  rintro _ rfl
  obtain ⟨a₀, a₁, a₂, a₄, a₆, a₇, a⟩ := MembershipTime.eval_initRules (s := u) h₀ (by omega)
    ((hu 1).trans hw₁) ((hu 2).trans hw₂) (by rw [add_assoc, hu, hw₄])
  generalize MembershipTime.initRules.eval u = s₁ at *
  refine (MembershipTime.spec_skipRules (ad := fun j ↦ R + ruleOffset rules j)
    (n := (ruleWord e rules · 1)) (by rw [a₁, hoff, hR, add_zero]) a₂ (fun j _ ↦ by omega)
    (fun j hj ↦ by rw [ruleOffset_succ rules hj, ruleWord_one e rules hj]; omega)
    (fun j hj ↦ by rw [a _ (by omega), hrules j hj 1 (by omega)])).seq ?_
  rintro s₂ ⟨b₁, b⟩
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t = MembershipTime.initTerm.eval s₂) rfl).seq ?_
  rintro _ rfl
  obtain ⟨c₁, c₂, c₃, c₅, c⟩ := MembershipTime.eval_initTerm s₂
  generalize MembershipTime.initTerm.eval s₂ = s₃ at *
  have b₀ : s₂ 0 = B := (b 0 (by simp) (by simp) (by simp)).trans a₀
  rw [b₀] at c₁ c₂ c₃ c₅
  have hs₃ : ∀ x, 16 < x → s₃ x = u x := fun x hx ↦ by
    rw [c x (by omega) (by omega) (by omega) (by omega), b x (by omega) (by omega) (by omega),
      a x hx]
  have hzero : ∀ x, D ≤ x → u x = 0 := fun x hx ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, x = B + i := ⟨x - B, by omega⟩
    rw [hu, List.getD_eq_default _ _ (by omega)]
  have I : MembershipTime.StackInv (ofRules finals rules) u T₀ D F R rules.length s₃
      (T₀ + (termWords e t).length) [] := by
    refine ⟨?_, by omega, by omega, by simp; omega, ?_, ?_, ?_, by omega, by simp; omega,
      fun x hx _ ↦ hs₃ x hx, fun x hx ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · rw [c 0 (by simp) (by simp) (by simp) (by simp), b₀, h₀]
    · rw [c 4 (by simp) (by simp) (by simp) (by simp), b 4 (by simp) (by simp) (by simp), a₄]
    · rw [c 6 (by simp) (by simp) (by simp) (by simp), b 6 (by simp) (by simp) (by simp), a₆, hR]
    · rw [c 7 (by simp) (by simp) (by simp) (by simp), b 7 (by simp) (by simp) (by simp), a₇]
    · rw [hs₃ x (by omega), hzero x (by omega)]
  refine (spec_evalTerm (γ := (41 + 22 * w.length) * rules.length + 40) (β := 0) (u := u) e
    (fun _ _ _ I ↦ I.count) (fun s a n f ts l ha hf hn I ↦ ?_) t (fun i hi ↦ ?_) I).seq ?_
  · rw [zero_mul, add_zero]
    exact MembershipTime.spec_evalNode e finals rules (by omega) (by omega) (by omega) hrules hW f
      ts l ha hf hn I
  · rw [← hw₆ i, ← hu]
    congr 1
    omega
  rintro s₄ I₄
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t = initFinals.eval s₄) rfl).seq ?_
  rintro _ rfl
  obtain ⟨d₁, d₂, d₁₃, d₁₅, d⟩ := eval_initFinals (s := s₄) (B := B) (p := D)
    (I₄.input.trans h₀) (by omega) (by rw [I₄.top]; rfl) (by omega)
  generalize initFinals.eval s₄ = s₅ at *
  obtain ⟨g₁, g₂, g₃⟩ := I₄.sets 0 (by simp)
  simp only [List.length_cons, List.length_nil, zero_add, Nat.add_sub_cancel, Nat.sub_zero,
    List.getElem_cons_zero] at g₁ g₂ g₃
  refine (MembershipTime.spec_checkFinals (fs := fun i ↦ w.getD (3 + i) 0) (by omega) (by omega)
    (fun i hi ↦ ?_) d₁ ?_ d₁₃ d₁₅).mono le_rfl fun s hs ↦ ?_
  · rw [d _ (by omega), I₄.frame _ (by omega) (by omega), add_assoc, hu]
  · rw [d₂, I₄.frame _ (by omega) (by omega), hu, hw₂]
  · have hiff : (∃ i < finals.length, s₅ (s₄ D + w.getD (3 + i) 0) ≠ 0) ↔
        t ∈ (ofRules finals rules).language := by
      rw [mem_language_iff_exists_mem_rootStates]
      constructor
      · rintro ⟨i, hi, h⟩
        rw [hw₃ i hi, d _ (by omega), g₃] at h
        exact ⟨finals[i], List.getElem_mem hi, h⟩
      · rintro ⟨q, hq, h⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show q ∈ finals from hq)
        refine ⟨i, hi, ?_⟩
        rw [hw₃ i hi, d _ (by omega), g₃]
        exact h
    rwa [hiff] at hs

end BottomUpTreeAutomaton

end Cslib.Automata
