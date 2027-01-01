/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.GetD

/-!
# Bottom-up finite tree automata and ground terms as input words

An algorithm receives a bottom-up finite tree automaton as the list of its final states and the
list of its transition rules, and a ground term in prefix notation. This file fixes both as lists
of natural numbers, for a numbering of the symbols of the ranked alphabet and states
`0, …, m - 1`.

## Main definitions

* `TransitionRule`: a transition rule `f(q₁, …, qₙ) → q`.
* `BottomUpTreeAutomaton.ofRules`: the automaton with given lists of final states and rules.
* `automatonWords`, `termWords`: the words of an automaton given by lists and of a ground term.

## Main results

* `BottomUpTreeAutomaton.exists_ofRules_eq`: every bottom-up finite tree automaton is given by
  such lists.
* `length_automatonWords`: the number of words of an automaton given by lists.
* `length_termWords`: a ground term has two words for each of its positions.
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

universe v

/-- **Transition rule of a tree automaton.** A rule `f(q₁, …, qₙ) → q` over the function symbols
of a first-order language and a type of states: a symbol `f` with its arity `n`, the ordered tuple
of its child states and its target state. For a nullary symbol the tuple is empty. -/
structure TransitionRule (L : Language) (Q : Type*) where
  /-- The number of arguments of the symbol. -/
  arity : ℕ
  /-- The symbol of the rule. -/
  symbol : L.Functions arity
  /-- The child states, in the order of the arguments. -/
  source : Fin arity → Q
  /-- The state that the rule leads to. -/
  target : Q

namespace BottomUpTreeAutomaton

variable {L : Language} {Q : Type*} [Finite (Symbol L)] [Finite Q]

/-- **Automaton given by lists.** Over a finite ranked alphabet and a finite type of states, the
bottom-up finite tree automaton whose final states are the entries of `finals` and whose
transitions are exactly the entries of `rules`. Repeated entries change nothing. -/
def ofRules (finals : List Q) (rules : List (TransitionRule L Q)) : BottomUpTreeAutomaton L Q where
  final := {q | q ∈ finals}
  step f qs q := ⟨_, f, qs, q⟩ ∈ rules

/-- **Every bottom-up finite tree automaton is given by lists.** Over a finite ranked alphabet and
a finite type of states, every automaton arises from a list of final states and a list of
transition rules. -/
theorem exists_ofRules_eq (A : BottomUpTreeAutomaton L Q) :
    ∃ (finals : List Q) (rules : List (TransitionRule L Q)), ofRules finals rules = A := by
  have hfin : Finite (TransitionRule L Q) := by
    refine Finite.of_surjective
      (fun p : Σ f : Symbol L, (Fin f.1 → Q) × Q ↦ (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ :
        TransitionRule L Q)) ?_
    rintro ⟨n, f, qs, q⟩
    exact ⟨⟨⟨n, f⟩, qs, q⟩, rfl⟩
  have hfinals := Set.toFinite A.final
  have hrules := Set.toFinite {r : TransitionRule L Q | A.step r.symbol r.source r.target}
  refine ⟨hfinals.toFinset.toList, hrules.toFinset.toList, ?_⟩
  obtain ⟨final, step⟩ := A
  simp [ofRules]

end BottomUpTreeAutomaton

variable {L : Language.{0, v}} {k m : ℕ}

/-- **Words of a transition rule.** For a numbering `e` of the symbols, the words of a rule
`f(q₁, …, qₙ) → q` between states `0, …, m - 1`: the number of `f`, the arity `n`, the target `q`,
and then `q₁, …, qₙ`. -/
def TransitionRule.words (e : Symbol L ≃ Fin k) (r : TransitionRule L (Fin m)) : List ℕ :=
  [(e ⟨r.arity, r.symbol⟩).val, r.arity, r.target.val] ++ List.ofFn fun i ↦ (r.source i).val

/-- **Words of a tree automaton given by lists.** For a numbering `e` of the `k` symbols of the
ranked alphabet and states `0, …, m - 1`: the numbers `k` and `m`, the number of listed final
states and these states, and the number of listed rules and the words of each rule in turn. -/
def automatonWords (e : Symbol L ≃ Fin k) (finals : List (Fin m))
    (rules : List (TransitionRule L (Fin m))) : List ℕ :=
  [k, m, finals.length] ++ finals.map Fin.val ++ [rules.length] ++ rules.flatMap (·.words e)

/-- **Rules with a given symbol.** Let `e` number the symbols, let `P` be a relation between numbers
and states, and let `f` be an `n`-ary symbol. A transition rule has the symbol `f`, a child state
number `i` in relation `P i` for every argument number `i`, and the target `q`, exactly when it is
`f(qs) → q` for some tuple `qs` of states with `P i (qs i)` for every `i`. -/
theorem TransitionRule.eq_mk_iff (e : Symbol L ≃ Fin k) (r : TransitionRule L (Fin m)) {n : ℕ}
    (f : L.Functions n) (P : ℕ → Fin m → Prop) (q : Fin m) :
    ((e ⟨r.arity, r.symbol⟩ = e ⟨n, f⟩ ∧ ∀ i (hi : i < r.arity), P i (r.source ⟨i, hi⟩)) ∧
      r.target = q) ↔ ∃ qs, r = ⟨n, f, qs, q⟩ ∧ ∀ i : Fin n, P i (qs i) := by
  obtain ⟨n', f', src, q'⟩ := r
  constructor
  · rintro ⟨⟨h, hP⟩, rfl⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (e.injective h)
    obtain rfl := eq_of_heq h
    exact ⟨src, rfl, fun i ↦ hP i i.isLt⟩
  · rintro ⟨qs, h, hP⟩
    cases h
    exact ⟨⟨rfl, fun i hi ↦ hP ⟨i, hi⟩⟩, rfl⟩

/-- **Offset of a rule.** The number of words of the first `j` rules in a list of transition
rules: each rule has three words more than its arity. -/
def ruleOffset (rules : List (TransitionRule L (Fin m))) (j : ℕ) : ℕ :=
  ((rules.take j).map fun r ↦ r.arity + 3).sum

/-- **Offset of the next rule.** In a list of transition rules with more than `j` entries, the
offset of `j + 1` is `n + 3` more than that of `j`, where `n` is the arity of rule `j`. If rule `j`
is the last one, the offset of `j + 1` is the number of words of all rules. -/
theorem ruleOffset_succ (rules : List (TransitionRule L (Fin m))) {j : ℕ} (hj : j < rules.length) :
    ruleOffset rules (j + 1) = ruleOffset rules j + rules[j].arity + 3 := by
  rw [ruleOffset, List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append]
  simp [ruleOffset, add_assoc]

/-- **Offsets increase.** In a list of transition rules, the words of an earlier rule start no later
than those of a later one. -/
theorem ruleOffset_mono (rules : List (TransitionRule L (Fin m))) :
    Monotone (ruleOffset rules) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  simp only [ruleOffset, List.take_add_one, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- **Rules have words.** In a list of transition rules, the first `j` rules have at least `j`
words, for every `j` up to the length of the list. This is Mathlib's `List.length_le_sum_of_one_le`
for the numbers of words of these rules. -/
theorem le_ruleOffset (rules : List (TransitionRule L (Fin m))) {j : ℕ} (hj : j ≤ rules.length) :
    j ≤ ruleOffset rules j := by
  have h := List.length_le_sum_of_one_le ((rules.take j).map fun r ↦ r.arity + 3) fun i hi ↦ by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hi
    omega
  rwa [List.length_map, List.length_take, min_eq_left hj] at h

/-- **Number of words of a rule.** For every numbering of the symbols, a transition rule has three
words more than its arity. -/
@[simp] theorem TransitionRule.length_words (e : Symbol L ≃ Fin k)
    (r : TransitionRule L (Fin m)) : (r.words e).length = r.arity + 3 := by
  simp [words]

/-- **Word of a listed rule.** For a numbering `e` of the symbols, the word number `i`, from `0` on,
of rule `j` in a list of transition rules, and `0` if there is no such rule or word. -/
def ruleWord (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m))) (j i : ℕ) : ℕ :=
  (rules[j]?.elim [] (·.words e)).getD i 0

/-- **The symbol of a listed rule.** For a numbering `e` of the symbols and a number `j` less than
the length of a list of transition rules, word `0` of rule `j` is the number of its symbol. -/
theorem ruleWord_zero (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m))) {j : ℕ}
    (hj : j < rules.length) : ruleWord e rules j 0 = e ⟨rules[j].arity, rules[j].symbol⟩ := by
  simp [ruleWord, hj, TransitionRule.words]

/-- **The arity of a listed rule.** For a numbering `e` of the symbols and a number `j` less than
the length of a list of transition rules, word `1` of rule `j` is its arity. -/
theorem ruleWord_one (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m))) {j : ℕ}
    (hj : j < rules.length) : ruleWord e rules j 1 = rules[j].arity := by
  simp [ruleWord, hj, TransitionRule.words]

/-- **The target of a listed rule.** For a numbering `e` of the symbols and a number `j` less than
the length of a list of transition rules, word `2` of rule `j` is its target. -/
theorem ruleWord_two (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m))) {j : ℕ}
    (hj : j < rules.length) : ruleWord e rules j 2 = rules[j].target := by
  simp [ruleWord, hj, TransitionRule.words]

/-- **The child states of a listed rule.** For a numbering `e` of the symbols, a number `j` less
than the length of a list of transition rules, and a number `i` less than the arity of rule `j`,
word `3 + i` of rule `j` is its child state number `i`, counted from `0`. -/
theorem ruleWord_add_three (e : Symbol L ≃ Fin k) (rules : List (TransitionRule L (Fin m)))
    {j : ℕ} (hj : j < rules.length) {i : ℕ} (hi : i < rules[j].arity) :
    ruleWord e rules j (3 + i) = rules[j].source ⟨i, hi⟩ := by
  rw [ruleWord, List.getElem?_eq_getElem hj, Option.elim_some, TransitionRule.words,
    List.getD_append_right _ _ _ _ (by simp)]
  simp [hi]

private theorem getD_flatMap_words (e : Symbol L ≃ Fin k)
    (rules : List (TransitionRule L (Fin m))) (rest : List ℕ) :
    (∀ (j : ℕ) (hj : j < rules.length) (i : ℕ), i < rules[j].arity + 3 →
      (rules.flatMap (·.words e) ++ rest).getD (ruleOffset rules j + i) 0 =
        ruleWord e rules j i) ∧
    ∀ i, (rules.flatMap (·.words e) ++ rest).getD (ruleOffset rules rules.length + i) 0 =
      rest.getD i 0 := by
  induction rules with
  | nil => exact ⟨fun j hj ↦ absurd hj (by simp), fun i ↦ by simp [ruleOffset]⟩
  | cons r rules ih =>
    have hoff : ∀ j, ruleOffset (r :: rules) (j + 1) = (r.words e).length + ruleOffset rules j :=
      fun j ↦ by simp [ruleOffset]
    refine ⟨fun j hj i hi ↦ ?_, fun i ↦ ?_⟩
    · rcases j with _ | j
      · have hi : i < (r.words e).length := by simpa using hi
        simp only [List.flatMap_cons, List.append_assoc, ruleOffset, List.take_zero, List.map_nil,
          List.sum_nil, zero_add, ruleWord, List.getElem?_cons_zero, Option.elim_some]
        exact List.getD_append _ _ _ _ hi
      · rw [hoff, List.flatMap_cons, List.append_assoc, add_assoc,
          List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
        exact ih.1 j (by simpa using hj) i (by simpa using hi)
    · rw [List.length_cons, hoff, List.flatMap_cons, List.append_assoc, add_assoc,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact ih.2 i

/-- **Number of words of a tree automaton.** For every numbering of the symbols, an automaton given
by lists has four words, one for each listed final state, and those of the listed rules. -/
theorem length_automatonWords (e : Symbol L ≃ Fin k) (finals : List (Fin m))
    (rules : List (TransitionRule L (Fin m))) :
    (automatonWords e finals rules).length =
      4 + finals.length + ruleOffset rules rules.length := by
  have : (rules.flatMap (·.words e)).length = ruleOffset rules rules.length := by
    simp [List.length_flatMap, ruleOffset]
  simp only [automatonWords, List.length_append, this, List.length_map, List.length_cons,
    List.length_nil]
  omega

/-- **Reading the words of a tree automaton.** For a numbering of the symbols, an automaton given
by a list `finals` of final states and a list of rules, and further words `rest` after the words of
the automaton: word `1` is the number of states, word `2` is the number of listed final states, word
`3 + i` is final state `i` for `i` less than this number, the next word is the number of listed
rules, word `4 + finals.length + ruleOffset rules j + i` is word `i` of rule `j` for `j` less than
the number of rules and `i` less than the number of words of the rule, and the words of `rest`
follow. Words are numbered from `0`, and `0` is read after the last word. -/
theorem getD_automatonWords_append (e : Symbol L ≃ Fin k) (finals : List (Fin m))
    (rules : List (TransitionRule L (Fin m))) (rest : List ℕ) :
    (automatonWords e finals rules ++ rest).getD 1 0 = m ∧
    (automatonWords e finals rules ++ rest).getD 2 0 = finals.length ∧
    (∀ (i : ℕ) (hi : i < finals.length),
      (automatonWords e finals rules ++ rest).getD (3 + i) 0 = finals[i]) ∧
    (automatonWords e finals rules ++ rest).getD (3 + finals.length) 0 = rules.length ∧
    (∀ (j : ℕ) (hj : j < rules.length) (i : ℕ), i < rules[j].arity + 3 →
      (automatonWords e finals rules ++ rest).getD
        (4 + finals.length + ruleOffset rules j + i) 0 = ruleWord e rules j i) ∧
    ∀ i, (automatonWords e finals rules ++ rest).getD
      (4 + finals.length + ruleOffset rules rules.length + i) 0 = rest.getD i 0 := by
  have h₃ : ∀ i, (automatonWords e finals rules ++ rest).getD (3 + i) 0 =
      (finals.map Fin.val ++ ([rules.length] ++
        (rules.flatMap (·.words e) ++ rest))).getD i 0 := by
    intro i
    simp only [automatonWords, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have h₄ : ∀ i, (automatonWords e finals rules ++ rest).getD (4 + finals.length + i) 0 =
      (rules.flatMap (·.words e) ++ rest).getD i 0 := by
    intro i
    rw [show 4 + finals.length + i = 3 + (finals.length + (1 + i)) by omega, h₃,
      List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp
  refine ⟨rfl, rfl, fun i hi ↦ ?_, ?_, fun j hj i hi ↦ ?_, fun i ↦ ?_⟩
  · rw [h₃, List.getD_append _ _ _ _ (by simpa using hi)]
    simp [hi]
  · rw [h₃, List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [add_assoc, h₄]
    exact (getD_flatMap_words e rules rest).1 j hj i hi
  · rw [add_assoc, h₄]
    exact (getD_flatMap_words e rules rest).2 i

/-- **Words of a ground term.** For a numbering `e` of the symbols, the ground term in prefix
notation, where each occurrence of a symbol is written as its number followed by its arity: the
words of `f(t₁, …, tₙ)` are the number of `f`, the arity `n`, and then the words of
`t₁, …, tₙ` in this order. -/
def termWords (e : Symbol L ≃ Fin k) : L.Term Empty → List ℕ
  | .var x => nomatch x
  | @Language.Term.func _ _ n f ts =>
    [(e ⟨n, f⟩).val, n] ++ (List.ofFn fun i ↦ termWords e (ts i)).flatten

/-- The positions of an application are the root and the positions of each child. -/
private def positionEquiv {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Empty) :
    GroundTreePosition (.func f ts) ≃ Unit ⊕ Σ i, GroundTreePosition (ts i) where
  toFun
    | .root => .inl ()
    | .child i p => .inr ⟨i, p⟩
  invFun
    | .inl _ => .root
    | .inr ⟨i, p⟩ => .child i p
  left_inv p := by cases p <;> rfl
  right_inv o := by rcases o with ⟨⟩ | ⟨i, p⟩ <;> rfl

/-- **Finitely many positions.** A ground term has finitely many positions. -/
theorem finite_groundTreePosition (t : L.Term Empty) : Finite (GroundTreePosition t) := by
  induction t with
  | var x => exact x.elim
  | func f ts ih => exact Finite.of_equiv _ (positionEquiv f ts).symm

/-- **Length of the words of a ground term.** For every numbering of the symbols, the words of a
ground term are twice as many as its positions. -/
theorem length_termWords (e : Symbol L ≃ Fin k) (t : L.Term Empty) :
    (termWords e t).length = 2 * Nat.card (GroundTreePosition t) := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    have := fun i ↦ finite_groundTreePosition (ts i)
    rw [Nat.card_congr (positionEquiv f ts), Nat.card_sum, Nat.card_unique, Nat.card_sigma,
      mul_add, Finset.mul_sum]
    simp [termWords, ih, List.length_flatten, List.sum_ofFn, Function.comp_def]
    omega

end Cslib.Automata
