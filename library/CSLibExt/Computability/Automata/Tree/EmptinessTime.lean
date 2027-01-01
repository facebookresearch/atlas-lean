/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.RuleList
public import CSLibExt.Computability.Decidability.RAMStructured

import CSLibExt.Computability.Automata.Tree.Determinization
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Emptiness of a tree automaton in linear time

A bottom-up finite tree automaton accepts no ground term exactly when no final state belongs to the
least set of states that contains the target of every rule whose child states it contains. This
file proves that one program of the random-access machine `Cslib.Decidability.ramExecN` decides
this for every automaton, given by the lists of its final states and rules, in a number of steps
linear in the length of the input.

The program marks the states of the least set. A rule examines its child states one after the
other. If the next one is not marked, the rule waits in a list for this state, and it goes on when
the state is marked. A rule whose child states are all marked marks its target. Each round of the
main loop treats one rule in a bounded number of steps, and a rule with `n` child states is treated
in at most `2 * n + 1` rounds, so the main loop is linear in the total length of the rules.

## Main result

* `BottomUpTreeAutomaton.exists_ramAnswersWithin_language_eq_empty`: emptiness is decided in linear
  time.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008),
  Theorem 1.7.4 (emptiness), <https://inria.hal.science/hal-03367725> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open Cslib.Decidability
open Cslib.Decidability.RAMCmd

namespace EmptinessTime

/-! ## The program

Registers: `0` start of the input; `1` a pointer; `2` a counter; `3` the stack of rules; `4` the
rules to be moved to the stack; `5` start of the state table; `6`–`12` temporary values; `13` the
sum of registers `3` and `4`; `15` the answer. The state table has two registers for each state
`q`: register `D + 2q` is `1` once `q` is marked, and register `D + 2q + 1` points to the rules
that wait for `q`. The three kinds of rule lists are linked through the first word of each rule,
and the second word of a rule counts its child states that are still to be examined. -/

/-- Moves one rule from the list in register `4` to the stack in register `3`. -/
private def moveRule : RAMCmd := block
  [set (.dir 6) (.dir 4) [], set (.dir 4) (.ind 6) [], set (.ind 6) (.dir 3) [],
    set (.dir 3) (.dir 6) []]

/-- Takes the top rule, which has no more child states to examine, from the stack. If its target
is not marked, marks it and releases the rules that wait for it. -/
private def finishRule : RAMCmd := block
  [set (.dir 3) (.ind 6) [], set (.dir 10) (.ind 9) [],
    set (.dir 11) (.dir 5) [(true, .dir 10), (true, .dir 10)],
    ifz (.ind 11) (block [set (.ind 11) (.imm 1) [], set (.dir 12) (.dir 11) [(true, .imm 1)],
      set (.dir 4) (.ind 12) [], set (.ind 12) (.imm 0) []]) skip]

/-- Examines the next child state of the top rule. If it is not marked, the rule leaves the stack
and waits for it. -/
private def examineChild : RAMCmd := block
  [set (.dir 9) (.dir 9) [(true, .dir 8)], set (.dir 10) (.ind 9) [],
    set (.ind 7) (.dir 8) [(false, .imm 1)],
    set (.dir 11) (.dir 5) [(true, .dir 10), (true, .dir 10)],
    ifz (.ind 11) (block [set (.dir 12) (.dir 11) [(true, .imm 1)], set (.dir 3) (.ind 6) [],
      set (.ind 6) (.ind 12) [], set (.ind 12) (.dir 6) []]) skip]

/-- One round of the main loop. -/
private def round : RAMCmd := block
  [ifz (.dir 4) (block [set (.dir 6) (.dir 3) [], set (.dir 7) (.dir 6) [(true, .imm 1)],
      set (.dir 8) (.ind 7) [], set (.dir 9) (.dir 6) [(true, .imm 2)],
      ifz (.dir 8) finishRule examineChild]) moveRule,
    set (.dir 13) (.dir 3) [(true, .dir 4)]]

/-- Puts one rule on the stack and goes to the next. -/
private def pushRule : RAMCmd := block
  [set (.ind 1) (.dir 3) [], set (.dir 3) (.dir 1) [], set (.dir 1) (.dir 1) [(true, .imm 1)],
    set (.dir 6) (.ind 1) [], set (.dir 1) (.dir 1) [(true, .dir 6), (true, .imm 2)],
    set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- Changes the answer to `0` if the next final state is marked, and goes to the next. -/
private def checkFinal : RAMCmd := block
  [set (.dir 10) (.ind 1) [], set (.dir 11) (.dir 5) [(true, .dir 10), (true, .dir 10)],
    ifz (.ind 11) skip (set (.dir 15) (.imm 0) []), set (.dir 1) (.dir 1) [(true, .imm 1)],
    set (.dir 2) (.dir 2) [(false, .imm 1)]]

/-- Computes the start of the state table, goes to the first rule, reads the number of rules and
empties the lists. -/
private def initRules : RAMCmd := block
  [set (.dir 5) (.dir 0) [(true, .dir 0), (false, .imm 17)],
    set (.dir 1) (.dir 0) [(true, .imm 2)], set (.dir 2) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .dir 2), (true, .imm 1)], set (.dir 2) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .imm 1)], set (.dir 3) (.imm 0) [], set (.dir 4) (.imm 0) []]

/-- Goes to the first listed final state, reads their number and sets the answer to `1`. -/
private def initFinals : RAMCmd := block
  [set (.dir 1) (.dir 0) [(true, .imm 2)], set (.dir 2) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .imm 1)], set (.dir 15) (.imm 1) []]

/-- The program without the first part that moves the input. -/
private def markAndCheck : RAMCmd :=
  seq initRules (seq (.loop (.dir 2) pushRule) (seq (set (.dir 13) (.dir 3) [(true, .dir 4)])
    (seq (.loop (.dir 13) round) (seq initFinals (.loop (.dir 2) checkFinal)))))

/-! ## Rule lists -/

section Lists

variable (ad : ℕ → ℕ)

/-- In registers `s`, the number `h` is the head of the linked list of the rules with the given
numbers, where rule `j` starts at register `ad j` and `0` ends the list. -/
private def Chain (s : ℕ → ℕ) : ℕ → List ℕ → Prop
  | h, [] => h = 0
  | h, j :: l => h = ad j ∧ Chain s (s (ad j)) l

private theorem Chain.congr {ad : ℕ → ℕ} {s t : ℕ → ℕ} {l : List ℕ}
    (hst : ∀ j ∈ l, t (ad j) = s (ad j)) {h : ℕ} (hc : Chain ad s h l) : Chain ad t h l := by
  induction l generalizing h with
  | nil => exact hc
  | cons j l ih =>
    refine ⟨hc.1, ?_⟩
    rw [hst j (by simp)]
    exact ih (fun i hi ↦ hst i (by simp [hi])) hc.2

end Lists

/-- Where a rule is: on the stack, among the rules to be moved to the stack, waiting for a state,
or finished. -/
private inductive Place where
  | stack | moving | waiting (q : ℕ) | done

/-- The number of rounds that a rule can still cause, from its place and the number of its child
states that are still to be examined. -/
private def weight : Place → ℕ → ℕ
  | .stack, r => 2 * r + 1
  | .moving, r => 2 * r + 2
  | .waiting _, r => 2 * r + 2
  | .done, _ => 0

/-- The rules as they stand in the registers `s₀` before the main phases: `N` rules, rule `j` with
its `n j` child states `ch j 0, …`, its target `tg j` and its first register `ad j`, all rules one
after the other and before register `D`, and only zeros from register `D` on. -/
private structure Rules (s₀ : ℕ → ℕ) (N D : ℕ) (ad n tg : ℕ → ℕ) (ch : ℕ → ℕ → ℕ) : Prop where
  start : 16 < ad 0
  next : ∀ j < N, ad (j + 1) = ad j + n j + 3
  stop : ad N ≤ D
  arity : ∀ j < N, s₀ (ad j + 1) = n j
  target : ∀ j < N, s₀ (ad j + 2) = tg j
  child : ∀ j < N, ∀ i < n j, s₀ (ad j + 3 + i) = ch j i
  zero : ∀ x, D ≤ x → s₀ x = 0

section Rules

variable {s₀ : ℕ → ℕ} {N D : ℕ} {ad n tg : ℕ → ℕ} {ch : ℕ → ℕ → ℕ}

private theorem Rules.lt (R : Rules s₀ N D ad n tg ch) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    ad i + n i + 3 ≤ ad j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := R.next j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · have := ih h (by omega)
      omega
    · omega

private theorem Rules.start_le (R : Rules s₀ N D ad n tg ch) {j : ℕ} (hj : j ≤ N) :
    16 < ad j := by
  have := R.start
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact this
  · have := R.lt h hj
    omega

private theorem Rules.le_stop (R : Rules s₀ N D ad n tg ch) {j : ℕ} (hj : j < N) :
    ad j + n j + 3 ≤ D := (R.lt hj le_rfl).trans R.stop

private theorem Rules.sep (R : Rules s₀ N D ad n tg ch) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : i ≠ j) : ad i + n i + 3 ≤ ad j ∨ ad j + n j + 3 ≤ ad i := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl (R.lt h hj.le)
  · exact Or.inr (R.lt h hi.le)

/-- The state of the main loop: the rules are at places `loc`, the lists of the rules on the
stack, to be moved, and waiting for each state are `ls`, `lh` and `lw`, and the child states that a
rule has passed are marked. -/
private structure Inv (s₀ : ℕ → ℕ) (N D : ℕ) (ad n tg : ℕ → ℕ) (ch : ℕ → ℕ → ℕ)
    (Good : ℕ → Prop) (s : ℕ → ℕ) (loc : ℕ → Place) (ls lh : List ℕ) (lw : ℕ → List ℕ) :
    Prop where
  base : s 0 = s₀ 0
  table : s 5 = D
  sum : s 13 = s 3 + s 4
  frame : ∀ x, 16 < x → x < D → (∀ j < N, x ≠ ad j ∧ x ≠ ad j + 1) → s x = s₀ x
  stack : Chain ad s (s 3) ls
  moving : Chain ad s (s 4) lh
  waiting : ∀ q, Chain ad s (s (D + 2 * q + 1)) (lw q)
  mem_stack : ∀ j, j ∈ ls ↔ j < N ∧ loc j = .stack
  mem_moving : ∀ j, j ∈ lh ↔ j < N ∧ loc j = .moving
  mem_waiting : ∀ q j, j ∈ lw q ↔ j < N ∧ loc j = .waiting q
  nodup_stack : ls.Nodup
  nodup_moving : lh.Nodup
  nodup_waiting : ∀ q, (lw q).Nodup
  rem_le : ∀ j < N, s (ad j + 1) ≤ n j
  passed : ∀ j < N, loc j = .stack ∨ loc j = .moving →
    ∀ i, s (ad j + 1) ≤ i → i < n j → s (D + 2 * ch j i) ≠ 0
  wait : ∀ j < N, ∀ q, loc j = .waiting q → s (ad j + 1) < n j ∧ ch j (s (ad j + 1)) = q ∧
    s (D + 2 * q) = 0 ∧ ∀ i, s (ad j + 1) < i → i < n j → s (D + 2 * ch j i) ≠ 0
  finished : ∀ j < N, loc j = .done → s (D + 2 * tg j) ≠ 0
  good : ∀ q, s (D + 2 * q) ≠ 0 → Good q

private theorem Inv.static (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop} {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) {j : ℕ} (hj : j < N) :
    s (ad j + 2) = tg j ∧ ∀ i < n j, s (ad j + 3 + i) = ch j i := by
  have h₁ := R.start_le hj.le
  have h₂ := R.le_stop hj
  have h₃ : ∀ k < N, k ≠ j → ad j + n j + 3 ≤ ad k ∨ ad k + n k + 3 ≤ ad j :=
    fun k hk hkj ↦ R.sep hj hk hkj.symm
  constructor
  · rw [I.frame _ (by omega) (by omega), R.target j hj]
    intro k hk
    rcases eq_or_ne k j with rfl | h
    · omega
    · have := h₃ k hk h
      omega
  · intro i hi
    rw [I.frame _ (by omega) (by omega), R.child j hj i hi]
    intro k hk
    rcases eq_or_ne k j with rfl | h
    · omega
    · have := h₃ k hk h
      omega

/-- The measure of the main loop. -/
private def rounds (N : ℕ) (ad : ℕ → ℕ) (s : ℕ → ℕ) (loc : ℕ → Place) : ℕ :=
  ∑ j ∈ Finset.range N, weight (loc j) (s (ad j + 1))

private theorem rounds_lt {s t : ℕ → ℕ} {loc loc' : ℕ → Place} {j : ℕ} (hj : j < N)
    (hle : ∀ i < N, i ≠ j → weight (loc' i) (t (ad i + 1)) ≤ weight (loc i) (s (ad i + 1)))
    (hlt : weight (loc' j) (t (ad j + 1)) < weight (loc j) (s (ad j + 1))) :
    rounds N ad t loc' < rounds N ad s loc := by
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, Finset.mem_range.mpr hj, hlt⟩
  rcases eq_or_ne i j with rfl | h
  · exact hlt.le
  · exact hle i (Finset.mem_range.mp hi) h

private theorem eval_round_move {s : ℕ → ℕ} (h : s 4 ≠ 0) (h' : 16 < s 4) :
    round.eval s 0 = s 0 ∧ round.eval s 5 = s 5 ∧
      round.eval s 13 = round.eval s 3 + round.eval s 4 ∧
      round.eval s 3 = s 4 ∧ round.eval s 4 = s (s 4) ∧
      ∀ x, 16 < x → round.eval s x = if x = s 4 then s 3 else s x := by
  have hne : ∀ c ≤ 16, ¬ c = s 4 := by omega
  have hne' : ∀ c ≤ 16, ¬ s 4 = c := by omega
  have hv : ∀ x, round.eval s x = if x = 13 then s 4 + s (s 4) else if x = 3 then s 4 else
      if x = s 4 then s 3 else if x = 4 then s (s 4) else if x = 6 then s 4 else s x := by
    intro x
    simp [round, moveRule, block, eval, dest, res, bump, Function.update_apply, h, hne, hne']
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 5 simp [hv, hne]
  have : ∀ c ≤ 16, ¬ x = c := by omega
  simp [hv, this]

private theorem eval_round_finish {s : ℕ → ℕ} {c : ℕ} (h : s 4 = 0) (h' : 16 < s 3)
    (hr : s (s 3 + 1) = 0) (hc : s 5 + s (s 3 + 2) + s (s 3 + 2) = c) (hc' : 16 < c) :
    round.eval s 0 = s 0 ∧ round.eval s 5 = s 5 ∧
      round.eval s 13 = round.eval s 3 + round.eval s 4 ∧ round.eval s 3 = s (s 3) ∧
      round.eval s 4 = (if s c = 0 then s (c + 1) else 0) ∧
      ∀ x, 16 < x → round.eval s x =
        if s c = 0 then if x = c + 1 then 0 else if x = c then 1 else s x else s x := by
  have hne : ∀ b ≤ 16, ¬ b = s 3 := by omega
  have hne' : ∀ b ≤ 16, ¬ s 3 = b := by omega
  have hce : ∀ b ≤ 16, ¬ b = c := by omega
  have hce' : ∀ b ≤ 16, ¬ c = b := by omega
  have hce₁ : ∀ b ≤ 16, ¬ b = c + 1 := by omega
  have hv : ∀ x, round.eval s x = if x = 13 then s (s 3) + (if s c = 0 then s (c + 1) else 0) else
      if s c = 0 then if x = c + 1 then 0 else if x = 4 then s (c + 1) else if x = 12 then c + 1
        else if x = c then 1 else if x = 11 then c else if x = 10 then s (s 3 + 2) else
        if x = 3 then s (s 3) else if x = 9 then s 3 + 2 else if x = 8 then 0 else
        if x = 7 then s 3 + 1 else if x = 6 then s 3 else s x
      else if x = 11 then c else if x = 10 then s (s 3 + 2) else
        if x = 3 then s (s 3) else if x = 9 then s 3 + 2 else if x = 8 then 0 else
        if x = 7 then s 3 + 1 else if x = 6 then s 3 else s x := by
    intro x
    by_cases h₀ : s c = 0
    · simp [round, finishRule, block, eval, dest, res, bump, Function.update_apply, h, hne',
        hr, hc, hce, hce', hce₁, h₀]
    · simp [round, finishRule, block, eval, dest, res, bump, Function.update_apply, h, hne',
        hr, hc, hce', h₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 5 by_cases h₀ : s c = 0 <;> simp [hv, hce, hce₁, h₀, h]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  by_cases h₀ : s c = 0 <;> simp [hv, this, h₀]

private theorem eval_round_examine {s : ℕ → ℕ} {a r q c : ℕ} (h : s 4 = 0) (ha : s 3 = a)
    (hr' : s (a + 1) = r) (hq : s (a + 2 + r) = q) (hc : s 5 + q + q = c) (h' : 16 < a)
    (hr : r ≠ 0) (hc' : a + 1 < c) :
    round.eval s 0 = s 0 ∧ round.eval s 5 = s 5 ∧
      round.eval s 13 = round.eval s 3 + round.eval s 4 ∧
      round.eval s 3 = (if s c = 0 then s a else a) ∧ round.eval s 4 = 0 ∧
      ∀ x, 16 < x → round.eval s x =
        if s c = 0 then if x = c + 1 then a else if x = a then s (c + 1) else
          if x = a + 1 then r - 1 else s x
        else if x = a + 1 then r - 1 else s x := by
  have hne : ∀ b ≤ 16, ¬ b = a := by omega
  have hne' : ∀ b ≤ 16, ¬ a = b := by omega
  have hne₁ : ∀ b ≤ 16, ¬ b = a + 1 := by omega
  have hne₂ : ∀ b ≤ 16, ¬ a + 2 + r = b := by omega
  have hce : ∀ b ≤ 16, ¬ b = c := by omega
  have hce' : ∀ b ≤ 16, ¬ c = b := by omega
  have hce₁ : ∀ b ≤ 16, ¬ b = c + 1 := by omega
  have hca : ¬ c = a + 1 := by omega
  have hca' : ¬ c = a := by omega
  have hv : ∀ x, round.eval s x = if x = 13 then (if s c = 0 then s a else a) else
      if s c = 0 then if x = c + 1 then a else if x = a then s (c + 1) else
        if x = 3 then s a else if x = 12 then c + 1 else if x = 11 then c else
        if x = a + 1 then r - 1 else if x = 10 then q else if x = 9 then a + 2 + r else
        if x = 8 then r else if x = 7 then a + 1 else if x = 6 then a else s x
      else if x = 11 then c else
        if x = a + 1 then r - 1 else if x = 10 then q else if x = 9 then a + 2 + r else
        if x = 8 then r else if x = 7 then a + 1 else if x = 6 then a else s x := by
    intro x
    by_cases h₀ : s c = 0
    · simp [round, examineChild, block, eval, dest, res, bump, Function.update_apply, h, hne, hne',
        hr, hr', ha, hq, hc, hce', hce₁, h₀, hne₁, hne₂, hca, hca']
    · simp [round, examineChild, block, eval, dest, res, bump, Function.update_apply, h, hne',
        hr, hr', ha, hq, hc, hce', h₀, hne₁, hne₂, hca]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 5 by_cases h₀ : s c = 0 <;> simp [hv, hce₁, h₀, h, hne, hne₁, ha]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  by_cases h₀ : s c = 0 <;> simp [hv, this, h₀]

private theorem Rules.ad_injective (R : Rules s₀ N D ad n tg ch) {i j : ℕ} (hi : i < N)
    (hj : j < N) (h : ad i = ad j) : i = j := by
  by_contra hij
  have := R.sep hi hj hij
  omega

private theorem Rules.ad_ne_succ (R : Rules s₀ N D ad n tg ch) {i j : ℕ} (hi : i < N)
    (hj : j < N) : ad i ≠ ad j + 1 := by
  rcases eq_or_ne i j with rfl | hij
  · omega
  · have := R.sep hi hj hij
    omega

/-- One round that moves a rule to the stack keeps the invariant. -/
private theorem Inv.move (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop} {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) (h : s 4 ≠ 0) :
    ∃ loc' ls' lh' lw', Inv s₀ N D ad n tg ch Good (round.eval s) loc' ls' lh' lw' ∧
      rounds N ad (round.eval s) loc' < rounds N ad s loc := by
  obtain _ | ⟨j, l⟩ := lh
  · exact absurd I.moving h
  obtain ⟨h₄, hl⟩ := I.moving
  obtain ⟨hj, hloc⟩ := (I.mem_moving j).mp (by simp)
  have hjl := List.nodup_cons.mp I.nodup_moving
  have hstart : ∀ i < N, 16 < ad i := fun i hi ↦ R.start_le hi.le
  have hstop : ∀ i < N, ad i + n i + 3 ≤ D := fun i hi ↦ R.le_stop hi
  obtain ⟨e₀, e₅, e₁₃, e₃, e₄, e⟩ := eval_round_move h (h₄ ▸ hstart j hj)
  generalize round.eval s = t at *
  rw [h₄] at e₃ e₄ e
  have e_ad : ∀ i < N, i ≠ j → t (ad i) = s (ad i) := fun i hi hij ↦ by
    rw [e _ (hstart i hi), ite_eq_right fun h ↦ hij (R.ad_injective hi hj h)]
  have e_rem : ∀ i < N, t (ad i + 1) = s (ad i + 1) := fun i hi ↦ by
    have := hstart i hi
    rw [e _ (by omega), ite_eq_right fun h ↦ R.ad_ne_succ hj hi h.symm]
  have e_table : ∀ x, D ≤ x → t x = s x := fun x hx ↦ by
    have := hstart j hj
    have := hstop j hj
    rw [e _ (by omega), ite_eq_right (by omega)]
  refine ⟨Function.update loc j .stack, j :: ls, l, lw, ?_, rounds_lt hj (fun i hi hij ↦ ?_) ?_⟩
  · refine ⟨e₀.trans I.base, e₅.trans I.table, e₁₃, fun x hx hx' hxj ↦ ?_, ⟨e₃, ?_⟩, ?_,
      fun q ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun q i ↦ ?_, ?_, hjl.2, I.nodup_waiting,
      fun i hi ↦ ?_, fun i hi hli ↦ ?_, fun i hi q hli ↦ ?_, fun i hi hli ↦ ?_, fun q hq ↦ ?_⟩
    · rw [e x hx, ite_eq_right (hxj j hj).1, I.frame x hx hx' hxj]
    · rw [e _ (hstart j hj), ite_eq_left rfl]
      refine I.stack.congr fun i hi ↦ ?_
      have := (I.mem_stack i).mp hi
      exact e_ad i this.1 fun h ↦ by simp [h, hloc] at this
    · rw [e₄]
      refine hl.congr fun i hi ↦ ?_
      exact e_ad i ((I.mem_moving i).mp (by simp [hi])).1 fun h ↦ hjl.1 (h ▸ hi)
    · rw [e_table _ (by omega)]
      refine (I.waiting q).congr fun i hi ↦ ?_
      have := (I.mem_waiting q i).mp hi
      exact e_ad i this.1 fun h ↦ by simp [h, hloc] at this
    · rcases eq_or_ne i j with rfl | hij
      · simp [hj]
      · simp [hij, I.mem_stack]
    · rcases eq_or_ne i j with rfl | hij
      · simp [hjl.1]
      · simpa [hij] using I.mem_moving i
    · rcases eq_or_ne i j with rfl | hij
      · simp [I.mem_waiting, hloc]
      · simp [hij, I.mem_waiting]
    · exact List.nodup_cons.mpr ⟨fun h ↦ by simpa [hloc] using (I.mem_stack j).mp h, I.nodup_stack⟩
    · rw [e_rem i hi]
      exact I.rem_le i hi
    · intro k hk hk'
      rw [e_rem i hi] at hk
      rw [e_table _ (by omega)]
      refine I.passed i hi ?_ k hk hk'
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inr hloc
      · simpa [hij] using hli
    · rcases eq_or_ne i j with rfl | hij
      · simp at hli
      · rw [e_rem i hi, e_table _ (by omega)]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := I.wait i hi q (by simpa [hij] using hli)
        exact ⟨h₁, h₂, h₃, fun k hk hk' ↦ by rw [e_table _ (by omega)]; exact h₄ k hk hk'⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp at hli
      · rw [e_table _ (by omega)]
        exact I.finished i hi (by simpa [hij] using hli)
    · rw [e_table _ (by omega)] at hq
      exact I.good q hq
  · rw [e_rem i hi, Function.update_of_ne hij]
  · rw [e_rem j hj, Function.update_self, hloc]
    simp only [weight]
    omega

private theorem Inv.moving_nil (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop} {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) (h : s 4 = 0) : lh = [] := by
  obtain _ | ⟨j, l⟩ := lh
  · rfl
  · have := R.start_le ((I.mem_moving j).mp (by simp)).1.le
    have := I.moving.1
    omega

/-- One round that finishes a rule keeps the invariant. -/
private theorem Inv.finish (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop}
    (hGood : ∀ j < N, (∀ i < n j, Good (ch j i)) → Good (tg j)) {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) (h : s 4 = 0) (h' : s 3 ≠ 0)
    (hr : s (s 3 + 1) = 0) :
    ∃ loc' ls' lh' lw', Inv s₀ N D ad n tg ch Good (round.eval s) loc' ls' lh' lw' ∧
      rounds N ad (round.eval s) loc' < rounds N ad s loc := by
  classical
  obtain rfl := I.moving_nil R h
  obtain _ | ⟨j, l⟩ := ls
  · exact absurd I.stack h'
  obtain ⟨h₃, hl⟩ := I.stack
  obtain ⟨hj, hloc⟩ := (I.mem_stack j).mp (by simp)
  have hjl := List.nodup_cons.mp I.nodup_stack
  have hstart : ∀ i < N, 16 < ad i := fun i hi ↦ R.start_le hi.le
  have hstop : ∀ i < N, ad i + n i + 3 ≤ D := fun i hi ↦ R.le_stop hi
  have hD := hstart j hj
  have hD' := hstop j hj
  rw [h₃] at hr
  have hc : s 5 + s (s 3 + 2) + s (s 3 + 2) = D + 2 * tg j := by
    rw [h₃, (I.static R hj).1, I.table]
    omega
  have hgood : Good (tg j) := hGood j hj fun i hi ↦ I.good _ <|
    I.passed j hj (Or.inl hloc) i (by omega) hi
  obtain ⟨e₀, e₅, e₁₃, e₃, e₄, e⟩ := eval_round_finish h (by omega) (h₃ ▸ hr) hc (by omega)
  generalize round.eval s = t at *
  rw [h₃] at e₃
  have e_rule : ∀ x, 16 < x → x < D → t x = s x := fun x hx hx' ↦ by
    rw [e x hx]
    split_ifs <;> first | rfl | omega
  have e_mark : ∀ q, s (D + 2 * q) ≠ 0 → t (D + 2 * q) ≠ 0 := fun q hq ↦ by
    rw [e _ (by omega)]
    split_ifs <;> first | exact hq | omega
  have e_new : t (D + 2 * tg j) ≠ 0 := by
    rw [e _ (by omega)]
    split_ifs <;> first | assumption | omega
  have e_good : ∀ q, t (D + 2 * q) ≠ 0 → Good q := fun q hq ↦ by
    rw [e _ (by omega)] at hq
    split_ifs at hq with h₁ h₂ h₃
    · omega
    · rwa [show q = tg j by omega]
    · exact I.good q hq
    · exact I.good q hq
  have hframe : ∀ x, 16 < x → x < D → (∀ i < N, x ≠ ad i ∧ x ≠ ad i + 1) → t x = s₀ x :=
    fun x hx hx' hxj ↦ (e_rule x hx hx').trans (I.frame x hx hx' hxj)
  have hchain : ∀ {a : ℕ} {l : List ℕ}, (∀ i ∈ l, i < N) → Chain ad s a l → Chain ad t a l :=
    fun hl hc ↦ hc.congr fun i hi ↦ e_rule _ (hstart i (hl i hi))
      (by have := hstop i (hl i hi); omega)
  have e_rem : ∀ i < N, t (ad i + 1) = s (ad i + 1) := fun i hi ↦
    e_rule _ (by have := hstart i hi; omega) (by have := hstop i hi; omega)
  have hlt : ∀ i ∈ l, i < N := fun i hi ↦ ((I.mem_stack i).mp (by simp [hi])).1
  have hpassed : ∀ i < N, (loc i = .stack ∨ loc i = .moving) →
      ∀ k, t (ad i + 1) ≤ k → k < n i → t (D + 2 * ch i k) ≠ 0 := fun i hi hli k hk hk' ↦
    e_mark _ (I.passed i hi hli k (e_rem i hi ▸ hk) hk')
  by_cases hmark : s (D + 2 * tg j) = 0
  · rw [ite_eq_left hmark] at e₄
    let loc' : ℕ → Place := fun i ↦
      if i = j then .done else if loc i = .waiting (tg j) then .moving else loc i
    have hloc₀ : loc' j = .done := by simp [loc']
    have hloc₁ : ∀ i, i ≠ j → loc i = .waiting (tg j) → loc' i = .moving := fun i hij hi ↦ by
      simp [loc', hij, hi]
    have hloc₂ : ∀ i, i ≠ j → loc i ≠ .waiting (tg j) → loc' i = loc i := fun i hij hi ↦ by
      simp [loc', hij, hi]
    have hno : ∀ i < N, loc i ≠ .moving := fun i hi hm ↦ by
      simpa using (I.mem_moving i).mpr ⟨hi, hm⟩
    refine ⟨loc', l, lw (tg j), Function.update lw (tg j) [], ?_,
      rounds_lt hj (fun i hi hij ↦ ?_) ?_⟩
    · refine ⟨e₀.trans I.base, e₅.trans I.table, e₁₃, hframe, e₃ ▸ hchain hlt hl,
        e₄ ▸ hchain (fun i hi ↦ ((I.mem_waiting _ i).mp hi).1) (I.waiting _),
        fun q ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun q i ↦ ?_, hjl.2, I.nodup_waiting _,
        fun q ↦ ?_, fun i hi ↦ e_rem i hi ▸ I.rem_le i hi, fun i hi hli ↦ ?_,
        fun i hi q hli ↦ ?_, fun i hi hli ↦ ?_, e_good⟩
      · rcases eq_or_ne q (tg j) with rfl | hq
        · rw [Function.update_self, e _ (by omega), ite_eq_left hmark, ite_eq_left rfl]
          rfl
        · rw [Function.update_of_ne hq, e _ (by omega), ite_eq_left hmark,
            ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hchain (fun i hi ↦ ((I.mem_waiting q i).mp hi).1) (I.waiting q)
      · rcases eq_or_ne i j with rfl | hij
        · simp [hjl.1, hloc₀]
        · by_cases hw : loc i = .waiting (tg j)
          · simpa [hij, hw, hloc₁ i hij hw] using I.mem_stack i
          · simpa [hij, hloc₂ i hij hw] using I.mem_stack i
      · rcases eq_or_ne i j with rfl | hij
        · simp [I.mem_waiting, hloc₀, hloc]
        · by_cases hw : loc i = .waiting (tg j)
          · simp [I.mem_waiting, hw, hloc₁ i hij hw]
          · simpa [I.mem_waiting, hw, hloc₂ i hij hw] using hno i
      · rcases eq_or_ne i j with rfl | hij
        · rcases eq_or_ne q (tg i) with rfl | hq
          · simp [hloc₀]
          · simp [hq, I.mem_waiting, hloc₀, hloc]
        · by_cases hw : loc i = .waiting (tg j)
          · rcases eq_or_ne q (tg j) with rfl | hq
            · simp [hloc₁ i hij hw]
            · simp [hq, I.mem_waiting, hw, hloc₁ i hij hw, hq.symm]
          · rcases eq_or_ne q (tg j) with rfl | hq
            · simp [hw, hloc₂ i hij hw]
            · simp [hq, I.mem_waiting, hloc₂ i hij hw]
      · rcases eq_or_ne q (tg j) with rfl | hq
        · simp
        · rw [Function.update_of_ne hq]
          exact I.nodup_waiting q
      · rcases eq_or_ne i j with rfl | hij
        · simp [hloc₀] at hli
        · by_cases hw : loc i = .waiting (tg j)
          · obtain ⟨h₁, h₂, h₃, h₄⟩ := I.wait i hi _ hw
            intro k hk hk'
            rw [e_rem i hi] at hk
            rcases Nat.eq_or_lt_of_le hk with rfl | hk
            · rw [h₂]
              exact e_new
            · exact e_mark _ (h₄ k hk hk')
          · exact hpassed i hi (hloc₂ i hij hw ▸ hli)
      · rcases eq_or_ne i j with rfl | hij
        · simp [hloc₀] at hli
        · by_cases hw : loc i = .waiting (tg j)
          · simp [hloc₁ i hij hw] at hli
          · rw [hloc₂ i hij hw] at hli
            have hq : q ≠ tg j := fun hq ↦ hw (hq ▸ hli)
            obtain ⟨h₁, h₂, h₃, h₄⟩ := I.wait i hi q hli
            rw [e_rem i hi, e _ (by omega), ite_eq_left hmark, ite_eq_right (by omega),
              ite_eq_right (by omega)]
            exact ⟨h₁, h₂, h₃, fun k hk hk' ↦ e_mark _ (h₄ k hk hk')⟩
      · rcases eq_or_ne i j with rfl | hij
        · exact e_new
        · by_cases hw : loc i = .waiting (tg j)
          · simp [hloc₁ i hij hw] at hli
          · exact e_mark _ (I.finished i hi (hloc₂ i hij hw ▸ hli))
    · rw [e_rem i hi]
      by_cases hw : loc i = .waiting (tg j)
      · rw [hloc₁ i hij hw, hw]
        exact le_rfl
      · rw [hloc₂ i hij hw]
    · rw [hloc₀, hloc]
      simp only [weight]
      omega
  · rw [ite_eq_right hmark] at e₄
    refine ⟨Function.update loc j .done, l, [], lw, ?_, rounds_lt hj (fun i hi hij ↦ ?_) ?_⟩
    · refine ⟨e₀.trans I.base, e₅.trans I.table, e₁₃, hframe, e₃ ▸ hchain hlt hl, e₄,
        fun q ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun q i ↦ ?_, hjl.2, List.nodup_nil,
        I.nodup_waiting, fun i hi ↦ e_rem i hi ▸ I.rem_le i hi, fun i hi hli ↦ ?_,
        fun i hi q hli ↦ ?_, fun i hi hli ↦ ?_, e_good⟩
      · rw [e _ (by omega), ite_eq_right hmark]
        exact hchain (fun i hi ↦ ((I.mem_waiting q i).mp hi).1) (I.waiting q)
      · rcases eq_or_ne i j with rfl | hij
        · simp [hjl.1]
        · simpa [hij] using I.mem_stack i
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · simpa [hij] using I.mem_moving i
      · rcases eq_or_ne i j with rfl | hij
        · simp [I.mem_waiting, hloc]
        · simp [hij, I.mem_waiting]
      · rcases eq_or_ne i j with rfl | hij
        · simp at hli
        · exact hpassed i hi (by simpa [hij] using hli)
      · rcases eq_or_ne i j with rfl | hij
        · simp at hli
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := I.wait i hi q (by simpa [hij] using hli)
          rw [e_rem i hi, e _ (by omega), ite_eq_right hmark]
          exact ⟨h₁, h₂, h₃, fun k hk hk' ↦ e_mark _ (h₄ k hk hk')⟩
      · rcases eq_or_ne i j with rfl | hij
        · exact e_new
        · exact e_mark _ (I.finished i hi (by simpa [hij] using hli))
    · rw [e_rem i hi, Function.update_of_ne hij]
    · rw [Function.update_self, hloc]
      simp only [weight]
      omega

/-- One round that examines a child state keeps the invariant. -/
private theorem Inv.examine (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop} {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) (h : s 4 = 0) (h' : s 3 ≠ 0)
    (hr : s (s 3 + 1) ≠ 0) :
    ∃ loc' ls' lh' lw', Inv s₀ N D ad n tg ch Good (round.eval s) loc' ls' lh' lw' ∧
      rounds N ad (round.eval s) loc' < rounds N ad s loc := by
  obtain rfl := I.moving_nil R h
  obtain _ | ⟨j, l⟩ := ls
  · exact absurd I.stack h'
  obtain ⟨h₃, hl⟩ := I.stack
  obtain ⟨hj, hloc⟩ := (I.mem_stack j).mp (by simp)
  have hjl := List.nodup_cons.mp I.nodup_stack
  have hstart : ∀ i < N, 16 < ad i := fun i hi ↦ R.start_le hi.le
  have hstop : ∀ i < N, ad i + n i + 3 ≤ D := fun i hi ↦ R.le_stop hi
  have hD := hstart j hj
  have hD' := hstop j hj
  rw [h₃] at hr
  obtain ⟨r, hr₀⟩ : ∃ r, s (ad j + 1) = r + 1 := ⟨s (ad j + 1) - 1, by omega⟩
  have hrn := I.rem_le j hj
  obtain ⟨q, hq⟩ : ∃ q, ch j r = q := ⟨_, rfl⟩
  have hsq : s (ad j + 2 + (r + 1)) = q := by
    rw [show ad j + 2 + (r + 1) = ad j + 3 + r by omega, (I.static R hj).2 r (by omega), hq]
  have hc : s 5 + q + q = D + 2 * q := by
    rw [I.table]
    omega
  obtain ⟨e₀, e₅, e₁₃, e₃, e₄, e⟩ :=
    eval_round_examine h h₃ hr₀ hsq hc hD (by omega) (by omega)
  generalize round.eval s = t at *
  have e_rem : ∀ i < N, i ≠ j → t (ad i + 1) = s (ad i + 1) := fun i hi hij ↦ by
    have := hstart i hi
    have := hstop i hi
    have h₁ : ad i + 1 ≠ ad j + 1 := fun h ↦ hij (R.ad_injective hi hj (by omega))
    have h₂ := (R.ad_ne_succ hj hi).symm
    rw [e _ (by omega)]
    split_ifs <;> first | rfl | omega
  have e_remj : t (ad j + 1) = r := by
    rw [e _ (by omega)]
    split_ifs <;> omega
  have e_mark : ∀ q, t (D + 2 * q) = s (D + 2 * q) := fun q' ↦ by
    rw [e _ (by omega)]
    split_ifs <;> first | rfl | omega
  have hframe : ∀ x, 16 < x → x < D → (∀ i < N, x ≠ ad i ∧ x ≠ ad i + 1) → t x = s₀ x :=
    fun x hx hx' hxj ↦ by
      have := hxj j hj
      rw [e x hx, ← I.frame x hx hx' hxj]
      split_ifs <;> first | rfl | omega
  have e_ad : ∀ i < N, i ≠ j → t (ad i) = s (ad i) := fun i hi hij ↦ by
    have := hstart i hi
    have := hstop i hi
    have h₁ : ad i ≠ ad j := fun h ↦ hij (R.ad_injective hi hj h)
    have h₂ := R.ad_ne_succ hi hj
    rw [e _ (by omega)]
    split_ifs <;> first | rfl | omega
  have e_good : ∀ q, t (D + 2 * q) ≠ 0 → Good q := fun q hq ↦ I.good q (e_mark q ▸ hq)
  have hlt : ∀ i ∈ l, i < N ∧ i ≠ j := fun i hi ↦
    ⟨((I.mem_stack i).mp (by simp [hi])).1, fun h ↦ hjl.1 (h ▸ hi)⟩
  have hwait : ∀ q, ∀ i ∈ lw q, i < N ∧ i ≠ j := fun q i hi ↦
    ⟨((I.mem_waiting q i).mp hi).1, fun h ↦ by simpa [h, hloc] using ((I.mem_waiting q i).mp hi).2⟩
  have hchain : ∀ {a : ℕ} {l : List ℕ}, (∀ i ∈ l, i < N ∧ i ≠ j) → Chain ad s a l →
      Chain ad t a l := fun hl hc ↦ hc.congr fun i hi ↦ e_ad i (hl i hi).1 (hl i hi).2
  by_cases hmark : s (D + 2 * q) = 0
  · rw [ite_eq_left hmark] at e₃
    refine ⟨Function.update loc j (.waiting q), l, [], Function.update lw q (j :: lw q), ?_,
      rounds_lt hj (fun i hi hij ↦ ?_) ?_⟩
    · refine ⟨e₀.trans I.base, e₅.trans I.table, e₁₃, hframe, e₃ ▸ hchain hlt hl, e₄,
        fun q' ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun q' i ↦ ?_, hjl.2, List.nodup_nil,
        fun q' ↦ ?_, fun i hi ↦ ?_, fun i hi hli ↦ ?_, fun i hi q' hli ↦ ?_,
        fun i hi hli ↦ ?_, e_good⟩
      · rcases eq_or_ne q' q with rfl | hq'
        · rw [Function.update_self, e _ (by omega), ite_eq_left hmark, ite_eq_left rfl]
          refine ⟨rfl, ?_⟩
          rw [e _ hD, ite_eq_left hmark, ite_eq_right (by omega), ite_eq_left rfl]
          exact hchain (hwait _) (I.waiting _)
        · rw [Function.update_of_ne hq', e _ (by omega), ite_eq_left hmark,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hchain (hwait _) (I.waiting _)
      · rcases eq_or_ne i j with rfl | hij
        · simp [hjl.1]
        · simpa [hij] using I.mem_stack i
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · simpa [hij] using I.mem_moving i
      · rcases eq_or_ne i j with rfl | hij
        · rcases eq_or_ne q' q with rfl | hq'
          · simp [hj]
          · simp [hq', hq'.symm, I.mem_waiting, hloc]
        · rcases eq_or_ne q' q with rfl | hq'
          · simp [hij, I.mem_waiting]
          · simp [hq', hij, I.mem_waiting]
      · rcases eq_or_ne q' q with rfl | hq'
        · rw [Function.update_self]
          exact List.nodup_cons.mpr ⟨fun h ↦ (hwait _ j h).2 rfl, I.nodup_waiting _⟩
        · rw [Function.update_of_ne hq']
          exact I.nodup_waiting q'
      · rcases eq_or_ne i j with rfl | hij
        · omega
        · rw [e_rem i hi hij]
          exact I.rem_le i hi
      · rcases eq_or_ne i j with rfl | hij
        · simp at hli
        · intro k hk hk'
          rw [e_mark]
          exact I.passed i hi (by simpa [hij] using hli) k (e_rem i hi hij ▸ hk) hk'
      · rcases eq_or_ne i j with rfl | hij
        · obtain rfl : q = q' := by simpa using hli
          rw [e_remj, e_mark]
          exact ⟨by omega, hq, hmark, fun k hk hk' ↦ by
            rw [e_mark]
            exact I.passed i hi (Or.inl hloc) k (by omega) hk'⟩
        · rw [e_rem i hi hij, e_mark]
          simp only [e_mark]
          exact I.wait i hi q' (by simpa [hij] using hli)
      · rcases eq_or_ne i j with rfl | hij
        · simp at hli
        · rw [e_mark]
          exact I.finished i hi (by simpa [hij] using hli)
    · rw [e_rem i hi hij, Function.update_of_ne hij]
    · rw [Function.update_self, hloc, e_remj, hr₀]
      simp only [weight]
      omega
  · rw [ite_eq_right hmark] at e₃
    refine ⟨loc, j :: l, [], lw, ?_, rounds_lt hj (fun i hi hij ↦ ?_) ?_⟩
    · refine ⟨e₀.trans I.base, e₅.trans I.table, e₁₃, hframe, ⟨e₃, ?_⟩, e₄,
        fun q' ↦ ?_, I.mem_stack, I.mem_moving, I.mem_waiting, I.nodup_stack, List.nodup_nil,
        I.nodup_waiting, fun i hi ↦ ?_, fun i hi hli ↦ ?_, fun i hi q' hli ↦ ?_,
        fun i hi hli ↦ ?_, e_good⟩
      · rw [e _ hD, ite_eq_right hmark, ite_eq_right (by omega)]
        exact hchain hlt hl
      · rw [e _ (by omega), ite_eq_right hmark, ite_eq_right (by omega)]
        exact hchain (hwait _) (I.waiting _)
      · rcases eq_or_ne i j with rfl | hij
        · omega
        · rw [e_rem i hi hij]
          exact I.rem_le i hi
      · intro k hk hk'
        rw [e_mark]
        rcases eq_or_ne i j with rfl | hij
        · rcases Nat.eq_or_lt_of_le (e_remj ▸ hk) with rfl | hk
          · rwa [hq]
          · exact I.passed i hi hli k (by omega) hk'
        · exact I.passed i hi hli k (e_rem i hi hij ▸ hk) hk'
      · rcases eq_or_ne i j with rfl | hij
        · simp [hloc] at hli
        · rw [e_rem i hi hij]
          simp only [e_mark]
          exact I.wait i hi q' hli
      · rw [e_mark]
        exact I.finished i hi hli
    · rw [e_rem i hi hij]
    · rw [hloc, e_remj, hr₀]
      simp only [weight]
      omega

/-- From registers with the invariant, the main loop ends with a set of marked states that is
closed under the rules and lies in `Good`. -/
private theorem spec_rounds (R : Rules s₀ N D ad n tg ch) {Good : ℕ → Prop}
    (hGood : ∀ j < N, (∀ i < n j, Good (ch j i)) → Good (tg j)) {s : ℕ → ℕ}
    {loc : ℕ → Place} {ls lh : List ℕ} {lw : ℕ → List ℕ}
    (I : Inv s₀ N D ad n tg ch Good s loc ls lh lw) :
    Spec (.loop (.dir 13) round) s ((round.size + 3) * rounds N ad s loc + 2) fun t ↦
      t 0 = s₀ 0 ∧ t 5 = D ∧
        (∀ x, 16 < x → x < D → (∀ j < N, x ≠ ad j ∧ x ≠ ad j + 1) → t x = s₀ x) ∧
        (∀ q, t (D + 2 * q) ≠ 0 → Good q) ∧
        ∀ j < N, (∀ i < n j, t (D + 2 * ch j i) ≠ 0) → t (D + 2 * tg j) ≠ 0 := by
  refine (Spec.loop (fun k t ↦ ∃ loc ls lh lw, Inv s₀ N D ad n tg ch Good t loc ls lh lw ∧
    rounds N ad t loc = k) ?_ ⟨loc, ls, lh, lw, I, rfl⟩).mono le_rfl ?_
  · rintro _ t ⟨loc, ls, lh, lw, I, rfl⟩ hne
    have hne : t 13 ≠ 0 := hne
    rw [I.sum] at hne
    refine Spec.of_loopFree rfl ?_
    have key : ∃ loc' ls' lh' lw', Inv s₀ N D ad n tg ch Good (round.eval t) loc' ls' lh' lw' ∧
        rounds N ad (round.eval t) loc' < rounds N ad t loc := by
      by_cases h₄ : t 4 = 0
      · by_cases hr : t (t 3 + 1) = 0
        · exact I.finish R hGood h₄ (by omega) hr
        · exact I.examine R h₄ (by omega) hr
      · exact I.move R h₄
    obtain ⟨loc', ls', lh', lw', I', hlt⟩ := key
    exact ⟨_, hlt, loc', ls', lh', lw', I', rfl⟩
  · rintro t ⟨_, _, ⟨loc, ls, lh, lw, I, _⟩, hz⟩
    have hz : t 13 = 0 := hz
    rw [I.sum] at hz
    obtain rfl := I.moving_nil R (by omega)
    have hls : ls = [] := by
      obtain _ | ⟨j, l⟩ := ls
      · rfl
      · have := R.start_le ((I.mem_stack j).mp (by simp)).1.le
        have := I.stack.1
        omega
    subst hls
    refine ⟨I.base, I.table, I.frame, I.good, fun j hj hch ↦ ?_⟩
    rcases hloc : loc j with _ | _ | q | _
    · simpa using (I.mem_stack j).mpr ⟨hj, hloc⟩
    · simpa using (I.mem_moving j).mpr ⟨hj, hloc⟩
    · obtain ⟨h₁, h₂, h₃, _⟩ := I.wait j hj q hloc
      exact absurd h₃ (h₂ ▸ hch _ h₁)
    · exact I.finished j hj hloc

private theorem eval_pushRule {s : ℕ → ℕ} (h : 16 < s 1) :
    pushRule.eval s 0 = s 0 ∧ pushRule.eval s 1 = s 1 + s (s 1 + 1) + 3 ∧
      pushRule.eval s 2 = s 2 - 1 ∧ pushRule.eval s 3 = s 1 ∧ pushRule.eval s 4 = s 4 ∧
      pushRule.eval s 5 = s 5 ∧
      ∀ x, 16 < x → pushRule.eval s x = if x = s 1 then s 3 else s x := by
  have hne : ∀ c ≤ 16, ¬ c = s 1 := by omega
  have hne' : ∀ c ≤ 16, ¬ s 1 = c := by omega
  have hv : ∀ x, pushRule.eval s x = if x = 2 then s 2 - 1 else
      if x = 1 then s 1 + s (s 1 + 1) + 3 else if x = 6 then s (s 1 + 1) else
      if x = 3 then s 1 else if x = s 1 then s 3 else s x := by
    intro x
    simp [pushRule, block, eval, dest, res, bump, Function.update_apply, hne, hne']
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 6 simp [hv, hne]
  have : ∀ c ≤ 16, ¬ x = c := by omega
  simp [hv, this]

/-- The first loop puts all rules on the stack. -/
private theorem spec_pushRules (R : Rules s₀ N D ad n tg ch) {s : ℕ → ℕ} (h₀ : s 0 = s₀ 0)
    (h₁ : s 1 = ad 0) (h₂ : s 2 = N) (h₃ : s 3 = 0) (h₄ : s 4 = 0) (h₅ : s 5 = D)
    (h : ∀ x, 16 < x → s x = s₀ x) :
    Spec (.loop (.dir 2) pushRule) s (19 * N + 2) fun t ↦
      t 0 = s₀ 0 ∧ t 4 = 0 ∧ t 5 = D ∧ Chain ad t (t 3) (List.range N).reverse ∧
        ∀ x, 16 < x → (∀ j < N, x ≠ ad j) → t x = s₀ x := by
  refine (Spec.loop (b := 16) (fun k t ↦ ∃ i ≤ N, k = N - i ∧ t 0 = s₀ 0 ∧ t 1 = ad i ∧
    t 2 = N - i ∧ t 4 = 0 ∧ t 5 = D ∧ Chain ad t (t 3) (List.range i).reverse ∧
      ∀ x, 16 < x → (∀ j < i, x ≠ ad j) → t x = s₀ x) ?_
    ⟨0, Nat.zero_le _, rfl, h₀, h₁, h₂, h₄, h₅, h₃, fun x hx _ ↦ h x hx⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, h₀, h₁, h₂, h₄, h₅, hc, h⟩ hne
    have hne : t 2 ≠ 0 := hne
    have hiN : i < N := by omega
    have hstart := R.start_le hi
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e⟩ := eval_pushRule (s := t) (by omega)
    generalize pushRule.eval t = t' at *
    have hn : t (ad i + 1) = n i := by
      rw [h _ (by omega) fun j hj ↦ (R.ad_ne_succ (by omega) hiN).symm, R.arity i hiN]
    refine ⟨N - (i + 1), by omega, i + 1, by omega, rfl, e₀.trans h₀, ?_, by omega,
      e₄.trans h₄, e₅.trans h₅, ?_, fun x hx hxj ↦ ?_⟩
    · rw [e₁, h₁, hn, R.next i hiN]
    · rw [List.range_succ, List.reverse_append]
      refine ⟨e₃.trans h₁, ?_⟩
      rw [e _ hstart, ite_eq_left h₁.symm]
      refine hc.congr fun j hj ↦ ?_
      have hj : j < i := by simpa using hj
      rw [e _ (R.start_le (by omega)), ite_eq_right]
      rw [h₁]
      exact fun hij ↦ by have := R.ad_injective (by omega) hiN hij; omega
    · rw [e x hx, ite_eq_right (h₁ ▸ hxj i (by omega))]
      exact h x hx fun j hj ↦ hxj j (by omega)
  · rintro t ⟨_, _, ⟨i, hi, _, h₀, h₁, h₂, h₄, h₅, hc, h⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = N := by omega
    exact ⟨h₀, h₄, h₅, hc, h⟩

private theorem eval_checkFinal {s : ℕ → ℕ} (h : 16 < s 5) :
    checkFinal.eval s 1 = s 1 + 1 ∧ checkFinal.eval s 2 = s 2 - 1 ∧
      checkFinal.eval s 5 = s 5 ∧
      checkFinal.eval s 15 = (if s (s 5 + 2 * s (s 1)) = 0 then s 15 else 0) ∧
      ∀ x, 16 < x → checkFinal.eval s x = s x := by
  obtain ⟨c, hc⟩ : ∃ c, s 5 + s (s 1) + s (s 1) = c := ⟨_, rfl⟩
  have hce : ∀ b ≤ 16, ¬ c = b := by omega
  have hv : ∀ x, checkFinal.eval s x = if x = 2 then s 2 - 1 else if x = 1 then s 1 + 1 else
      if s c = 0 then if x = 11 then c else if x = 10 then s (s 1) else s x
      else if x = 15 then 0 else if x = 11 then c else if x = 10 then s (s 1) else s x := by
    intro x
    by_cases h₀ : s c = 0 <;>
      simp [checkFinal, block, eval, dest, res, bump, Function.update_apply, hc, hce, h₀]
  have hc' : s 5 + 2 * s (s 1) = c := by omega
  rw [hc']
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 4 by_cases h₀ : s c = 0 <;> simp [hv, h₀]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  by_cases h₀ : s c = 0 <;> simp [hv, this, h₀]

/-- The last loop checks whether some final state is marked. -/
private theorem spec_checkFinals {s : ℕ → ℕ} {F M : ℕ} {fs : ℕ → ℕ} (hD : 16 < D)
    (hF : 16 < F) (hfs : ∀ i < M, s (F + i) = fs i) (h₁ : s 1 = F) (h₂ : s 2 = M)
    (h₅ : s 5 = D) (h₁₅ : s 15 = 1) :
    Spec (.loop (.dir 2) checkFinal) s ((checkFinal.size + 3) * M + 2) fun t ↦
      (∀ i < M, s (D + 2 * fs i) = 0) ∧ t 15 = 1 ∨
        ¬ (∀ i < M, s (D + 2 * fs i) = 0) ∧ t 15 = 0 := by
  refine (Spec.loop (fun k t ↦ ∃ i ≤ M, k = M - i ∧ t 1 = F + i ∧ t 2 = M - i ∧ t 5 = D ∧
    (∀ x, 16 < x → t x = s x) ∧ ((∀ j < i, s (D + 2 * fs j) = 0) ∧ t 15 = 1 ∨
        ¬ (∀ j < i, s (D + 2 * fs j) = 0) ∧ t 15 = 0)) ?_
    ⟨0, Nat.zero_le _, rfl, h₁, h₂, h₅, fun _ _ ↦ rfl,
      Or.inl ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), h₁₅⟩⟩).mono le_rfl ?_
  · rintro _ t ⟨i, hi, rfl, h₁, h₂, h₅, h, hans⟩ hne
    have hne : t 2 ≠ 0 := hne
    refine Spec.of_loopFree rfl ?_
    obtain ⟨e₁, e₂, e₅, e₁₅, e⟩ := eval_checkFinal (s := t) (by omega)
    generalize checkFinal.eval t = t' at *
    have hval : t (t 5 + 2 * t (t 1)) = s (D + 2 * fs i) := by
      rw [h₁, h₅, h (F + i) (by omega), hfs i (by omega), h _ (by omega)]
    rw [hval] at e₁₅
    refine ⟨M - (i + 1), by omega, i + 1, by omega, rfl, by omega, by omega, e₅.trans h₅,
      fun x hx ↦ (e x hx).trans (h x hx), ?_⟩
    by_cases h₀ : s (D + 2 * fs i) = 0
    · rw [ite_eq_left h₀] at e₁₅
      have hiff : (∀ j < i + 1, s (D + 2 * fs j) = 0) ↔ ∀ j < i, s (D + 2 * fs j) = 0 :=
        ⟨fun h j hj ↦ h j (by omega), fun h j hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact h j hj
          · exact h₀⟩
      rw [hiff, e₁₅]
      exact hans
    · rw [ite_eq_right h₀] at e₁₅
      exact Or.inr ⟨fun h ↦ h₀ (h i (by omega)), e₁₅⟩
  · rintro t ⟨_, _, ⟨i, hi, _, _, h₂, _, _, hans⟩, hz⟩
    have hz : t 2 = 0 := hz
    obtain rfl : i = M := by omega
    exact hans

private theorem rounds_le (R : Rules s₀ N D ad n tg ch) {s : ℕ → ℕ}
    (h : ∀ j < N, s (ad j + 1) = n j) : rounds N ad s (fun _ ↦ .stack) ≤ 2 * (D - ad 0) := by
  have key : ∀ i ≤ N, rounds i ad s (fun _ ↦ .stack) + 2 * ad 0 ≤ 2 * ad i := by
    intro i
    induction i with
    | zero => simp [rounds]
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := R.next i (by omega)
      have h₃ := h i (by omega)
      simp only [rounds, Finset.sum_range_succ, weight] at h₁ ⊢
      omega
  have := key N le_rfl
  have := R.stop
  omega

private theorem length_le (R : Rules s₀ N D ad n tg ch) : N + ad 0 ≤ D := by
  have key : ∀ i ≤ N, i + ad 0 ≤ ad i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := R.next i (by omega)
      omega
  exact (key N le_rfl).trans R.stop

/-- The program decides whether no listed final state lies in the least set of states that is
closed under the rules. -/
private theorem spec_decide {u : ℕ → ℕ} {B M : ℕ} {fs : ℕ → ℕ} (R : Rules u N D ad n tg ch)
    (h₀ : u 0 = B) (hB : 16 < B) (hD : B + B - 17 = D) (hM : u (B + 2) = M)
    (hfs : ∀ i < M, u (B + 3 + i) = fs i) (hN : u (B + 3 + M) = N) (had : ad 0 = B + 4 + M)
    {Good : ℕ → Prop} (hGood : ∀ j < N, (∀ i < n j, Good (ch j i)) → Good (tg j))
    (hleast : ∀ Q : ℕ → Prop, (∀ j < N, (∀ i < n j, Q (ch j i)) → Q (tg j)) →
      ∀ q, Good q → Q q) :
    Spec markAndCheck u (200 * (D - B) + 100) fun t ↦
      (∀ i < M, ¬ Good (fs i)) ∧ t 15 = 1 ∨ ¬ (∀ i < M, ¬ Good (fs i)) ∧ t 15 = 0 := by
  have hlen := length_le R
  have hstart := R.start
  have hstop := R.stop
  have hne : ∀ c ≤ 16, ¬ B = c := by omega
  have hB1 : ∀ c ≤ 16, ¬ B + 3 + M = c := by omega
  refine (Spec.seq (Q := fun t ↦ t 0 = B ∧ t 1 = ad 0 ∧ t 2 = N ∧ t 3 = 0 ∧ t 4 = 0 ∧ t 5 = D ∧
    ∀ x, 16 < x → t x = u x) (Spec.of_loopFree rfl ?_) ?_).mono (b := initRules.size +
      (19 * N + 2 + (3 + ((round.size + 3) * (2 * (D - ad 0)) + 2 + (initFinals.size +
        ((checkFinal.size + 3) * M + 2))))))
      ?_ (fun _ h ↦ h)
  · have hv : ∀ x, initRules.eval u x =
        if x = 4 then 0 else if x = 3 then 0 else if x = 1 then B + 4 + M else if x = 2 then N else
        if x = 5 then D else u x := by
      intro x
      have hN' : u (B + 2 + M + 1) = N := by rw [← hN]; congr 1; omega
      have hB2 : ∀ c ≤ 16, ¬ B + 2 + M + 1 = c := by omega
      simp [initRules, block, eval, dest, res, bump, Function.update_apply, h₀, hne, hM, hD, hB2,
        hN']
      split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [hv]; simp [h₀]
    · rw [hv, had]; simp
    · rw [hv]; simp
    · rw [hv]; simp
    · rw [hv]; simp
    · rw [hv]; simp
    · have : ∀ c ≤ 16, ¬ x = c := by omega
      rw [hv]; simp [this]
  · rintro s ⟨s₀, s₁, s₂, s₃, s₄, s₅, hs⟩
    refine (spec_pushRules R (s₀.trans h₀.symm) s₁ s₂ s₃ s₄ s₅ hs).seq ?_
    rintro s ⟨s₀, s₄, s₅, hc, hs⟩
    refine (Spec.of_loopFree (c := set (.dir 13) (.dir 3) [(true, .dir 4)]) rfl
      (Q := fun t ↦ t 13 = t 3 + t 4 ∧ ∀ x, x ≠ 13 → t x = s x) ?_).seq ?_
    · exact ⟨by simp [eval, dest, res, bump], fun x hx ↦ by simp [eval, dest, hx]⟩
    rintro t ⟨t₁₃, ht⟩
    have hrem : ∀ j < N, t (ad j + 1) = n j := fun j hj ↦ by
      have := R.start_le hj.le
      rw [ht _ (by omega), hs _ (by omega) fun i hi ↦ (R.ad_ne_succ hi hj).symm, R.arity j hj]
    have htable : ∀ x, D ≤ x → t x = 0 := fun x hx ↦ by
      rw [ht _ (by omega), hs _ (by omega) fun i hi ↦ by have := R.le_stop hi; omega, R.zero x hx]
    have I : Inv u N D ad n tg ch Good t (fun _ ↦ .stack) (List.range N).reverse []
        (fun _ ↦ []) := by
      refine ⟨(ht 0 (by simp)).trans s₀, (ht 5 (by simp)).trans s₅, t₁₃, fun x hx _ hxj ↦ ?_,
        ?_, (ht 4 (by simp)).trans s₄, fun q ↦ htable _ (by omega), fun j ↦ by simp,
        fun j ↦ by simp, fun q j ↦ by simp, List.nodup_reverse.mpr List.nodup_range,
        List.nodup_nil, fun _ ↦ List.nodup_nil, fun j hj ↦ (hrem j hj).le, fun j hj _ i hi hi' ↦ ?_,
        fun j _ q hq ↦ by simp at hq, fun j _ hj ↦ by simp at hj,
        fun q hq ↦ absurd (htable _ (by omega)) hq⟩
      · rw [ht _ (by omega), hs x hx fun j hj ↦ (hxj j hj).1]
      · rw [ht 3 (by simp)]
        refine hc.congr fun j hj ↦ ht _ ?_
        have := R.start_le (show j ≤ N by have := List.mem_range.mp (List.mem_reverse.mp hj); omega)
        omega
      · rw [hrem j hj] at hi
        omega
    refine ((spec_rounds R hGood I).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (rounds_le R hrem)) 2) fun _ h ↦ h).seq ?_
    rintro v ⟨v₀, v₅, hv, hgood, hclosed⟩
    have hmark : ∀ q, v (D + 2 * q) ≠ 0 ↔ Good q := fun q ↦
      ⟨hgood q, hleast (fun q ↦ v (D + 2 * q) ≠ 0) hclosed q⟩
    have hvu : ∀ x, 16 < x → x < ad 0 → v x = u x := fun x hx hx' ↦
      hv x hx (by omega) fun j hj ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · omega
        · have := R.lt h hj.le
          omega
    refine (Spec.of_loopFree rfl (Q := fun t ↦ t 1 = B + 3 ∧ t 2 = M ∧ t 5 = D ∧ t 15 = 1 ∧
      ∀ x, 16 < x → t x = v x) ?_).seq ?_
    · have hw : ∀ x, initFinals.eval v x =
          if x = 15 then 1 else if x = 1 then B + 3 else if x = 2 then M else v x := by
        intro x
        have hM' : v (B + 2) = M := by rw [hvu _ (by omega) (by omega), hM]
        simp [initFinals, block, eval, dest, res, bump, Function.update_apply, v₀, h₀, hM']
        split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [hw]; simp
      · rw [hw]; simp
      · rw [hw]; simp [v₅]
      · rw [hw]; simp
      · have : ∀ c ≤ 16, ¬ x = c := by omega
        rw [hw]; simp [this]
    rintro t ⟨t₁, t₂, t₅, t₁₅, ht⟩
    refine (spec_checkFinals (fs := fs) (by omega) (by omega) (fun i hi ↦ ?_) t₁ t₂ t₅ t₁₅).mono
      le_rfl fun t' ht' ↦ ?_
    · rw [ht _ (by omega), hvu _ (by omega) (by omega), hfs i hi]
    · have hiff : (∀ i < M, t (D + 2 * fs i) = 0) ↔ ∀ i < M, ¬ Good (fs i) :=
        forall₂_congr fun i _ ↦ by rw [← hmark, not_not, ht _ (by omega)]
      rwa [hiff] at ht'
  · have h₁ : round.size = 71 := rfl
    have h₂ : checkFinal.size = 17 := rfl
    have h₃ : initRules.size = 22 := rfl
    have h₄ : initFinals.size = 10 := rfl
    rw [h₁, h₂, h₃, h₄]
    omega

end Rules

end EmptinessTime

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

namespace BottomUpTreeAutomaton

universe v

/-- **Emptiness of tree automata in linear time.** There are a program of the random-access machine
`Cslib.Decidability.ramExecN` and a constant `C` with the following property. For every finite
ranked alphabet with `k` symbols, numbered by `e`, and every bottom-up finite tree automaton over
it with states `0, …, m - 1`, given by a list of final states and a list of transition rules, the
program decides whether the language of the automaton is empty: started on the words `w` of the
automaton, it halts within `C * (w.length + 1)` steps with `1` in the accumulator if the automaton
accepts no ground term and with `0` if it accepts one. The machine has unit-cost instructions,
direct and indirect addressing, addition and truncated subtraction, and natural numbers in its
registers. The program and the constant do not depend on the alphabet or the automaton. By
`Cslib.Automata.length_automatonWords`, the number of words is `4` plus the number of listed final
states plus `n + 3` for each listed rule with an `n`-ary symbol.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.7.4,
<https://inria.hal.science/hal-03367725> (not read; unverified). The machine and the input words
are chosen here. -/
theorem exists_ramAnswersWithin_language_eq_empty :
    ∃ (prog : List RAMInstr) (C : ℕ), ∀ (L : Language.{0, v}) [Finite (Symbol L)] (k m : ℕ)
      (e : Symbol L ≃ Fin k) (finals : List (Fin m)) (rules : List (TransitionRule L (Fin m))),
      RAMAnswersWithin prog (automatonWords e finals rules) ((ofRules finals rules).language = ∅)
        (C * ((automatonWords e finals rules).length + 1)) := by
  refine ⟨(seq (relocate 16) EmptinessTime.markAndCheck).compile 0 ++ [.load (.dir 15)], 214, ?_⟩
  intro L _ k m e finals rules
  obtain ⟨w, hw⟩ : ∃ w, w = automatonWords e finals rules := ⟨_, rfl⟩
  have hlen := length_automatonWords e finals rules
  obtain ⟨hw₁, hw₂, hw₃, hw₄, hw₅, -⟩ := getD_automatonWords_append e finals rules []
  rw [List.append_nil] at hw₁ hw₂ hw₃ hw₄ hw₅
  rw [← hw] at hlen hw₁ hw₂ hw₃ hw₄ hw₅ ⊢
  let Q : ℕ → Prop := fun q ↦
    ∃ (h : q < m) (t : L.Term Empty), ⟨q, h⟩ ∈ (ofRules finals rules).rootStates t
  have hempty : (∀ i < finals.length, ¬ Q (w.getD (3 + i) 0)) ↔
      (ofRules finals rules).language = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h t ht
      obtain ⟨q, hq, hqt⟩ := (mem_language_iff_exists_mem_rootStates _ t).mp ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show q ∈ finals from hq)
      exact h i hi (hw₃ i hi ▸ ⟨finals[i].isLt, t, hqt⟩)
    · rintro h i hi hQ
      rw [hw₃ i hi] at hQ
      obtain ⟨_, t, ht⟩ := hQ
      exact h t ((mem_language_iff_exists_mem_rootStates _ t).mpr
        ⟨finals[i], List.getElem_mem hi, ht⟩)
  suffices h : Spec (seq (relocate 16) EmptinessTime.markAndCheck) (ramInit (w.length :: w)).regs
      (14 * w.length + 5 * 16 + 13 + (200 * w.length + 100)) fun s ↦
        (ofRules finals rules).language = ∅ ∧ s 15 = 1 ∨
          ¬ (ofRules finals rules).language = ∅ ∧ s 15 = 0 by
    obtain ⟨t, ht, h⟩ := h.ramAnswersWithin
    exact ⟨t, by omega, h⟩
  refine (spec_relocate (by omega) w).seq ?_
  rintro u ⟨h₀, hu⟩
  generalize hB : w.length + 16 + 1 = B at *
  rw [← hempty]
  have hR : EmptinessTime.Rules u rules.length (B + w.length)
      (fun j ↦ B + (4 + finals.length + ruleOffset rules j)) (ruleWord e rules · 1)
      (ruleWord e rules · 2) (fun j i ↦ ruleWord e rules j (3 + i)) := by
    refine ⟨by omega, fun j hj ↦ ?_, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj i hi ↦ ?_,
      fun x hx ↦ ?_⟩
    · rw [ruleOffset_succ rules hj, ruleWord_one e rules hj]
      omega
    · rw [add_assoc, hu, hw₅ j hj 1 (by omega)]
    · rw [add_assoc, hu, hw₅ j hj 2 (by omega)]
    · rw [ruleWord_one e rules hj] at hi
      rw [add_assoc, add_assoc, hu, hw₅ j hj (3 + i) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, x = B + i := ⟨x - B, by omega⟩
      rw [hu, List.getD_eq_default _ _ (by omega)]
  refine (EmptinessTime.spec_decide (B := B) (M := finals.length) (fs := fun i ↦ w.getD (3 + i) 0)
    (Good := Q) hR h₀ (by omega) (by omega) (by rw [hu, hw₂]) (fun i hi ↦ by rw [add_assoc, hu])
    (by rw [add_assoc, hu, hw₄]) (by simp [ruleOffset, add_assoc]) ?_ ?_).mono (by omega)
    (fun _ h ↦ h)
  · intro j hj hch
    rw [ruleWord_two e rules hj]
    have hts : ∀ i : Fin rules[j].arity, ∃ t : L.Term Empty,
        rules[j].source i ∈ (ofRules finals rules).rootStates t := fun i ↦ by
      have h := hch i (by rw [ruleWord_one e rules hj]; exact i.isLt)
      rw [ruleWord_add_three e rules hj i.isLt] at h
      obtain ⟨_, t, ht⟩ := h
      exact ⟨t, ht⟩
    choose ts hts using hts
    exact ⟨rules[j].target.isLt, .func rules[j].symbol ts, (mem_rootStates_func _ _ _ _).mpr
      ⟨rules[j].source, List.getElem_mem hj, hts⟩⟩
  · rintro P hP q ⟨hq, t, ht⟩
    have key : ∀ (t : L.Term Empty) (q : Fin m), q ∈ (ofRules finals rules).rootStates t →
        P q := by
      intro t
      induction t with
      | var x => exact x.elim
      | func f ts ih =>
        intro q hq
        obtain ⟨qs, hs, hc⟩ := (mem_rootStates_func _ f ts q).mp hq
        obtain ⟨j, hj, hr⟩ := List.getElem_of_mem (show (⟨_, f, qs, q⟩ : TransitionRule L (Fin m)) ∈
          rules from hs)
        have hsource : ∀ r : TransitionRule L (Fin m), r = ⟨_, f, qs, q⟩ →
            ∀ i : Fin r.arity, P (r.source i) := by
          rintro _ rfl i
          exact ih i _ (hc i)
        have := hP j hj fun i hi ↦ by
          rw [ruleWord_one e rules hj] at hi
          rw [ruleWord_add_three e rules hj hi]
          exact hsource _ hr _
        rw [ruleWord_two e rules hj, hr] at this
        exact this
    exact key t _ ht

end BottomUpTreeAutomaton

end Cslib.Automata
