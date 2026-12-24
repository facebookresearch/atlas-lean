/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM
public import Mathlib.Data.Finset.Card

/-!
# Memory words used by a run of the unit-cost real RAM

`Cslib.Computability.RealExpRAM.run` executes a program on a memory of real-valued words. This
file measures the memory that a run uses by the set of the words that its executed instructions
read or write, `Cslib.Computability.RealExpRAM.usedWords`, and bounds its size by $3t$ for a budget
of $t$ instructions, `Cslib.Computability.RealExpRAM.card_usedWords_le`.

## Main definitions

* `usedWords`: the memory words read or written by a run.

## Main results

* `card_usedWords_le`: a run with a budget of $t$ instructions uses at most $3t$ memory words.
-/

@[expose] public section

namespace Cslib.Computability.RealExpRAM

-- The recursion of `Cslib.Computability.RealExpRAM.run`, collecting the words that each executed
-- instruction reads or writes instead of the final memory.
/-- **Memory words used by a run.** A program of the unit-cost real RAM is a list of instructions
acting on memory words indexed by the natural numbers and holding real numbers. Started at
instruction $p$ on the memory $\mathit{mem}$ with a budget of $t$ instructions, it executes
instructions as `Cslib.Computability.RealExpRAM.run` does. This is the finite set of the memory
words that the executed instructions read or write:

* `literal d k` writes word $d$;
* `read d a` reads word $a$ and, when word $a$ holds a natural number $m$, reads word $m$ and writes
  word $d$;
* `write a b` reads word $a$ and, when word $a$ holds a natural number $m$, reads word $b$ and
  writes word $m$;
* `add d a b`, `sub d a b`, `mul d a b` and `div d a b` read words $a$ and $b$ and write word $d$;
* `exp d a` reads word $a$ and writes word $d$;
* `branchLE a b yes no` reads words $a$ and $b$;
* `halt` reads and writes no word.

The run stops after `halt`, at an instruction index outside the program, after a `read` or `write`
through a word that does not hold a natural number, or when the budget is used up; with a budget of
$0$ instructions no word is used. The instructions themselves are not memory words.

Source: derived here. -/
noncomputable def usedWords (code : List Instruction) : ℕ → ℕ → (ℕ → ℝ) → Finset ℕ
  | 0, _, _ => ∅
  | fuel + 1, pc, mem =>
    let next := fun m => usedWords code fuel (pc + 1) m
    match code[pc]? with
    | none => ∅
    | some .halt => ∅
    | some (.literal d k) => insert d (next (Function.update mem d k))
    | some (.read d a) => if mem a = (⌊mem a⌋₊ : ℕ) then
        {a, ⌊mem a⌋₊, d} ∪ next (Function.update mem d (mem ⌊mem a⌋₊)) else {a}
    | some (.write a b) => if mem a = (⌊mem a⌋₊ : ℕ) then
        {a, b, ⌊mem a⌋₊} ∪ next (Function.update mem ⌊mem a⌋₊ (mem b)) else {a}
    | some (.add d a b) => {a, b, d} ∪ next (Function.update mem d (mem a + mem b))
    | some (.sub d a b) => {a, b, d} ∪ next (Function.update mem d (mem a - mem b))
    | some (.mul d a b) => {a, b, d} ∪ next (Function.update mem d (mem a * mem b))
    | some (.div d a b) => {a, b, d} ∪ next (Function.update mem d (mem a / mem b))
    | some (.exp d a) => {a, d} ∪ next (Function.update mem d (Real.exp (mem a)))
    | some (.branchLE a b yes no) =>
        {a, b} ∪ usedWords code fuel (if mem a ≤ mem b then yes else no) mem

/-- **A run with a budget of $t$ instructions uses at most $3t$ memory words.** For every program
of the unit-cost real RAM, every start instruction $p$, every memory and every budget of $t$
instructions, the memory words that the executed instructions read or write, in the sense of
`usedWords`, are at most $3t$ in number.

Source: derived here. -/
theorem card_usedWords_le (code : List Instruction) :
    ∀ (fuel pc : ℕ) (mem : ℕ → ℝ), (usedWords code fuel pc mem).card ≤ 3 * fuel
  | 0, _, _ => by simp [usedWords]
  | fuel + 1, pc, mem => by
    have ih := fun pc mem => card_usedWords_le code fuel pc mem
    have h3 : 3 * (fuel + 1) = 3 + 3 * fuel := by ring
    rw [h3]
    rcases hc : code[pc]? with _ | i
    · simp [usedWords, hc]
    · cases i with
      | halt => simp [usedWords, hc]
      | literal d k =>
        simp only [usedWords, hc]
        have := ih (pc + 1) (Function.update mem d k)
        exact (Finset.card_insert_le _ _).trans (by omega)
      | read d a =>
        simp only [usedWords, hc]
        split_ifs
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
        · simp only [Finset.card_singleton]
          omega
      | write a b =>
        simp only [usedWords, hc]
        split_ifs
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
        · simp only [Finset.card_singleton]
          omega
      | add d a b =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
      | sub d a b =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
      | mul d a b =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
      | div d a b =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three (ih _ _))
      | exp d a =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_le_two.trans (by norm_num)) (ih _ _))
      | branchLE a b yes no =>
        simp only [usedWords, hc]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_le_two.trans (by norm_num)) (ih _ _))

end Cslib.Computability.RealExpRAM
