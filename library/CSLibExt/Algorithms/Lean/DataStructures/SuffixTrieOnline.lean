/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import MathlibExt.ComputerScience.SuffixTrie
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Output-sensitive online construction of the suffix trie

Ukkonen's suffix-trie algorithm as a program for the word RAM of
`Cslib.Computability.Machines.WordRAM`, over the alphabet `Fin σ`, with its exact instruction
count. The states and links are those of `Cslib.Algorithms.Lean.SuffixTrie`.

**The algorithm.** To append a letter `a` to the scanned prefix `P`, visit the suffixes of `P`
from longest to shortest along suffix links. While the visited state has no arc labelled `a`,
create the target state and that arc, and let the state created before it link to the new one. The
first existing arc labelled `a`, or the auxiliary state that follows the root, ends the phase: the
state created last links to the target of that arc, or to the root. After the last letter, mark
the states on the suffix-link path from the full string to the root.

**The memory.** Cell `0` holds the length `n` of the text and cells `1` to `n` its letters. Each
state has a block of `σ + 2` cells after the input: its suffix link, its final-state mark and one
cell for each letter. A link or an arc is the address of the target's block; `0` stands for the
auxiliary state in a link cell and for a missing arc in an arc cell. The blocks are consecutive, in
the order in which the states are created.

**Main results.**

* `suffixTrie_online_output_sensitive`: correctness after every prefix, the exact number of
  instructions, its proportionality to the number of states, and the size of the trie.
* `card_state_le_of_storesTrie`: every program that writes the trie in this form needs at least one
  instruction for each non-root state.

## References

* E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14 (1995), 249–260, §2,
  Algorithm 1 and Theorem 1, https://doi.org/10.1007/BF01206331 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTrie.Online

open Cslib.Computability.Machines
open Cslib.Computability.Machines.WordRAM (Instruction)

/-! ### The order in which the states are created -/

variable {α : Type*}

private theorem infix_concat_iff_exists (T x : List α) (a : α) :
    x <:+: T ++ [a] ↔ x <:+: T ∨ ∃ y, y <:+ T ∧ x = y ++ [a] := by
  rw [List.infix_concat_iff, List.suffix_concat_iff]
  constructor
  · rintro ((rfl | ⟨y, rfl, hy⟩) | h)
    · exact .inl List.nil_infix
    · exact .inr ⟨y, hy, rfl⟩
    · exact .inl h
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact .inr h
    · exact .inl (.inr ⟨y, rfl, hy⟩)

private theorem extension_infix_of_suffix {T x y : List α} {a : α} (hyx : y <:+ x)
    (h : x ++ [a] <:+: T) : y ++ [a] <:+: T := by
  obtain ⟨u, rfl⟩ := hyx
  rw [List.append_assoc] at h
  exact (List.suffix_append u (y ++ [a])).isInfix.trans h

variable [DecidableEq α]

/-- **States created when a letter is appended.** The strings `x ++ [a]`, for the suffixes `x` of
`T` from longest to shortest, up to but not including the first one that is a substring of `T`;
all of them if none is. -/
def newLabels (T : List α) (a : α) : List (List α) :=
  (T.tails.takeWhile fun x => decide (¬ x ++ [a] <:+: T)).map (· ++ [a])

/-- The strings created while the letters of the second list are appended, one at a time, to the
string `P`: the concatenation of the lists `newLabels` of the successive steps. -/
def creationOrderFrom (P : List α) : List α → List (List α)
  | [] => []
  | a :: U => newLabels P a ++ creationOrderFrom (P ++ [a]) U

/-- **Creation order of the suffix-trie states.** The empty string, followed by the strings created
while the letters of `T` are appended one at a time to the empty string. -/
def creationOrder (T : List α) : List (List α) := [] :: creationOrderFrom [] T

private theorem mem_takeWhile_tails (T : List α) (a : α) (U x : List α) :
    x ∈ U.tails.takeWhile (fun x => decide (¬ x ++ [a] <:+: T)) ↔
      x <:+ U ∧ ¬ x ++ [a] <:+: T := by
  induction U with
  | nil =>
    rw [List.tails]
    by_cases h : [] ++ [a] <:+: T
    · rw [List.takeWhile_cons_of_neg (by simpa using h)]
      simp only [List.not_mem_nil, false_iff, not_and, not_not]
      exact fun hx => extension_infix_of_suffix hx h
    · rw [List.takeWhile_cons_of_pos (by simpa using h), List.takeWhile_nil, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨List.suffix_rfl, h⟩
      · exact fun hx => List.suffix_nil.1 hx.1
  | cons b U ih =>
    rw [List.tails_cons]
    by_cases h : b :: U ++ [a] <:+: T
    · rw [List.takeWhile_cons_of_neg (by simpa using h)]
      simp only [List.not_mem_nil, false_iff, not_and, not_not]
      exact fun hx => extension_infix_of_suffix hx h
    · rw [List.takeWhile_cons_of_pos (by simpa using h), List.mem_cons, ih, List.suffix_cons_iff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, h⟩
        · exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩

/-- For a list `T` and a letter `a` of a type with decidable equality, the strings `newLabels T a`
are exactly the substrings of `T ++ [a]` that are not substrings of `T`. -/
theorem mem_newLabels (T x : List α) (a : α) :
    x ∈ newLabels T a ↔ x <:+: T ++ [a] ∧ ¬ x <:+: T := by
  rw [infix_concat_iff_exists]
  simp only [newLabels, List.mem_map, mem_takeWhile_tails]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨.inr ⟨y, h1, rfl⟩, h2⟩
  · rintro ⟨h | ⟨y, h1, rfl⟩, h2⟩
    · exact absurd h h2
    · exact ⟨y, ⟨h1, h2⟩, rfl⟩

omit [DecidableEq α] in
private theorem nodup_tails (U : List α) : U.tails.Nodup := by
  induction U with
  | nil => simp
  | cons b U ih =>
    rw [List.tails_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih⟩
    have := ((List.mem_tails _ _).1 h).length_le
    simp at this

private theorem nodup_newLabels (T : List α) (a : α) : (newLabels T a).Nodup :=
  ((nodup_tails T).sublist (List.takeWhile_sublist _)).map (List.append_left_injective [a])

private theorem length_newLabels_le (T : List α) (a : α) :
    (newLabels T a).length ≤ T.length + 1 := by
  rw [newLabels, List.length_map]
  exact (List.takeWhile_sublist _).length_le.trans (by simp)

private theorem creationOrderFrom_append (P U V : List α) :
    creationOrderFrom P (U ++ V) = creationOrderFrom P U ++ creationOrderFrom (P ++ U) V := by
  induction U generalizing P with
  | nil => simp [creationOrderFrom]
  | cons b U ih => simp [creationOrderFrom, ih]

private theorem creationOrder_append (T U : List α) :
    creationOrder (T ++ U) = creationOrder T ++ creationOrderFrom T U := by
  simp [creationOrder, creationOrderFrom_append]

/-- For a list `T` and a letter `a` of a type with decidable equality, appending `a` to `T` keeps
the created strings and adds `newLabels T a` after them. -/
theorem creationOrder_concat (T : List α) (a : α) :
    creationOrder (T ++ [a]) = creationOrder T ++ newLabels T a := by
  simp [creationOrder_append, creationOrderFrom]

/-- For a list `T` over a type with decidable equality, the strings in `creationOrder T` are exactly
the substrings of `T`. -/
theorem mem_creationOrder (T x : List α) : x ∈ creationOrder T ↔ x <:+: T := by
  induction T using List.reverseRecOn generalizing x with
  | nil => simp [creationOrder, creationOrderFrom]
  | append_singleton T a ih =>
    rw [creationOrder_concat, List.mem_append, ih, mem_newLabels]
    constructor
    · rintro (h | h)
      · exact h.trans (List.prefix_append T [a]).isInfix
      · exact h.1
    · intro h
      by_cases hx : x <:+: T
      · exact .inl hx
      · exact .inr ⟨h, hx⟩

/-- For a list `T` over a type with decidable equality, no string occurs twice in
`creationOrder T`. -/
theorem nodup_creationOrder (T : List α) : (creationOrder T).Nodup := by
  induction T using List.reverseRecOn with
  | nil => simp [creationOrder, creationOrderFrom]
  | append_singleton T a ih =>
    rw [creationOrder_concat, List.nodup_append]
    refine ⟨ih, nodup_newLabels T a, ?_⟩
    rintro x hx y hy rfl
    exact ((mem_newLabels T x a).1 hy).2 ((mem_creationOrder T x).1 hx)

/-- For a list `T` over a type with decidable equality, `creationOrder T` has as many entries as the
suffix trie of `T` has states, the root included. -/
theorem length_creationOrder (T : List α) : (creationOrder T).length = Nat.card (State T) := by
  rw [← List.toFinset_card_of_nodup (nodup_creationOrder T)]
  exact (Nat.subtype_card _ fun x => by rw [List.mem_toFinset, mem_creationOrder]).symm

omit [DecidableEq α] in
/-- For every list `T` of length `n`, the suffix trie of `T` has at most `n (n + 1) / 2 + 1` states,
the root included. -/
theorem card_state_le (T : List α) :
    Nat.card (State T) ≤ T.length * (T.length + 1) / 2 + 1 := by
  classical
  rw [← length_creationOrder]
  induction T using List.reverseRecOn with
  | nil => simp [creationOrder, creationOrderFrom]
  | append_singleton T a ih =>
    rw [creationOrder_concat, List.length_append, List.length_append]
    have h := length_newLabels_le T a
    have e : (T.length + 1) * (T.length + 1 + 1) / 2 =
        T.length * (T.length + 1) / 2 + (T.length + 1) := by
      rw [show (T.length + 1) * (T.length + 1 + 1) =
        T.length * (T.length + 1) + (T.length + 1) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]
    simp only [List.length_singleton]
    omega

omit [DecidableEq α] in
/-- For every list `T`, the suffix trie of `T` has more states, the root included, than `T` has
entries. -/
theorem length_lt_card_state (T : List α) : T.length < Nat.card (State T) := by
  classical
  rw [← length_creationOrder]
  induction T using List.reverseRecOn with
  | nil => simp [creationOrder]
  | append_singleton T a ih =>
    have h : 0 < (newLabels T a).length := by
      refine List.length_pos_of_mem (a := T ++ [a]) ((mem_newLabels T _ a).2 ⟨List.infix_rfl, ?_⟩)
      intro h
      simpa using h.length_le
    rw [creationOrder_concat, List.length_append, List.length_append, List.length_singleton]
    omega

omit [DecidableEq α] in
private theorem replicate_append_replicate_infix (a b : α) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    List.replicate i a ++ List.replicate j b <:+: List.replicate k a ++ List.replicate k b := by
  refine ⟨List.replicate (k - i) a, List.replicate (k - j) b, ?_⟩
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate _ a),
    List.replicate_append_replicate, List.replicate_append_replicate]
  congr 2 <;> omega

omit [DecidableEq α] in
private theorem replicate_append_replicate_injective {a b : α} (hab : a ≠ b) :
    Function.Injective fun p : ℕ × ℕ => List.replicate p.1 a ++ List.replicate p.2 b := by
  classical
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 := congrArg (List.count a) h
  have h2 := congrArg (List.count b) h
  simp only [List.count_append, List.count_replicate_self, List.count_replicate, beq_iff_eq, hab,
    hab.symm, ite_false, Nat.add_zero, Nat.zero_add] at h1 h2
  rw [h1, h2]

omit [DecidableEq α] in
private theorem sq_le_card_state {a b : α} (hab : a ≠ b) (k : ℕ) :
    k * k ≤ Nat.card (State (List.replicate k a ++ List.replicate k b)) := by
  have : Finite (State (List.replicate k a ++ List.replicate k b)) :=
    (suffixTrie_specification _).1
  let f (p : Fin k × Fin k) : State (List.replicate k a ++ List.replicate k b) :=
    ⟨List.replicate (p.1 + 1) a ++ List.replicate (p.2 + 1) b,
      replicate_append_replicate_infix a b p.1.2 p.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' := replicate_append_replicate_injective hab (a₁ := (i + 1, j + 1))
      (a₂ := (i' + 1, j' + 1)) (congrArg Subtype.val h)
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h'
    exact Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)
  simpa using Nat.card_le_card_of_injective f hf

omit [DecidableEq α] in
/-- For every list `T`, the accepting states of the suffix trie of `T` are exactly the states
reached from the state of the full string `T` by zero or more suffix links. -/
theorem mem_accept_iff_reflTransGen_suffixLink (T : List α) (s : State T) :
    s ∈ (automaton T).accept ↔
      Relation.ReflTransGen (SuffixLink T) ⟨T, List.infix_rfl⟩ s := by
  constructor
  · intro hs
    have key : ∀ (x : List α) (hx : x <:+: T), s.val <:+ x →
        Relation.ReflTransGen (SuffixLink T) ⟨x, hx⟩ s := by
      intro x
      induction x with
      | nil =>
        intro hx hsx
        have : s = ⟨[], hx⟩ := Subtype.ext (List.suffix_nil.1 hsx)
        rw [this]
        exact .refl
      | cons b x ih =>
        intro hx hsx
        rcases List.suffix_cons_iff.1 hsx with he | hsx
        · have : s = ⟨b :: x, hx⟩ := Subtype.ext he
          rw [this]
          exact .refl
        · exact .head (b := ⟨x, (List.suffix_cons b x).isInfix.trans hx⟩) ⟨b, rfl⟩ (ih _ hsx)
    exact key T List.infix_rfl hs
  · intro h
    change s.val <:+ T
    induction h with
    | refl => exact List.suffix_rfl
    | tail _ hst ih =>
      obtain ⟨b, hb⟩ := hst
      rw [hb] at ih
      exact (List.suffix_cons b _).trans ih

/-! ### The program -/

/-- **Partial execution of a word-RAM program.** The state after exactly `t` successful
instructions, or no result if the program counter is outside the instruction list before one of
them or a memory access fails. Unlike `WordRAM.runExact`, it does not ask that the counter has left
the list after the `t` instructions. -/
def runFor {w S : ℕ} (program : List Instruction) :
    ℕ → WordRAM.State w S → Option (WordRAM.State w S)
  | 0, s => some s
  | t + 1, s => program[s.pc]?.bind fun i => (WordRAM.step i s).bind (runFor program t)

/-- **The online suffix-trie program.** The word-RAM program for `σ` letters. It expects the length
of the text in cell `0`, then the letters. Its registers hold: `1` and `12` the numbers one and
two; `2` the block size `σ + 2`; `3` the address of the root's block, just after the input; `4` the
address of the next letter; `5` the address of the state of the scanned prefix; `6` the first
unused address; `7` the address of the visited state; `8` the address of the link cell to fill
next, which is cell `0` until a phase has created a state, so that cell `0` receives the address of
the first one; `9` the letter plus two; `10` and `11` scratch values. Register `0` stays zero.

The auxiliary state has address zero and no block. When it is visited, the target of its arc is
the root. That instruction appears three times so that both ways of ending a phase take equally
many steps. -/
def onlineProgram (σ : ℕ) : List Instruction :=
  [ -- 0: set up the registers; the root's block is all zero
    .load 3 0, .literal 1 1, .literal 2 (σ + 2), .compute 3 .add 3 1,
    .compute 4 .add 0 1, .compute 5 .add 3 0, .compute 6 .add 3 2, .literal 12 2,
    -- 8: at the end of the input go to 31, else read a letter and visit the scanned prefix
    .compute 10 .eq 4 3, .branch 10 10 31, .load 9 4, .compute 9 .add 9 12,
    .compute 4 .add 4 1, .compute 7 .add 5 0, .literal 8 0,
    -- 15: at the auxiliary state go to 25; if the arc exists go to 28
    .branch 7 25 16, .compute 11 .add 7 9, .load 10 11, .branch 10 19 28,
    -- 19: create a state, its incoming arc and the link to it, then follow the suffix link
    .store 11 6, .store 8 6, .compute 8 .add 6 0, .compute 6 .add 6 2, .load 7 7,
    .branch 0 15 15,
    -- 25: the auxiliary state's arcs lead to the root
    .compute 10 .add 3 0, .compute 10 .add 3 0, .compute 10 .add 3 0,
    -- 28: fill the last link; the first created state is the new scanned prefix
    .store 8 10, .load 5 0, .branch 0 8 8,
    -- 31: mark the state and follow its link, up to the root
    .compute 10 .add 5 1, .store 10 1, .load 5 5, .branch 5 35 31 ]

/-! ### Execution on natural numbers

A shadow of the word RAM whose registers and cells hold natural numbers. It refuses every operation
whose word-RAM counterpart could depend on the reduction modulo `2 ^ w`. -/

/-- A program counter, registers and memory over the natural numbers. -/
private structure NatConf where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- One instruction over the natural numbers, for memory size `S`; no result where an address or a
tested value is not below `S`, or for operations other than addition and equality. -/
private def natStep (S : ℕ) (i : Instruction) (c : NatConf) : Option NatConf :=
  match i with
  | .literal d v => some ⟨c.pc + 1, Function.update c.reg d v, c.mem⟩
  | .compute d .add a b => some ⟨c.pc + 1, Function.update c.reg d (c.reg a + c.reg b), c.mem⟩
  | .compute d .eq a b =>
    if c.reg a < S ∧ c.reg b < S then
      some ⟨c.pc + 1, Function.update c.reg d (if c.reg a = c.reg b then 1 else 0), c.mem⟩
    else none
  | .load d a =>
    if c.reg a < S then some ⟨c.pc + 1, Function.update c.reg d (c.mem (c.reg a)), c.mem⟩
    else none
  | .store a v =>
    if c.reg a < S then some ⟨c.pc + 1, c.reg, Function.update c.mem (c.reg a) (c.reg v)⟩
    else none
  | .branch r z nz =>
    if c.reg r < S then some ⟨if c.reg r = 0 then z else nz, c.reg, c.mem⟩ else none
  | _ => none

private def natRun (S : ℕ) (program : List Instruction) : ℕ → NatConf → Option NatConf
  | 0, c => some c
  | t + 1, c => program[c.pc]?.bind fun i => (natStep S i c).bind (natRun S program t)

private theorem natRun_trans {S : ℕ} {program : List Instruction} {t u : ℕ} {c d e : NatConf}
    (h : natRun S program t c = some d) (h' : natRun S program u d = some e) :
    natRun S program (t + u) c = some e := by
  induction t generalizing c with
  | zero => simp only [natRun, Option.some.injEq] at h; subst h; simpa using h'
  | succ t ih =>
    rw [Nat.add_right_comm, natRun]
    simp only [natRun, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨i, hi, c', hc, h⟩ := h
    exact ⟨i, hi, c', hc, ih h⟩

/-- The words of `s` are the numbers of `c` modulo `2 ^ w`, and the program counters agree. -/
private structure Sim {w S : ℕ} (s : WordRAM.State w S) (c : NatConf) : Prop where
  pc : s.pc = c.pc
  reg : ∀ i, s.reg i = BitVec.ofNat w (c.reg i)
  mem : ∀ a : Fin S, s.mem a = BitVec.ofNat w (c.mem a)

private theorem Sim.toNat_reg {w S : ℕ} (hS : S ≤ 2 ^ w) {s : WordRAM.State w S} {c : NatConf}
    (h : Sim s c) {r : ℕ} (hr : c.reg r < S) : (s.reg r).toNat = c.reg r := by
  rw [h.reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hr.trans_le hS)]

private theorem Sim.update {w S : ℕ} {s : WordRAM.State w S} {c : NatConf} (h : Sim s c)
    {d v : ℕ} {x : BitVec w} (hx : x = BitVec.ofNat w v) :
    Sim { s with pc := s.pc + 1, reg := Function.update s.reg d x }
      ⟨c.pc + 1, Function.update c.reg d v, c.mem⟩ := by
  refine ⟨by rw [h.pc], fun i => ?_, h.mem⟩
  by_cases hi : i = d
  · subst hi; simp [hx]
  · simp [hi, h.reg]

private theorem Sim.step {w S : ℕ} (hS : S ≤ 2 ^ w) {s : WordRAM.State w S} {c c' : NatConf}
    (h : Sim s c) {i : Instruction} (hc : natStep S i c = some c') :
    ∃ s', WordRAM.step i s = some s' ∧ Sim s' c' := by
  cases i with
  | literal d v =>
    simp only [natStep, Option.some.injEq] at hc
    subst hc
    exact ⟨_, WordRAM.step_literal .., h.update rfl⟩
  | compute d op a b =>
    cases op <;> simp only [natStep, reduceCtorEq] at hc
    case add =>
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨_, WordRAM.step_compute .., h.update (by simp [h.reg, BitVec.ofNat_add])⟩
    case eq =>
      split at hc
      case isFalse => simp at hc
      rename_i hb
      simp only [Option.some.injEq] at hc
      subst hc
      refine ⟨_, WordRAM.step_compute .., h.update ?_⟩
      have he : s.reg a = s.reg b ↔ c.reg a = c.reg b := by
        rw [← h.toNat_reg hS hb.1, ← h.toNat_reg hS hb.2, BitVec.toNat_inj]
      rw [WordRAM.Op.eval_eq]
      simp only [he]
      split_ifs <;> rfl
  | load d a =>
    simp only [natStep] at hc
    split_ifs at hc with ha
    simp only [Option.some.injEq] at hc
    subst hc
    have hn := h.toNat_reg hS ha
    refine ⟨_, by rw [WordRAM.step_load, dite_eq_left (by rw [hn]; exact ha)], h.update ?_⟩
    rw [h.mem]
    simp only [hn]
  | store a v =>
    simp only [natStep] at hc
    split_ifs at hc with ha
    simp only [Option.some.injEq] at hc
    subst hc
    have hn := h.toNat_reg hS ha
    have ha' : (s.reg a).toNat < S := by rw [hn]; exact ha
    refine ⟨{ s with pc := s.pc + 1, mem := Function.update s.mem ⟨_, ha'⟩ (s.reg v) },
      by rw [WordRAM.step_store, dite_eq_left ha'], by simp [h.pc], h.reg, fun b => ?_⟩
    by_cases hb : (b : ℕ) = c.reg a
    · have hb' : b = ⟨(s.reg a).toNat, ha'⟩ := Fin.ext (hb.trans hn.symm)
      simp only [hb', Function.update_self, h.reg v, hn]
    · have hb' : b ≠ ⟨(s.reg a).toNat, ha'⟩ := fun e => hb (by rw [e]; exact hn)
      simp only [Function.update_of_ne hb', Function.update_of_ne hb, h.mem]
  | branch r z nz =>
    simp only [natStep] at hc
    split at hc
    case isFalse => simp at hc
    rename_i ha
    simp only [Option.some.injEq] at hc
    subst hc
    have hn := h.toNat_reg hS ha
    have hz : s.reg r = 0 ↔ c.reg r = 0 := by
      rw [← hn]
      exact ⟨fun e => by rw [e]; simp, fun e => BitVec.eq_of_toNat_eq (by simpa using e)⟩
    exact ⟨_, WordRAM.step_branch .., by simp only [hz], h.reg, h.mem⟩

private theorem Sim.run {w S : ℕ} (hS : S ≤ 2 ^ w) {program : List Instruction} {t : ℕ}
    {s : WordRAM.State w S} {c c' : NatConf} (h : Sim s c)
    (hc : natRun S program t c = some c') :
    ∃ s', runFor program t s = some s' ∧ Sim s' c' := by
  induction t generalizing s c with
  | zero =>
    simp only [natRun, Option.some.injEq] at hc
    subst hc
    exact ⟨s, rfl, h⟩
  | succ t ih =>
    simp only [natRun, Option.bind_eq_some_iff] at hc
    obtain ⟨i, hi, d, hd, hc⟩ := hc
    obtain ⟨s₁, hs₁, h₁⟩ := h.step hS hd
    obtain ⟨s', hs', h'⟩ := ih h₁ hc
    exact ⟨s', by simp only [runFor, h.pc, hi, hs₁, Option.bind_some, hs'], h'⟩

private theorem natRun_cons {S t : ℕ} {program : List Instruction} {c c' d : NatConf}
    {i : Instruction} (hi : program[c.pc]? = some i) (hs : natStep S i c = some c')
    (h : natRun S program t c' = some d) : natRun S program (t + 1) c = some d := by
  simp only [natRun, hi, hs, Option.bind_some, h]

section Steps

variable {S pc d a b v x y z nz : ℕ} {R M : ℕ → ℕ}

private theorem st_literal :
    natStep S (.literal d v) ⟨pc, R, M⟩ = some ⟨pc + 1, Function.update R d v, M⟩ := rfl

private theorem st_add (ha : R a = x) (hb : R b = y) :
    natStep S (.compute d .add a b) ⟨pc, R, M⟩ =
      some ⟨pc + 1, Function.update R d (x + y), M⟩ := by
  subst ha hb; rfl

private theorem st_eq (ha : R a = x) (hb : R b = y) (hx : x < S) (hy : y < S) :
    natStep S (.compute d .eq a b) ⟨pc, R, M⟩ =
      some ⟨pc + 1, Function.update R d (if x = y then 1 else 0), M⟩ := by
  subst ha hb; exact ite_eq_left ⟨hx, hy⟩

private theorem st_load (ha : R a = v) (hv : v < S) (hx : M v = x) :
    natStep S (.load d a) ⟨pc, R, M⟩ = some ⟨pc + 1, Function.update R d x, M⟩ := by
  subst ha hx; exact ite_eq_left hv

private theorem st_store (ha : R a = v) (hv : v < S) (hx : R b = x) :
    natStep S (.store a b) ⟨pc, R, M⟩ = some ⟨pc + 1, R, Function.update M v x⟩ := by
  subst ha hx; exact ite_eq_left hv

private theorem st_branch (hr : R a = v) (hv : v < S) :
    natStep S (.branch a z nz) ⟨pc, R, M⟩ = some ⟨if v = 0 then z else nz, R, M⟩ := by
  subst hr; exact ite_eq_left hv

private theorem st_zero (hr : R a = 0) (hS : 0 < S) :
    natStep S (.branch a z nz) ⟨pc, R, M⟩ = some ⟨z, R, M⟩ := st_branch hr hS

private theorem st_pos (hr : R a = v) (hv : v < S) (h0 : v ≠ 0) :
    natStep S (.branch a z nz) ⟨pc, R, M⟩ = some ⟨nz, R, M⟩ := by
  rw [st_branch hr hv, ite_eq_right h0]

end Steps

/-! ### The straight-line parts of the program

Each lemma `run_*` executes the instructions between two loop heads. -/

/-- Registers `0` to `6` and `12` at the heads of the loops of `onlineProgram`. -/
private structure Regs (B k p top free : ℕ) (R : ℕ → ℕ) : Prop where
  r0 : R 0 = 0
  r1 : R 1 = 1
  r2 : R 2 = k
  r3 : R 3 = B
  r4 : R 4 = p
  r5 : R 5 = top
  r6 : R 6 = free
  r12 : R 12 = 2

private theorem run_init {σ S n : ℕ} {M : ℕ → ℕ} (hn : M 0 = n) (hS : 0 < S) :
    ∃ R, natRun S (onlineProgram σ) 8 ⟨0, fun _ => 0, M⟩ = some ⟨8, R, M⟩ ∧
      Regs (n + 1) (σ + 2) 1 (n + 1) (n + 1 + (σ + 2)) R := by
  subst hn
  refine ⟨Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => 0) 3 (M 0)) 1 1) 2 (σ + 2))
      3 (M 0 + 1)) 4 1) 5 (M 0 + 1)) 6 (M 0 + 1 + (σ + 2))) 12 2, ?_, ?_⟩
  · refine natRun_cons rfl (st_load rfl hS rfl) ?_
    refine natRun_cons rfl (st_literal) ?_
    refine natRun_cons rfl (st_literal) ?_
    refine natRun_cons rfl (st_add (x := M 0) (y := 1) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := 0) (y := 1) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := M 0 + 1) (y := 0) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := M 0 + 1) (y := σ + 2) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_literal) ?_
    rfl
  · constructor <;> simp

private theorem run_test {σ S B k p top free : ℕ} {R M : ℕ → ℕ} (h : Regs B k p top free R)
    (hp : p < S) (hB : B < S) (hS : 1 < S) :
    ∃ R', natRun S (onlineProgram σ) 2 ⟨8, R, M⟩ = some ⟨if p = B then 31 else 10, R', M⟩ ∧
      Regs B k p top free R' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h12⟩ := h
  refine ⟨Function.update R 10 (if p = B then 1 else 0), ?_, ?_⟩
  · refine natRun_cons rfl (st_eq h4 h3 hp hB) ?_
    by_cases hpB : p = B
    · subst hpB
      exact natRun_cons rfl (st_pos (v := 1) (by simp) hS one_ne_zero) (by simp [natRun])
    · exact natRun_cons rfl (st_zero (by simp [hpB]) (by omega)) (by simp [natRun, hpB])
  · constructor <;> simp [*]

private theorem run_read {σ S B k p top free : ℕ} {R M : ℕ → ℕ} (h : Regs B k p top free R)
    (hp : p < S) :
    ∃ R', natRun S (onlineProgram σ) 5 ⟨10, R, M⟩ = some ⟨15, R', M⟩ ∧
      Regs B k (p + 1) top free R' ∧ R' 7 = top ∧ R' 8 = 0 ∧ R' 9 = M p + 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h12⟩ := h
  refine ⟨Function.update (Function.update (Function.update (Function.update (Function.update R
    9 (M p)) 9 (M p + 2)) 4 (p + 1)) 7 top) 8 0, ?_, ?_, ?_⟩
  · refine natRun_cons rfl (st_load h4 hp rfl) ?_
    refine natRun_cons rfl (st_add (x := M p) (y := 2) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := p) (y := 1) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := top) (y := 0) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_literal) ?_
    rfl
  · constructor <;> simp [*]
  · simp

private theorem run_create {σ S B k p top free r prev off : ℕ} {R M : ℕ → ℕ}
    (h : Regs B k p top free R) (h7 : R 7 = r) (h8 : R 8 = prev) (h9 : R 9 = off)
    (hr : r ≠ 0) (hrS : r < S) (harc : r + off < S) (hz : M (r + off) = 0) (hp : prev < S) :
    ∃ R', natRun S (onlineProgram σ) 10 ⟨15, R, M⟩ =
        some ⟨15, R', Function.update (Function.update M (r + off) free) prev free⟩ ∧
      Regs B k p top (free + k) R' ∧
      R' 7 = Function.update (Function.update M (r + off) free) prev free r ∧
      R' 8 = free ∧ R' 9 = off := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h12⟩ := h
  have hS : 0 < S := by omega
  refine ⟨Function.update (Function.update (Function.update (Function.update (Function.update R
    11 (r + off)) 10 0) 8 free) 6 (free + k)) 7
      (Function.update (Function.update M (r + off) free) prev free r), ?_, ?_, ?_⟩
  · refine natRun_cons rfl (st_pos h7 hrS hr) ?_
    refine natRun_cons rfl (st_add h7 h9) ?_
    refine natRun_cons rfl (st_load (by simp [*]) harc hz) ?_
    refine natRun_cons rfl (st_zero (by simp [*]) hS) ?_
    refine natRun_cons rfl (st_store (x := free) (by simp [*]) harc (by simp [*])) ?_
    refine natRun_cons rfl (st_store (x := free) (by simp [*]) hp (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := free) (y := 0) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_add (x := free) (y := k) (by simp [*]) (by simp [*])) ?_
    refine natRun_cons rfl (st_load (by simp [*]) hrS rfl) ?_
    refine natRun_cons rfl (st_zero (by simp [*]) hS) ?_
    rfl
  · constructor <;> simp [*]
  · simp [h9]

private theorem run_final {σ S B k p top free r prev off q : ℕ} {R M : ℕ → ℕ}
    (h : Regs B k p top free R) (h7 : R 7 = r) (h8 : R 8 = prev) (h9 : R 9 = off)
    (hq : r = 0 ∧ q = B ∨ r ≠ 0 ∧ r + off < S ∧ M (r + off) = q ∧ q ≠ 0) (hrS : r < S)
    (hqS : q < S) (hp : prev < S) :
    ∃ R', natRun S (onlineProgram σ) 7 ⟨15, R, M⟩ = some ⟨8, R', Function.update M prev q⟩ ∧
      Regs B k p (Function.update M prev q 0) free R' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h12⟩ := h
  have hS : 0 < S := by omega
  rcases hq with ⟨rfl, rfl⟩ | ⟨hr, harc, hM, hq0⟩
  · refine ⟨Function.update (Function.update (Function.update (Function.update R
      10 q) 10 q) 10 q) 5 (Function.update M prev q 0), ?_, ?_⟩
    · refine natRun_cons rfl (st_zero h7 hS) ?_
      refine natRun_cons rfl (st_add h3 h0) ?_
      refine natRun_cons rfl (st_add (x := q) (y := 0) (by simp [*]) (by simp [*])) ?_
      refine natRun_cons rfl (st_add (x := q) (y := 0) (by simp [*]) (by simp [*])) ?_
      refine natRun_cons rfl (st_store (x := q) (by simp [*]) hp (by simp [*])) ?_
      refine natRun_cons rfl (st_load (by simp [*]) hS rfl) ?_
      refine natRun_cons rfl (st_zero (by simp [*]) hS) ?_
      rfl
    · constructor <;> simp [*]
  · refine ⟨Function.update (Function.update (Function.update R 11 (r + off)) 10 q)
      5 (Function.update M prev q 0), ?_, ?_⟩
    · refine natRun_cons rfl (st_pos h7 hrS hr) ?_
      refine natRun_cons rfl (st_add h7 h9) ?_
      refine natRun_cons rfl (st_load (by simp [*]) harc hM) ?_
      refine natRun_cons rfl (st_pos (v := q) (by simp [*]) hqS hq0) ?_
      refine natRun_cons rfl (st_store (x := q) (by simp [*]) hp (by simp [*])) ?_
      refine natRun_cons rfl (st_load (by simp [*]) hS rfl) ?_
      refine natRun_cons rfl (st_zero (by simp [*]) hS) ?_
      rfl
    · constructor <;> simp [*]

private theorem run_mark {σ S B k p r free : ℕ} {R M : ℕ → ℕ}
    (h : Regs B k p r free R) (hr : r < S) (hr1 : r + 1 < S)
    (hq : Function.update M (r + 1) 1 r < S) :
    ∃ R', natRun S (onlineProgram σ) 4 ⟨31, R, M⟩ =
        some ⟨if Function.update M (r + 1) 1 r = 0 then 35 else 31, R',
          Function.update M (r + 1) 1⟩ ∧
      Regs B k p (Function.update M (r + 1) 1 r) free R' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h12⟩ := h
  refine ⟨Function.update (Function.update R 10 (r + 1)) 5 (Function.update M (r + 1) 1 r),
    ?_, ?_⟩
  · refine natRun_cons rfl (st_add h5 h1) ?_
    refine natRun_cons rfl (st_store (x := 1) (by simp [*]) hr1 (by simp [*])) ?_
    refine natRun_cons rfl (st_load (by simp [*]) hr rfl) ?_
    refine natRun_cons rfl (st_branch (by simp [*]) hq) ?_
    rfl
  · constructor <;> simp [*]

/-! ### The trie in memory -/

section Memory

variable {σ B : ℕ}

/-- The address of the state labelled `x` when the states `L` have consecutive blocks from `B`. -/
private def addr (σ B : ℕ) (L : List (List (Fin σ))) (x : List (Fin σ)) : ℕ :=
  B + (σ + 2) * L.idxOf x

private theorem addr_inj {L : List (List (Fin σ))} {x y : List (Fin σ)} (hx : x ∈ L) {i j : ℕ}
    (hi : i < σ + 2) (hj : j < σ + 2) (h : addr σ B L x + i = addr σ B L y + j) :
    x = y ∧ i = j := by
  have h' : (σ + 2) * L.idxOf x + i = (σ + 2) * L.idxOf y + j := by
    simp only [addr] at h; omega
  have hd := congrArg (· / (σ + 2)) h'
  simp only [Nat.mul_add_div (show 0 < σ + 2 by omega), Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hj, Nat.add_zero] at hd
  refine ⟨(List.idxOf_inj hx).1 hd, ?_⟩
  rw [hd] at h'
  omega

private theorem addr_lt {L : List (List (Fin σ))} {x : List (Fin σ)} (hx : x ∈ L) {i : ℕ}
    (hi : i < σ + 2) : addr σ B L x + i < B + (σ + 2) * L.length := by
  have h := Nat.mul_le_mul_left (σ + 2) (Nat.succ_le_of_lt (List.idxOf_lt_length_iff.2 hx))
  rw [Nat.succ_eq_add_one, Nat.mul_add] at h
  simp only [addr]
  omega

private theorem addr_append {L : List (List (Fin σ))} {x : List (Fin σ)} (hx : x ∈ L)
    (L' : List (List (Fin σ))) : addr σ B (L ++ L') x = addr σ B L x := by
  rw [addr, addr, List.idxOf_append_of_mem hx]

private theorem addr_new {L : List (List (Fin σ))} {x : List (Fin σ)} (hx : x ∉ L) :
    addr σ B (L ++ [x]) x = B + (σ + 2) * L.length := by
  rw [addr, List.idxOf_append_of_notMem hx]
  simp

/-- `M` stores the trie states labelled `L` in consecutive blocks from `B`, with marks `mk`; the
link cell at address `bad` is not specified. -/
private structure Rep (σ B : ℕ) (L : List (List (Fin σ))) (M : ℕ → ℕ) (bad : ℕ)
    (mk : List (Fin σ) → ℕ) : Prop where
  arc : ∀ x ∈ L, ∀ c : Fin σ, M (addr σ B L x + (c + 2)) =
    if x ++ [c] ∈ L then addr σ B L (x ++ [c]) else 0
  link_nil : [] ∈ L → addr σ B L [] ≠ bad → M (addr σ B L []) = 0
  link_cons : ∀ b x, b :: x ∈ L → addr σ B L (b :: x) ≠ bad →
    x ∈ L ∧ M (addr σ B L (b :: x)) = addr σ B L x
  mark : ∀ x ∈ L, M (addr σ B L x + 1) = mk x
  fresh : ∀ c, B + (σ + 2) * L.length ≤ c → M c = 0

/-- The link cell at address `prev` still has to receive the address of the state `y`. Either
`prev = 0` and no state has been created yet, so that `y` is the first one, `z`; or cell `0` holds
the address of `z`, and `prev` is the block of a state that links to `y`. -/
private def Pending (σ B : ℕ) (L : List (List (Fin σ))) (M : ℕ → ℕ) (prev : ℕ)
    (z y : List (Fin σ)) : Prop :=
  (prev = 0 ∧ y = z) ∨
    (M 0 = addr σ B L z ∧ z ∈ L ∧ ∃ b, b :: y ∈ L ∧ prev = addr σ B L (b :: y))

/-- Creating the state `U ++ [a]`: its arc and the pending link receive the address of a new
block. -/
private theorem Rep.create {L : List (List (Fin σ))} {M : ℕ → ℕ} {prev : ℕ}
    {z U : List (Fin σ)} {a : Fin σ} (hB : 0 < B) (h : Rep σ B L M prev fun _ => 0)
    (hp : Pending σ B L M prev z (U ++ [a])) (hU : U ∈ L) (hUa : U ++ [a] ∉ L)
    (hext : ∀ c, U ++ [a] ++ [c] ∉ L) {M' : ℕ → ℕ}
    (hM' : M' = Function.update (Function.update M (addr σ B L U + (a + 2))
      (B + (σ + 2) * L.length)) prev (B + (σ + 2) * L.length)) :
    Rep σ B (L ++ [U ++ [a]]) M' (B + (σ + 2) * L.length) (fun _ => 0) ∧
      Pending σ B (L ++ [U ++ [a]]) M' (B + (σ + 2) * L.length) z (U ++ [a]).tail ∧
      ∀ i, 0 < i → i < B → M' i = M i := by
  set f := B + (σ + 2) * L.length with hf
  have hnew : addr σ B (L ++ [U ++ [a]]) (U ++ [a]) = f := addr_new hUa
  have hge : ∀ x, B ≤ addr σ B L x := fun x => Nat.le_add_right _ _
  have hlt : ∀ x ∈ L, ∀ i < σ + 2, addr σ B L x + i < f := fun x hx i hi => addr_lt hx hi
  have ha := a.isLt
  have hprev : prev = 0 ∨ ∃ b, b :: (U ++ [a]) ∈ L ∧ prev = addr σ B L (b :: (U ++ [a])) := by
    rcases hp with hp | hp
    · exact .inl hp.1
    · exact .inr hp.2.2
  have hprevf : prev < f := by
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · omega
    · exact hlt _ hb 0 (by omega)
  -- a cell that is neither the new arc nor the pending link is unchanged
  have hM : ∀ c, c ≠ prev → c ≠ addr σ B L U + (a + 2) → M' c = M c := by
    intro c h1 h2
    rw [hM', Function.update_of_ne h1, Function.update_of_ne h2]
  have hoff : ∀ x ∈ L, ∀ i < σ + 2, i ≠ 0 → addr σ B L x + i ≠ prev := by
    intro x hx i hi hi0 he
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · have := hge x; omega
    · exact hi0 (addr_inj hx hi (by omega) (j := 0) he).2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx c
    have hc := c.isLt
    rcases List.mem_append.1 hx with hx | hx
    · rw [addr_append hx]
      by_cases hxc : x = U ∧ c = a
      · obtain ⟨rfl, rfl⟩ := hxc
        rw [ite_eq_left (by simp), hnew, hM',
          Function.update_of_ne (hoff _ hU _ (by omega) (by omega)), Function.update_self]
      · rw [hM _ (hoff _ hx _ (by omega) (by omega)) fun he => hxc ?_, h.arc x hx c]
        · by_cases hm : x ++ [c] ∈ L
          · rw [ite_eq_left hm, ite_eq_left (List.mem_append_left _ hm), addr_append hm]
          · rw [ite_eq_right hm, ite_eq_right]
            simp only [List.mem_append, hm, false_or, List.mem_singleton]
            intro he
            obtain ⟨h1, h2⟩ := List.append_inj' he rfl
            exact hxc ⟨h1, by simpa using h2⟩
        · obtain ⟨h1, h2⟩ := addr_inj hx (by omega) (by omega) he
          exact ⟨h1, Fin.ext (by omega)⟩
    · obtain rfl := List.mem_singleton.1 hx
      have hz := hlt U hU (a + 2) (by omega)
      rw [hnew, hM _ (by omega) (by omega), h.fresh _ (by omega), ite_eq_right]
      simp only [List.mem_append, hext c, false_or, List.mem_singleton]
      intro he
      have := congrArg List.length he
      simp at this
  · intro hx _
    have hx : [] ∈ L := by simpa using hx
    have h0 : addr σ B L [] ≠ prev := by
      rcases hprev with rfl | ⟨b, hb, rfl⟩
      · have := hge []; omega
      · intro he
        have := (addr_inj (i := 0) (j := 0) hx (by omega) (by omega) he).1
        simp at this
    rw [addr_append hx, hM _ h0, h.link_nil hx h0]
    intro he
    have := (addr_inj (i := 0) hx (by omega) (by omega) he).2
    omega
  · intro b x hx hbad
    have hx : b :: x ∈ L := by
      rcases List.mem_append.1 hx with hx | hx
      · exact hx
      · rw [List.mem_singleton.1 hx, hnew] at hbad
        exact absurd rfl hbad
    rw [addr_append hx]
    by_cases hb : addr σ B L (b :: x) = prev
    · have hxe : x = U ++ [a] := by
        rcases hprev with rfl | ⟨b', hb', rfl⟩
        · have := hge (b :: x); omega
        · have := (addr_inj (i := 0) (j := 0) hx (by omega) (by omega) hb).1
          simpa using (List.cons.inj this).2
      subst hxe
      exact ⟨by simp, by rw [hnew, hM', hb, Function.update_self]⟩
    · obtain ⟨h1, h2⟩ := h.link_cons b x hx hb
      refine ⟨List.mem_append_left _ h1, ?_⟩
      rw [addr_append h1, hM _ hb, h2]
      intro he
      have := (addr_inj (i := 0) hx (by omega) (by omega) he).2
      omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [addr_append hx, hM _ (hoff _ hx _ (by omega) one_ne_zero), h.mark x hx]
      intro he
      have := (addr_inj hx (by omega) (by omega) he).2
      omega
    · obtain rfl := List.mem_singleton.1 hx
      have hz := hlt U hU (a + 2) (by omega)
      rw [hnew, hM _ (by omega) (by omega), h.fresh _ (by omega)]
  · intro c hc
    rw [List.length_append, List.length_singleton, Nat.mul_add] at hc
    have hz := hlt U hU (a + 2) (by omega)
    rw [hM _ (by omega) (by omega), h.fresh _ (by omega)]
  · refine .inr ⟨?_, ?_, ?_⟩
    · rcases hp with ⟨rfl, rfl⟩ | ⟨h1, h2, b, hb, rfl⟩
      · rw [hnew, hM', Function.update_self]
      · have := hge (b :: (U ++ [a]))
        have := hge U
        rw [hM _ (by omega) (by omega), h1, addr_append h2]
    · rcases hp with ⟨-, rfl⟩ | ⟨-, h2, -⟩
      · simp
      · exact List.mem_append_left _ h2
    · obtain ⟨b, y, hy⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil U
        (List.cons_ne_nil a []))
      refine ⟨b, ?_, ?_⟩
      · rw [hy, List.tail_cons]; simp
      · rw [← hnew, hy, List.tail_cons]
  · intro i hi hiB
    have := hge U
    refine hM _ ?_ (by omega)
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · omega
    · have := hge (b :: (U ++ [a])); omega

/-- Filling the pending link with the address of the existing state `y`. -/
private theorem Rep.finish {L : List (List (Fin σ))} {M : ℕ → ℕ} {prev : ℕ}
    {z y : List (Fin σ)} {mk : List (Fin σ) → ℕ} (hB : 0 < B) (h : Rep σ B L M prev mk)
    (hp : Pending σ B L M prev z y) (hy : y ∈ L) {M' : ℕ → ℕ}
    (hM' : M' = Function.update M prev (addr σ B L y)) :
    Rep σ B L M' 0 mk ∧ M' 0 = addr σ B L z ∧ ∀ i, 0 < i → i < B → M' i = M i := by
  have hge : ∀ x, B ≤ addr σ B L x := fun x => Nat.le_add_right _ _
  have hprev : prev = 0 ∨ ∃ b, b :: y ∈ L ∧ prev = addr σ B L (b :: y) := by
    rcases hp with hp | hp
    · exact .inl hp.1
    · exact .inr hp.2.2
  have hM : ∀ c, c ≠ prev → M' c = M c := by
    intro c h1
    rw [hM', Function.update_of_ne h1]
  have hoff : ∀ x ∈ L, ∀ i < σ + 2, i ≠ 0 → addr σ B L x + i ≠ prev := by
    intro x hx i hi hi0 he
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · have := hge x; omega
    · exact hi0 (addr_inj hx hi (by omega) (j := 0) he).2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx c
    rw [hM _ (hoff x hx _ (by omega) (by omega)), h.arc x hx c]
  · intro hx _
    have h0 : addr σ B L [] ≠ prev := by
      rcases hprev with rfl | ⟨b, hb, rfl⟩
      · have := hge []; omega
      · intro he
        have := (addr_inj (i := 0) (j := 0) hx (by omega) (by omega) he).1
        simp at this
    rw [hM _ h0, h.link_nil hx h0]
  · intro b x hx _
    by_cases hb : addr σ B L (b :: x) = prev
    · have hxe : x = y := by
        rcases hprev with rfl | ⟨b', hb', rfl⟩
        · have := hge (b :: x); omega
        · have := (addr_inj (i := 0) (j := 0) hx (by omega) (by omega) hb).1
          exact (List.cons.inj this).2
      subst hxe
      exact ⟨hy, by rw [hM', hb, Function.update_self]⟩
    · rw [hM _ hb]
      exact h.link_cons b x hx hb
  · intro x hx
    rw [hM _ (hoff x hx _ (by omega) one_ne_zero), h.mark x hx]
  · intro c hc
    refine (hM _ ?_).trans (h.fresh c hc)
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · omega
    · have := addr_lt (B := B) hb (i := 0) (by omega)
      omega
  · rcases hp with ⟨rfl, rfl⟩ | ⟨h1, h2, b, hb, rfl⟩
    · rw [hM', Function.update_self]
    · have := hge (b :: y)
      rw [hM _ (by omega), h1]
  · intro i hi hiB
    refine hM _ ?_
    rcases hprev with rfl | ⟨b, hb, rfl⟩
    · omega
    · have := hge (b :: y); omega

private theorem Rep.setMark {L : List (List (Fin σ))} {M : ℕ → ℕ} {U : List (Fin σ)}
    {mk mk' : List (Fin σ) → ℕ} (h : Rep σ B L M 0 mk) (hU : U ∈ L)
    (hmk : ∀ x ∈ L, mk' x = if x = U then 1 else mk x) :
    Rep σ B L (Function.update M (addr σ B L U + 1) 1) 0 mk' := by
  have hoff : ∀ x ∈ L, ∀ i < σ + 2, i ≠ 1 → addr σ B L x + i ≠ addr σ B L U + 1 :=
    fun x hx i hi hi1 he => hi1 (addr_inj hx hi (by omega) he).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx c
    rw [Function.update_of_ne (hoff x hx _ (by omega) (by omega)), h.arc x hx c]
  · intro hx hb
    rw [Function.update_of_ne (show addr σ B L [] ≠ _ from hoff [] hx 0 (by omega) (by omega)),
      h.link_nil hx hb]
  · intro b x hx hb
    rw [Function.update_of_ne
      (show addr σ B L (b :: x) ≠ _ from hoff (b :: x) hx 0 (by omega) (by omega))]
    exact h.link_cons b x hx hb
  · intro x hx
    rw [hmk x hx]
    split_ifs with hxU
    · rw [hxU, Function.update_self]
    · rw [Function.update_of_ne, h.mark x hx]
      exact fun he => hxU (addr_inj hx (by omega) (by omega) he).1
  · intro c hc
    have := addr_lt (B := B) hU (i := 1) (by omega)
    rw [Function.update_of_ne (by omega), h.fresh c hc]

end Memory

/-! ### The loops of the program -/

section Loops

variable {σ : ℕ}

/-- The states that a phase for the letter `a` still creates when it visits the suffix `U`. -/
private def pendingLabels (P : List (Fin σ)) (a : Fin σ) (U : List (Fin σ)) :
    List (List (Fin σ)) :=
  (U.tails.takeWhile fun x => decide (¬ x ++ [a] <:+: P)).map (· ++ [a])

private theorem pendingLabels_of_infix {P U : List (Fin σ)} {a : Fin σ} (h : U ++ [a] <:+: P) :
    pendingLabels P a U = [] := by
  cases U with
  | nil =>
    rw [pendingLabels, List.tails, List.takeWhile_cons_of_neg (by simpa using h), List.map_nil]
  | cons b U =>
    rw [pendingLabels, List.tails_cons, List.takeWhile_cons_of_neg (by simpa using h),
      List.map_nil]

private theorem pendingLabels_nil {P : List (Fin σ)} {a : Fin σ} (h : ¬ [] ++ [a] <:+: P) :
    pendingLabels P a [] = [[] ++ [a]] := by
  rw [pendingLabels, List.tails, List.takeWhile_cons_of_pos (by simpa using h),
    List.takeWhile_nil, List.map_singleton]

private theorem pendingLabels_cons {P U : List (Fin σ)} {a b : Fin σ}
    (h : ¬ b :: U ++ [a] <:+: P) :
    pendingLabels P a (b :: U) = (b :: U ++ [a]) :: pendingLabels P a U := by
  rw [pendingLabels, List.tails_cons, List.takeWhile_cons_of_pos (by simpa using h),
    List.map_cons, pendingLabels]

private theorem nil_mem_creationOrder (T : List (Fin σ)) : [] ∈ creationOrder T :=
  (mem_creationOrder T []).2 List.nil_infix

private theorem addr_root {B : ℕ} (T : List (Fin σ)) : addr σ B (creationOrder T) [] = B := by
  simp [addr, creationOrder]

/-- The loop state while a phase scans the letter `a` after the prefix `P`: the states labelled
`L` are stored, and the link cell at `prev` awaits the address of the state `y`. -/
private structure Visiting (S B top : ℕ) (P : List (Fin σ)) (a : Fin σ) (y : List (Fin σ))
    (L : List (List (Fin σ))) (R M : ℕ → ℕ) (prev : ℕ) : Prop where
  room : B + (σ + 2) * L.length ≤ S
  pos : 0 < B
  regs : Regs B (σ + 2) (P.length + 2) top (B + (σ + 2) * L.length) R
  r8 : R 8 = prev
  r9 : R 9 = a + 2
  rep : Rep σ B L M prev fun _ => 0
  pend : Pending σ B L M prev (P ++ [a]) y

private theorem Visiting.prev_lt {S B top prev : ℕ} {P y : List (Fin σ)} {a : Fin σ}
    {L : List (List (Fin σ))} {R M : ℕ → ℕ} (h : Visiting S B top P a y L R M prev) :
    prev < S := by
  have hr := h.room
  have hB := h.pos
  rcases h.pend with ⟨rfl, -⟩ | ⟨-, -, b, hb, rfl⟩
  · omega
  · exact (addr_lt hb (i := 0) (by omega)).trans_le hr

/-- The last visit of a phase: the target `y` exists, so the pending link is filled. -/
private theorem Visiting.stop {S B top prev : ℕ} {P y : List (Fin σ)} {a : Fin σ}
    {L : List (List (Fin σ))} {R M : ℕ → ℕ} (h : Visiting S B top P a y L R M prev)
    (hy : y ∈ L) (h7 : R 7 = 0 ∧ addr σ B L y = B ∨
      ∃ U ∈ L, R 7 = addr σ B L U ∧ y = U ++ [a]) :
    ∃ R' M', natRun S (onlineProgram σ) 7 ⟨15, R, M⟩ = some ⟨8, R', M'⟩ ∧
      Regs B (σ + 2) (P.length + 2) (addr σ B L (P ++ [a])) (B + (σ + 2) * L.length) R' ∧
      Rep σ B L M' 0 (fun _ => 0) ∧ ∀ i, 0 < i → i < B → M' i = M i := by
  have ha := a.isLt
  have hB := h.pos
  have hlt : ∀ x ∈ L, ∀ i < σ + 2, addr σ B L x + i < S :=
    fun x hx i hi => (addr_lt hx hi).trans_le h.room
  have hge : ∀ x, B ≤ addr σ B L x := fun x => Nat.le_add_right _ _
  obtain ⟨hrep, h0, hin⟩ := h.rep.finish hB h.pend hy rfl
  have hyS := hlt y hy 0 (by omega)
  obtain ⟨R', hrun, hregs⟩ := run_final (σ := σ) (S := S) (M := M)
    (q := addr σ B L y) h.regs rfl h.r8 h.r9 (by
      rcases h7 with ⟨h7, h7'⟩ | ⟨U, hU, h7, rfl⟩
      · exact .inl ⟨h7, h7'⟩
      · have := hge U
        have := hge (U ++ [a])
        refine .inr ⟨by omega, by rw [h7]; exact hlt U hU _ (by omega), ?_, by omega⟩
        rw [h7, h.rep.arc U hU a, ite_eq_left hy]) (by
      rcases h7 with ⟨h7, -⟩ | ⟨U, hU, h7, -⟩
      · omega
      · rw [h7]; exact hlt U hU 0 (by omega)) hyS h.prev_lt
  rw [h0] at hregs
  exact ⟨R', _, hrun, hregs, hrep, hin⟩

/-- A visit that finds no arc: it creates the state `U ++ [a]` and follows the link of `U`. -/
private theorem Visiting.create {S B top prev : ℕ} {P U : List (Fin σ)} {a : Fin σ}
    {L : List (List (Fin σ))} {R M : ℕ → ℕ} (h : Visiting S B top P a (U ++ [a]) L R M prev)
    (h7 : R 7 = addr σ B L U) (hU : U ∈ L) (hUa : U ++ [a] ∉ L)
    (hext : ∀ c, U ++ [a] ++ [c] ∉ L) (hroom : B + (σ + 2) * (L.length + 1) ≤ S) :
    ∃ R' M' prev', natRun S (onlineProgram σ) 10 ⟨15, R, M⟩ = some ⟨15, R', M'⟩ ∧
      Visiting S B top P a (U ++ [a]).tail (L ++ [U ++ [a]]) R' M' prev' ∧
      R' 7 = U.casesOn 0 (fun _ V => addr σ B (L ++ [U ++ [a]]) V) ∧
      ∀ i, 0 < i → i < B → M' i = M i := by
  have ha := a.isLt
  have hB := h.pos
  have hlt : ∀ x ∈ L, ∀ i < σ + 2, addr σ B L x + i < B + (σ + 2) * L.length :=
    fun x hx i hi => addr_lt hx hi
  have hUB : B ≤ addr σ B L U := Nat.le_add_right _ _
  have h1 := hlt U hU 0 (by omega)
  have h2 := hlt U hU (a + 2) (by omega)
  have hr := h.room
  obtain ⟨R', hrun, hregs, h7', h8', h9'⟩ := run_create (σ := σ) (S := S) (M := M) h.regs
    h7 h.r8 h.r9 (by omega) (by omega) (by omega)
    (by rw [h.rep.arc U hU a, ite_eq_right hUa]) h.prev_lt
  obtain ⟨hrep, hpend, hin⟩ := h.rep.create hB h.pend hU hUa hext rfl
  have hUne : addr σ B L U ≠ B + (σ + 2) * L.length := by omega
  refine ⟨R', _, _, hrun, ⟨?_, hB, ?_, h8', h9', hrep, hpend⟩, ?_, hin⟩
  · simpa using hroom
  · rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    exact hregs
  · rw [h7']
    have hU' := List.mem_append_left [U ++ [a]] hU
    cases U with
    | nil =>
      have h := hrep.link_nil hU' (by rw [addr_append hU]; exact hUne)
      rwa [addr_append hU] at h
    | cons b V =>
      have h := (hrep.link_cons b V hU' (by rw [addr_append hU]; exact hUne)).2
      rwa [addr_append hU] at h

/-- The rest of a phase for the letter `a` after the prefix `P`, from the visit of the suffix `U` of
`P` on. -/
private theorem run_visits {S B : ℕ} {P : List (Fin σ)} {a : Fin σ}
    (hroom : B + (σ + 2) * (creationOrder (P ++ [a])).length ≤ S) (top : ℕ)
    (U : List (Fin σ)) :
    ∀ (L : List (List (Fin σ))) (R M : ℕ → ℕ) (prev : ℕ), U <:+ P →
      L ++ pendingLabels P a U = creationOrder (P ++ [a]) → (∀ x ∈ creationOrder P, x ∈ L) →
      R 7 = addr σ B L U → Visiting S B top P a (U ++ [a]) L R M prev →
      ∃ R' M', natRun S (onlineProgram σ) (10 * (pendingLabels P a U).length + 7) ⟨15, R, M⟩ =
          some ⟨8, R', M'⟩ ∧
        Regs B (σ + 2) (P.length + 2) (addr σ B (creationOrder (P ++ [a])) (P ++ [a]))
          (B + (σ + 2) * (creationOrder (P ++ [a])).length) R' ∧
        Rep σ B (creationOrder (P ++ [a])) M' 0 (fun _ => 0) ∧
        ∀ i, 0 < i → i < B → M' i = M i := by
  -- the first existing arc ends the phase
  have stop : ∀ (U : List (Fin σ)) (L : List (List (Fin σ))) (R M : ℕ → ℕ) (prev : ℕ), U <:+ P →
      L ++ pendingLabels P a U = creationOrder (P ++ [a]) → (∀ x ∈ creationOrder P, x ∈ L) →
      R 7 = addr σ B L U → Visiting S B top P a (U ++ [a]) L R M prev → U ++ [a] <:+: P →
      ∃ R' M', natRun S (onlineProgram σ) (10 * (pendingLabels P a U).length + 7) ⟨15, R, M⟩ =
          some ⟨8, R', M'⟩ ∧
        Regs B (σ + 2) (P.length + 2) (addr σ B (creationOrder (P ++ [a])) (P ++ [a]))
          (B + (σ + 2) * (creationOrder (P ++ [a])).length) R' ∧
        Rep σ B (creationOrder (P ++ [a])) M' 0 (fun _ => 0) ∧
        ∀ i, 0 < i → i < B → M' i = M i := by
    intro U L R M prev hUP hL hPL h7 h hin
    rw [pendingLabels_of_infix hin] at hL ⊢
    rw [List.append_nil] at hL
    subst hL
    exact h.stop (hPL _ ((mem_creationOrder P _).2 hin))
      (.inr ⟨U, hPL _ ((mem_creationOrder P U).2 hUP.isInfix), h7, rfl⟩)
  -- a missing arc creates a state
  have create : ∀ (U : List (Fin σ)) (L W : List (List (Fin σ))) (R M : ℕ → ℕ) (prev : ℕ),
      U <:+ P → L ++ (U ++ [a]) :: W = creationOrder (P ++ [a]) →
      (∀ x ∈ creationOrder P, x ∈ L) →
      R 7 = addr σ B L U → Visiting S B top P a (U ++ [a]) L R M prev → ¬ U ++ [a] <:+: P →
      ∃ R' M' prev', natRun S (onlineProgram σ) 10 ⟨15, R, M⟩ = some ⟨15, R', M'⟩ ∧
        Visiting S B top P a (U ++ [a]).tail (L ++ [U ++ [a]]) R' M' prev' ∧
        R' 7 = U.casesOn 0 (fun _ V => addr σ B (L ++ [U ++ [a]]) V) ∧
        ∀ i, 0 < i → i < B → M' i = M i := by
    intro U L W R M prev hUP hL hPL h7 h hin
    have hnd := nodup_creationOrder (P ++ [a])
    rw [← hL, List.nodup_append] at hnd
    refine h.create h7 (hPL _ ((mem_creationOrder P U).2 hUP.isInfix))
      (fun hm => hnd.2.2 _ hm _ (by simp) rfl) (fun c hm => ?_) ?_
    · have hm' : U ++ [a] ++ [c] ∈ creationOrder (P ++ [a]) := by
        rw [← hL]; exact List.mem_append_left _ hm
      rcases (infix_concat_iff_exists P _ a).1 ((mem_creationOrder _ _).1 hm') with hi | ⟨y, hy, he⟩
      · exact hin ((List.prefix_append (U ++ [a]) [c]).isInfix.trans hi)
      · rw [(List.append_inj' he rfl).1] at hin
        exact hin hy.isInfix
    · refine le_trans ?_ hroom
      rw [← hL, List.length_append, List.length_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) B
  induction U with
  | nil =>
    intro L R M prev hUP hL hPL h7 h
    by_cases hin : ([] : List (Fin σ)) ++ [a] <:+: P
    · exact stop [] L R M prev hUP hL hPL h7 h hin
    · rw [pendingLabels_nil hin] at hL ⊢
      obtain ⟨R₁, M₁, prev₁, hrun₁, h₁, h7₁, hin₁⟩ := create [] L [] R M prev hUP hL hPL h7 h hin
      rw [hL] at h₁
      obtain ⟨R₂, M₂, hrun₂, hregs, hrep, hin₂⟩ := h₁.stop (nil_mem_creationOrder _)
        (.inl ⟨h7₁, addr_root _⟩)
      refine ⟨R₂, M₂, natRun_trans hrun₁ hrun₂, hregs, hrep, fun i hi hi' => ?_⟩
      rw [hin₂ i hi hi', hin₁ i hi hi']
  | cons b U ih =>
    intro L R M prev hUP hL hPL h7 h
    by_cases hin : b :: U ++ [a] <:+: P
    · exact stop (b :: U) L R M prev hUP hL hPL h7 h hin
    · rw [pendingLabels_cons hin] at hL ⊢
      obtain ⟨R₁, M₁, prev₁, hrun₁, h₁, h7₁, hin₁⟩ :=
        create (b :: U) L _ R M prev hUP hL hPL h7 h hin
      obtain ⟨R₂, M₂, hrun₂, hregs, hrep, hin₂⟩ := ih (L ++ [b :: U ++ [a]]) R₁ M₁ prev₁
        ((List.suffix_cons b U).trans hUP) (by simpa using hL)
        (fun x hx => List.mem_append_left _ (hPL x hx)) h7₁ h₁
      refine ⟨R₂, M₂, ?_, hregs, hrep, fun i hi hi' => ?_⟩
      · rw [List.length_cons, show 10 * ((pendingLabels P a U).length + 1) + 7 =
          10 + (10 * (pendingLabels P a U).length + 7) by omega]
        exact natRun_trans hrun₁ hrun₂
      · rw [hin₂ i hi hi', hin₁ i hi hi']

end Loops

section Phases

variable {σ : ℕ}

/-- The memory before the first instruction: the length, the letters, then zeros. -/
private def inputMem (T : List (Fin σ)) (a : ℕ) : ℕ := (T.length :: T.map Fin.val).getD a 0

private theorem inputMem_letter {P T : List (Fin σ)} {a : Fin σ} (h : P ++ [a] <+: T) :
    inputMem T (P.length + 1) = a := by
  obtain ⟨V, rfl⟩ := h
  simp [inputMem]

private theorem inputMem_of_lt {T : List (Fin σ)} {c : ℕ} (h : T.length < c) :
    inputMem T c = 0 := by
  rw [inputMem, List.getD_eq_default]
  simpa using h

private theorem length_creationOrder_le {P T : List (Fin σ)} (h : P <+: T) :
    (creationOrder P).length ≤ (creationOrder T).length := by
  obtain ⟨V, rfl⟩ := h
  rw [creationOrder_append, List.length_append]
  omega

/-- The run after the prefix `P` of `T`, from a memory `M₀` that may differ from the input in the
cells of the letters after `P`. -/
private theorem run_prefix {S : ℕ} {T : List (Fin σ)} {M₀ : ℕ → ℕ}
    (hroom : T.length + 1 + (σ + 2) * (creationOrder T).length ≤ S)
    (hzero : ∀ c, T.length < c → M₀ c = 0) (P : List (Fin σ)) :
    P <+: T → (∀ i ≤ P.length, M₀ i = inputMem T i) →
      ∃ t R M, t + 2 = 10 * (creationOrder P).length + 14 * P.length ∧
      natRun S (onlineProgram σ) t ⟨0, fun _ => 0, M₀⟩ = some ⟨8, R, M⟩ ∧
      Regs (T.length + 1) (σ + 2) (P.length + 1) (addr σ (T.length + 1) (creationOrder P) P)
        (T.length + 1 + (σ + 2) * (creationOrder P).length) R ∧
      Rep σ (T.length + 1) (creationOrder P) M 0 (fun _ => 0) ∧
      ∀ i, 0 < i → i < T.length + 1 → M i = M₀ i := by
  induction P using List.reverseRecOn with
  | nil =>
    intro _ hin
    obtain ⟨R, hrun, hregs⟩ := run_init (σ := σ) (S := S) (M := M₀) (n := T.length)
      (hin 0 (Nat.zero_le _)) (by omega)
    refine ⟨8, R, M₀, by simp [creationOrder, creationOrderFrom], hrun, ?_, ?_,
      fun _ _ _ => rfl⟩
    · rw [addr_root]
      simpa [creationOrder, creationOrderFrom] using hregs
    · have hge : ∀ x, T.length < addr σ (T.length + 1) (creationOrder []) x :=
        fun x => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
      constructor
      · intro x hx c
        rw [hzero _ (by have := hge x; omega), ite_eq_right]
        simp [mem_creationOrder]
      · exact fun _ _ => hzero _ (hge _)
      · intro b x hx
        simp [mem_creationOrder] at hx
      · exact fun x _ => hzero _ (by have := hge x; omega)
      · exact fun c hc => hzero _ (by omega)
  | append_singleton P a ih =>
    intro hPT hin₀
    have hP : P <+: T := (List.prefix_append P [a]).trans hPT
    obtain ⟨t, R, M, ht, hrun, hregs, hrep, hin⟩ := ih hP fun i hi =>
      hin₀ i (by rw [List.length_append]; omega)
    have hlt : P.length < T.length := by simpa using hPT.length_le
    have hN := length_creationOrder_le hP
    have hN' := Nat.mul_le_mul_left (σ + 2) hN
    have hN₁ := Nat.mul_le_mul_left (σ + 2) (length_creationOrder_le hPT)
    have hN₀ : (σ + 2) * 1 ≤ (σ + 2) * (creationOrder P).length :=
      Nat.mul_le_mul_left _ (by simp [creationOrder])
    obtain ⟨R₁, hrun₁, hregs₁⟩ := run_test (σ := σ) (S := S) (M := M) hregs (by omega) (by omega)
      (by omega)
    rw [ite_eq_right (by omega)] at hrun₁
    obtain ⟨R₂, hrun₂, hregs₂, h7, h8, h9⟩ := run_read (σ := σ) (S := S) (M := M) hregs₁ (by omega)
    rw [hin _ (by omega) (by omega), hin₀ _ (by simp), inputMem_letter hPT] at h9
    obtain ⟨R₃, M₃, hrun₃, hregs₃, hrep₃, hin₃⟩ := run_visits
      (S := S) (B := T.length + 1) (P := P) (a := a) (by omega)
      (addr σ (T.length + 1) (creationOrder P) P) P (creationOrder P) R₂ M 0 List.suffix_rfl
      (creationOrder_concat P a).symm (fun _ hx => hx) h7
      ⟨by omega, by omega, hregs₂, h8, h9, hrep, .inl ⟨rfl, rfl⟩⟩
    refine ⟨t + (2 + (5 + (10 * (pendingLabels P a P).length + 7))), R₃, M₃, ?_,
      natRun_trans hrun (natRun_trans hrun₁ (natRun_trans hrun₂ hrun₃)), ?_, hrep₃, ?_⟩
    · rw [creationOrder_concat, List.length_append, List.length_append, List.length_singleton]
      change _ = 10 * ((creationOrder P).length + (pendingLabels P a P).length) + _
      omega
    · rw [List.length_append, List.length_singleton]
      exact hregs₃
    · intro i hi hi'
      rw [hin₃ i hi hi', hin i hi hi']

/-- The final walk along the suffix links, from the suffix `U` of `T` to the root. -/
private theorem run_marks {S B free p : ℕ} {T : List (Fin σ)} (hB : 0 < B)
    (hroom : B + (σ + 2) * (creationOrder T).length ≤ S) (U : List (Fin σ)) :
    ∀ (R M : ℕ → ℕ), U <:+ T → Regs B (σ + 2) p (addr σ B (creationOrder T) U) free R →
      Rep σ B (creationOrder T) M 0
        (fun x => if x <:+ T ∧ U.length < x.length then 1 else 0) →
      ∃ R' M', natRun S (onlineProgram σ) (4 * (U.length + 1)) ⟨31, R, M⟩ = some ⟨35, R', M'⟩ ∧
        Rep σ B (creationOrder T) M' 0 (fun x => if x <:+ T then 1 else 0) := by
  have hlt : ∀ x ∈ creationOrder T, ∀ i < σ + 2, addr σ B (creationOrder T) x + i < S :=
    fun x hx i hi => (addr_lt hx hi).trans_le hroom
  have hge : ∀ x, B ≤ addr σ B (creationOrder T) x := fun x => Nat.le_add_right _ _
  have hmark : ∀ (U : List (Fin σ)) (M : ℕ → ℕ), U <:+ T →
      Rep σ B (creationOrder T) M 0
        (fun x => if x <:+ T ∧ U.length < x.length then 1 else 0) →
      Rep σ B (creationOrder T) (Function.update M (addr σ B (creationOrder T) U + 1) 1) 0
        (fun x => if x <:+ T ∧ U.length ≤ x.length then 1 else 0) := by
    intro U M hU h
    refine h.setMark ((mem_creationOrder T U).2 hU.isInfix) fun x _ => ?_
    by_cases hx : x = U
    · subst hx; simp [hU]
    · by_cases hxT : x <:+ T
      · have hne : x.length ≠ U.length := fun he =>
          hx ((List.suffix_of_suffix_length_le hxT hU he.le).eq_of_length he)
        have : U.length ≤ x.length ↔ U.length < x.length := by omega
        simp [hx, hxT, this]
      · simp [hx, hxT]
  induction U with
  | nil =>
    intro R M hU hregs hrep
    have hU' := (mem_creationOrder T []).2 hU.isInfix
    have hrep' := hmark [] M hU hrep
    have h0 := hrep'.link_nil hU' (by have := hge []; omega)
    obtain ⟨R', hrun, -⟩ := run_mark (σ := σ) (S := S) (M := M) hregs (hlt _ hU' 0 (by omega))
      (hlt _ hU' 1 (by omega)) (by rw [h0]; omega)
    rw [ite_eq_left h0] at hrun
    exact ⟨R', _, hrun, by simpa using hrep'⟩
  | cons b U ih =>
    intro R M hU hregs hrep
    have hU' := (mem_creationOrder T (b :: U)).2 hU.isInfix
    have hrep' := hmark (b :: U) M hU hrep
    obtain ⟨hU₁, h0⟩ := hrep'.link_cons b U hU' (by have := hge (b :: U); omega)
    obtain ⟨R', hrun, hregs'⟩ := run_mark (σ := σ) (S := S) (M := M) hregs
      (hlt _ hU' 0 (by omega)) (hlt _ hU' 1 (by omega)) (by rw [h0]; exact hlt _ hU₁ 0 (by omega))
    rw [h0] at hrun hregs'
    rw [ite_eq_right (by have := hge U; omega)] at hrun
    obtain ⟨R₂, M₂, hrun₂, hrep₂⟩ := ih R' _ ((List.suffix_cons b U).trans hU) hregs' hrep'
    refine ⟨R₂, M₂, ?_, hrep₂⟩
    rw [List.length_cons, show 4 * (U.length + 1 + 1) = 4 + 4 * (U.length + 1) by omega]
    exact natRun_trans hrun hrun₂

end Phases

/-! ### Texts and tries in the memory of a word RAM -/

/-- Cell `a` of the memory `mem` exists and holds the number `v`. -/
def Holds {w S : ℕ} (mem : Fin S → BitVec w) (a v : ℕ) : Prop :=
  ∃ h : a < S, (mem ⟨a, h⟩).toNat = v

/-- **A suffix trie stored in memory.** The memory `mem` of `S` words of width `w` stores the suffix
trie of `T : List (Fin σ)`, the state `s` having its block of `σ + 2` cells at `addr s`, after the
cells `0` to `n`. The first cell of a block holds the suffix link, the second one is left for a
mark, and the cell at offset `a + 2` holds the arc labelled `a`. -/
structure StoresTrie {σ w S : ℕ} (T : List (Fin σ)) (n : ℕ) (mem : Fin S → BitVec w)
    (addr : State T → ℕ) : Prop where
  /-- Every block starts after cell `n`. -/
  beyond : ∀ s, n < addr s
  /-- The blocks of distinct states share no cell. -/
  disjoint : ∀ s t, s ≠ t → ∀ i < σ + 2, ∀ j < σ + 2, addr s + i ≠ addr t + j
  /-- The cell of an arc of the trie holds the address of its target. -/
  arc : ∀ s t a, t ∈ (automaton T).step s a → Holds mem (addr s + (a + 2)) (addr t)
  /-- Where the trie has no arc, the cell holds zero. -/
  no_arc : ∀ s (a : Fin σ), (∀ t, t ∉ (automaton T).step s a) → Holds mem (addr s + (a + 2)) 0
  /-- The link cell holds the address of the target of the state's link, with zero for the auxiliary
  state `none`, the target of the root's link. -/
  link : ∀ s q, AugmentedLink T (some s) q → Holds mem (addr s) (q.elim 0 addr)

/-- The address of the state `s` of the suffix trie of `T` when the blocks of `σ + 2` cells are
placed one after the other from cell `n + 1`, in the order `creationOrder T`. -/
def trieAddress {σ : ℕ} (n : ℕ) (T : List (Fin σ)) (s : State T) : ℕ :=
  n + 1 + (σ + 2) * (creationOrder T).idxOf s.val

/-- The input words, of width `w`, for the text `T : List (Fin σ)`: its length, then its letters as
numbers below `σ`, all reduced modulo `2 ^ w`. -/
def inputWords {σ : ℕ} (T : List (Fin σ)) (w : ℕ) : Fin (T.length + 1) → BitVec w :=
  Fin.cons (BitVec.ofNat w T.length) fun i => BitVec.ofNat w (T.get i)

/-- The state in which `WordRAM.RunsIn` starts a program with `S` memory cells on the given input:
the program counter and all registers are zero, and the memory holds the input, as far as it fits,
followed by zeros. -/
def initialState {n w : ℕ} (S : ℕ) (input : Fin n → BitVec w) : WordRAM.State w S where
  pc := 0
  reg := fun _ => 0
  mem := fun a => if h : a.val < n then input ⟨a.val, h⟩ else 0

/-- **Sizes that suffice for a text.** The width `w` and the number of cells `S`, functions of the
number `m` of input words, satisfy `m ≤ S m ≤ 2 ^ w m` for every `m`, and for the input made of the
length and the letters of `T` there is room for this input and for one block of `σ + 2` cells for
each state of the suffix trie of `T`. -/
def Fits {σ : ℕ} (T : List (Fin σ)) (w S : ℕ → ℕ) : Prop :=
  (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) ∧
    T.length + 1 + (σ + 2) * Nat.card (State T) ≤ S (T.length + 1)

/-- The numbers in the initial memory: those of the text up to cell `m`, where the input agrees with
the text, and the given input words after it. -/
private theorem sim_initial {σ : ℕ} (T : List (Fin σ)) {w : ℕ} (S : ℕ) {m : ℕ}
    {input : Fin (T.length + 1) → BitVec w}
    (hin : ∀ i : Fin (T.length + 1), i.val ≤ m → input i = inputWords T w i) :
    Sim (initialState S input) ⟨0, fun _ => 0, fun c => if c ≤ m then inputMem T c else
      if h : c < T.length + 1 then (input ⟨c, h⟩).toNat else 0⟩ := by
  have hwords : ∀ i : Fin (T.length + 1), inputWords T w i = BitVec.ofNat w (inputMem T i) := by
    intro i
    refine Fin.cases rfl (fun i => ?_) i
    simp [inputMem, inputWords]
  refine ⟨rfl, fun _ => rfl, fun a => ?_⟩
  simp only [initialState]
  by_cases h : a.val < T.length + 1
  · rw [dite_eq_left h]
    split_ifs with hm
    · rw [hin _ hm, hwords]
    · simp
  · rw [dite_eq_right h]
    split_ifs with hm
    · rw [inputMem_of_lt (by omega)]; rfl
    · rfl

private theorem Sim.holds {w S : ℕ} (hS : S ≤ 2 ^ w) {s : WordRAM.State w S} {c : NatConf}
    (h : Sim s c) {a v : ℕ} (ha : a < S) (hv : v < S) (hc : c.mem a = v) : Holds s.mem a v := by
  subst hc
  exact ⟨ha, by rw [h.mem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hv.trans_le hS)]⟩

private theorem Rep.storesTrie {σ w S n : ℕ} {T : List (Fin σ)} {s : WordRAM.State w S}
    {pc : ℕ} {R M : ℕ → ℕ} {mk : List (Fin σ) → ℕ} (hS : S ≤ 2 ^ w)
    (hroom : n + 1 + (σ + 2) * (creationOrder T).length ≤ S)
    (h : Rep σ (n + 1) (creationOrder T) M 0 mk) (hs : Sim s ⟨pc, R, M⟩) :
    StoresTrie T n s.mem (trieAddress n T) := by
  have hmem : ∀ u : State T, u.val ∈ creationOrder T := fun u => (mem_creationOrder T _).2 u.2
  have hge : ∀ u : State T, n < trieAddress n T u := fun u => by
    rw [trieAddress]; omega
  have hlt : ∀ (u : State T) (i : ℕ), i < σ + 2 → trieAddress n T u + i < S :=
    fun u i hi => (addr_lt (hmem u) hi).trans_le hroom
  have hcell : ∀ a v, a < S → v < S → M a = v → Holds s.mem a v :=
    fun a v ha hv h => hs.holds hS ha hv h
  refine ⟨hge, ?_, ?_, ?_, ?_⟩
  · intro u v huv i hi j hj he
    exact huv (Subtype.ext (addr_inj (hmem u) hi hj he).1)
  · intro u v a hv
    have hv' : v.val = u.val ++ [a] := hv
    have ha := a.isLt
    refine hcell _ _ (hlt u _ (by omega)) (hlt v 0 (by omega)) ?_
    refine (h.arc _ (hmem u) a).trans ?_
    rw [← hv', ite_eq_left (hmem v)]
    rfl
  · intro u a hu
    have ha := a.isLt
    refine hcell _ _ (hlt u _ (by omega)) (by omega) ?_
    refine (h.arc _ (hmem u) a).trans (ite_eq_right fun hx => ?_)
    exact hu ⟨u.val ++ [a], (mem_creationOrder T _).1 hx⟩ rfl
  · intro u q hq
    have hu0 : trieAddress n T u ≠ 0 := by have := hge u; omega
    cases q with
    | none =>
      obtain rfl : u = root T := hq
      exact hcell _ 0 (hlt _ 0 (by omega)) (by omega) (h.link_nil (hmem (root T)) hu0)
    | some v =>
      obtain ⟨b, hb⟩ : ∃ b, u.val = b :: v.val := hq
      obtain ⟨x, hx⟩ := u
      subst hb
      exact hcell _ _ (hlt _ 0 (by omega)) (hlt v 0 (by omega))
        (h.link_cons b v.val (hmem ⟨_, hx⟩) hu0).2

private theorem runFor_trans {w S : ℕ} {program : List Instruction} {t u : ℕ}
    {s s' s'' : WordRAM.State w S} (h : runFor program t s = some s')
    (h' : runFor program u s' = some s'') : runFor program (t + u) s = some s'' := by
  induction t generalizing s with
  | zero => simp only [runFor, Option.some.injEq] at h; subst h; simpa using h'
  | succ t ih =>
    rw [Nat.add_right_comm, runFor]
    simp only [runFor, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨i, hi, v, hv, h⟩ := h
    exact ⟨i, hi, v, hv, ih h⟩

private theorem runExact_of_runFor {w S : ℕ} {program : List Instruction} {t : ℕ}
    {s s' : WordRAM.State w S} (h : runFor program t s = some s')
    (hpc : program.length ≤ s'.pc) : WordRAM.runExact program t s = some s' := by
  induction t generalizing s with
  | zero =>
    simp only [runFor, Option.some.injEq] at h
    subst h
    rw [WordRAM.runExact_zero, ite_eq_left hpc]
  | succ t ih =>
    simp only [runFor, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, u, hu, h⟩ := h
    rw [WordRAM.runExact_succ, hi, Option.bind_some, hu, Option.bind_some, ih h]

/-- One instruction changes at most one cell. -/
private theorem step_mem_eq {w S : ℕ} {i : Instruction} {s s' : WordRAM.State w S}
    (h : WordRAM.step i s = some s') : ∃ F : Finset (Fin S), F.card ≤ 1 ∧
      ∀ a ∉ F, s'.mem a = s.mem a := by
  cases i with
  | literal d v =>
    rw [WordRAM.step_literal, Option.some.injEq] at h
    subst h
    exact ⟨∅, by simp, fun _ _ => rfl⟩
  | compute d op a b =>
    rw [WordRAM.step_compute, Option.some.injEq] at h
    subst h
    exact ⟨∅, by simp, fun _ _ => rfl⟩
  | load d a =>
    rw [WordRAM.step_load] at h
    split_ifs at h
    rw [Option.some.injEq] at h
    subst h
    exact ⟨∅, by simp, fun _ _ => rfl⟩
  | store a v =>
    rw [WordRAM.step_store] at h
    split_ifs at h with ha
    rw [Option.some.injEq] at h
    subst h
    exact ⟨{⟨_, ha⟩}, by simp, fun b hb => Function.update_of_ne (by simpa using hb) _ _⟩
  | branch r z nz =>
    rw [WordRAM.step_branch, Option.some.injEq] at h
    subst h
    exact ⟨∅, by simp, fun _ _ => rfl⟩

private theorem runFor_mem_eq {w S : ℕ} {program : List Instruction} {t : ℕ}
    {s s' : WordRAM.State w S} (h : runFor program t s = some s') :
    ∃ F : Finset (Fin S), F.card ≤ t ∧ ∀ a ∉ F, s'.mem a = s.mem a := by
  classical
  induction t generalizing s with
  | zero =>
    simp only [runFor, Option.some.injEq] at h
    subst h
    exact ⟨∅, by simp, fun _ _ => rfl⟩
  | succ t ih =>
    simp only [runFor, Option.bind_eq_some_iff] at h
    obtain ⟨i, -, u, hu, h⟩ := h
    obtain ⟨F, hF, hFm⟩ := ih h
    obtain ⟨G, hG, hGm⟩ := step_mem_eq hu
    refine ⟨F ∪ G, (Finset.card_union_le F G).trans (by omega), fun a ha => ?_⟩
    rw [Finset.mem_union, not_or] at ha
    rw [hFm a ha.1, hGm a ha.2]

/-- **Every program needs an instruction for each non-root state.** Let `program` be any word-RAM
program, `w` and `S` any width and number of cells, and `T : List (Fin σ)`. If `t` instructions,
started on the input words of `T`, lead to a state whose memory stores the suffix trie of `T`, with
the blocks at any addresses `addr` allowed by `StoresTrie` for `n = T.length`, then the trie has at
most `t + 1` states, the root included. The proof counts the cells that `t` instructions can
change. -/
theorem card_state_le_of_storesTrie {σ w S t : ℕ} {T : List (Fin σ)} {program : List Instruction}
    {s : WordRAM.State w S} {addr : State T → ℕ}
    (hrun : runFor program t (initialState S (inputWords T w)) = some s)
    (h : StoresTrie T T.length s.mem addr) : Nat.card (State T) ≤ t + 1 := by
  classical
  have : Finite (State T) := (suffixTrie_specification T).1
  let _ : Fintype (State T) := Fintype.ofFinite _
  obtain ⟨F, hF, hFm⟩ := runFor_mem_eq hrun
  have hinj : Function.Injective addr := by
    intro u v he
    by_contra huv
    exact h.disjoint u v huv 0 (by omega) 0 (by omega) (by omega)
  have hsub : (Finset.univ.erase (root T)).image addr ⊆ F.image fun a => (s.mem a).toNat := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    have hne : u.val ≠ [] := fun he => Finset.ne_of_mem_erase hu (Subtype.ext he)
    have hv : u.val.dropLast ++ [u.val.getLast hne] = u.val := List.dropLast_append_getLast hne
    let p : State T := ⟨u.val.dropLast, (List.dropLast_prefix u.val).isInfix.trans u.2⟩
    obtain ⟨hlt, hval⟩ := h.arc p u (u.val.getLast hne) hv.symm
    refine Finset.mem_image.2 ⟨⟨_, hlt⟩, ?_, hval⟩
    by_contra hnF
    have hp := h.beyond p
    have hu' := h.beyond u
    rw [hFm _ hnF] at hval
    simp only [initialState] at hval
    rw [dite_eq_right (by omega)] at hval
    simp at hval
    omega
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h1
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Logarithmic words suffice.** For every number `σ` of letters there are a width `w` with
`WordRAM.FineGrainedWidth w`, hence at most a constant times the logarithm of the number of input
words when that number is large, and a number of cells `S` that suffice for every text over
`Fin σ`. -/
theorem exists_fineGrainedWidth_fits (σ : ℕ) : ∃ w S : ℕ → ℕ, WordRAM.FineGrainedWidth w ∧
    ∀ T : List (Fin σ), Fits T w S := by
  refine ⟨fun m => (σ + 7) * (Nat.log2 m + 1), fun m => (σ + 3) * (m * m), ?_, fun T => ⟨?_, ?_⟩⟩
  · rw [WordRAM.fineGrainedWidth_iff]
    refine ⟨2 * (σ + 7), 2, fun n hn => ?_⟩
    have h1 : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
    calc (σ + 7) * (Nat.log2 n + 1) ≤ (σ + 7) * (2 * Nat.log2 n) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (σ + 7) * Nat.log2 n := by ring
  · intro m
    constructor
    · exact (Nat.le_mul_self m).trans (Nat.le_mul_of_pos_left _ (by omega))
    · have h1 : m ≤ 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self.le
      calc (σ + 3) * (m * m) ≤
            2 ^ (σ + 3) * (2 ^ (Nat.log2 m + 1) * 2 ^ (Nat.log2 m + 1)) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul h1 h1)
        _ = 2 ^ (σ + 3 + (Nat.log2 m + 1 + (Nat.log2 m + 1))) := by
          rw [Nat.pow_add 2 (σ + 3), Nat.pow_add 2 (Nat.log2 m + 1)]
        _ ≤ 2 ^ ((σ + 7) * (Nat.log2 m + 1)) := by
          refine Nat.pow_le_pow_right two_pos ?_
          nlinarith [Nat.zero_le (Nat.log2 m), Nat.zero_le (σ * Nat.log2 m)]
  · have h1 := card_state_le T
    have h2 : T.length * (T.length + 1) / 2 ≤ T.length * (T.length + 1) := Nat.div_le_self _ _
    have h3 : Nat.card (State T) ≤ (T.length + 1) * (T.length + 1) := by nlinarith
    have h4 := Nat.mul_le_mul_left (σ + 2) h3
    have h5 := Nat.le_mul_self (T.length + 1)
    have h6 : (σ + 3) * ((T.length + 1) * (T.length + 1)) =
      (σ + 2) * ((T.length + 1) * (T.length + 1)) + (T.length + 1) * (T.length + 1) := by ring
    change _ ≤ (σ + 3) * ((T.length + 1) * (T.length + 1))
    omega

/-- The run up to the test for the end of the input after the prefix `P` of the text `T`, on input
words that may differ from those of `T` in the cells of the letters after `P`. -/
private theorem run_checkpoint {σ : ℕ} {T P : List (Fin σ)} {w S : ℕ → ℕ} (hfit : Fits T w S)
    (hPT : P <+: T) {input : Fin (T.length + 1) → BitVec (w (T.length + 1))}
    (hin : ∀ i : Fin (T.length + 1), i.val ≤ P.length → input i = inputWords T _ i) :
    ∃ s R M, runFor (onlineProgram σ) (10 * Nat.card (State P) + 14 * P.length)
        (initialState (S (T.length + 1)) input) = some s ∧
      Sim s ⟨if P = T then 31 else 10, R, M⟩ ∧
      Regs (T.length + 1) (σ + 2) (P.length + 1) (addr σ (T.length + 1) (creationOrder P) P)
        (T.length + 1 + (σ + 2) * (creationOrder P).length) R ∧
      Rep σ (T.length + 1) (creationOrder P) M 0 (fun _ => 0) := by
  obtain ⟨hwS, hroom⟩ := hfit
  have hS := (hwS (T.length + 1)).2
  rw [← length_creationOrder] at hroom
  have hN := Nat.mul_le_mul_left (σ + 2) (length_creationOrder_le hPT)
  have hN₀ : (σ + 2) * 1 ≤ (σ + 2) * (creationOrder P).length :=
    Nat.mul_le_mul_left _ (by simp [creationOrder])
  have hlen := hPT.length_le
  obtain ⟨t, R, M, ht, hrun, hregs, hrep, -⟩ := run_prefix hroom (M₀ := fun c =>
      if c ≤ P.length then inputMem T c else
        if h : c < T.length + 1 then (input ⟨c, h⟩).toNat else 0)
    (fun c hc => by rw [ite_eq_right (by omega), dite_eq_right (by omega)]) P hPT
    (fun i hi => ite_eq_left hi)
  obtain ⟨R₁, hrun₁, hregs₁⟩ := run_test (σ := σ) (S := S (T.length + 1)) (M := M) hregs
    (by omega) (by omega) (by omega)
  obtain ⟨s, hs, hsim⟩ := (sim_initial T (S (T.length + 1)) hin).run hS
    (natRun_trans hrun hrun₁)
  refine ⟨s, R₁, M, ?_, ?_, hregs₁, hrep⟩
  · rw [← length_creationOrder, ← ht]
    exact hs
  · have hiff : P.length + 1 = T.length + 1 ↔ P = T :=
      ⟨fun h => hPT.eq_of_length (by omega), fun h => by rw [h]⟩
    simpa only [hiff] using hsim

/-- **Output-sensitive online construction of the suffix trie.** Fix the alphabet `Fin σ`, for any
natural number `σ`, and write `N T` for the number of states of the suffix trie of `T`, the root
included. The word-RAM program `onlineProgram σ` depends only on `σ`. Its input is the length of a
text followed by its letters.

1. *Online.* Let `P` be a prefix of a text `T`, let `w` and `S` be sizes with `Fits T w S`, and let
   the input words agree with those of `T` in the cells `0` to `P.length`; the cells of the later
   letters may hold any words. After exactly `10 * N P + 14 * P.length` instructions the memory
   stores the suffix trie of `P`: its states, arcs and suffix links, with one block for each state
   from cell `T.length + 1` on, in the order of creation. All cells after these blocks are zero.
2. *The finished string.* For every text `T` and all sizes with `Fits T w S`, the program halts
   after exactly `10 * N T + 18 * T.length + 4` instructions. The memory then stores the suffix trie
   of `T` with mark one at the accepting states and mark zero at all others.
3. *Time proportional to the size.* `T.length < N T` for every text `T`, so this running time is at
   most `28 * N T`. Conversely, for every word width, number of cells and program, if `t`
   instructions on the input of `T` lead to a memory that stores the suffix trie of `T`, at any
   addresses that `StoresTrie` allows for `n = T.length`, then `N T ≤ t + 1`.
4. *One phase.* Appending a letter `a` to `P` adds the states `newLabels P a` after the earlier
   ones, and these are exactly the substrings of `P ++ [a]` that are not substrings of `P`; each is
   `y ++ [a]` for a suffix `y` of `P`. If `x ++ [a]` is a substring of `P` and `y` is a suffix of
   `x`, then `y ++ [a]` is one as well.
5. *Final states.* For every text `T`, the accepting states are exactly those reached from the
   state of `T` by zero or more suffix links.
6. *Size.* `N T ≤ T.length * (T.length + 1) / 2 + 1` for every text `T`. For distinct letters `a`
   and `b` and every `k`, the strings `a^i b^j` are pairwise distinct for distinct pairs `(i, j)`,
   those with `i, j ≤ k` are substrings of `a^k b^k`, and `k * k ≤ N (a^k b^k)`.
7. *Word size.* Some `w` with `WordRAM.FineGrainedWidth w` and some `S` satisfy `Fits T w S` for
   every text `T`.

The program, its memory layout and its instruction counts are derived here.

Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14 (1995), 249–260, §2,
Algorithm 1 and Theorem 1, https://doi.org/10.1007/BF01206331 (not read; unverified). -/
theorem suffixTrie_online_output_sensitive (σ : ℕ) :
    (∀ (T P : List (Fin σ)) (w S : ℕ → ℕ) (input : Fin (T.length + 1) → BitVec (w (T.length + 1))),
      Fits T w S → P <+: T → (∀ i, i.val ≤ P.length → input i = inputWords T _ i) →
      ∃ s, runFor (onlineProgram σ) (10 * Nat.card (State P) + 14 * P.length)
          (initialState (S (T.length + 1)) input) = some s ∧
        StoresTrie P T.length s.mem (trieAddress T.length P) ∧
        ∀ c (h : c < S (T.length + 1)),
          T.length + 1 + (σ + 2) * Nat.card (State P) ≤ c → s.mem ⟨c, h⟩ = 0) ∧
    (∀ (T : List (Fin σ)) (w S : ℕ → ℕ), Fits T w S →
      ∃ s, WordRAM.RunsIn (onlineProgram σ) w S (inputWords T (w (T.length + 1)))
          (10 * Nat.card (State T) + 18 * T.length + 4) s ∧
        StoresTrie T T.length s.mem (trieAddress T.length T) ∧
        ∀ u : State T,
          (u ∈ (automaton T).accept → Holds s.mem (trieAddress T.length T u + 1) 1) ∧
          (u ∉ (automaton T).accept → Holds s.mem (trieAddress T.length T u + 1) 0)) ∧
    (∀ T : List (Fin σ), T.length < Nat.card (State T) ∧
      10 * Nat.card (State T) + 18 * T.length + 4 ≤ 28 * Nat.card (State T)) ∧
    (∀ (T : List (Fin σ)) (w S t : ℕ) (program : List Instruction) (s : WordRAM.State w S)
      (addr : State T → ℕ), runFor program t (initialState S (inputWords T w)) = some s →
        StoresTrie T T.length s.mem addr → Nat.card (State T) ≤ t + 1) ∧
    (∀ (P : List (Fin σ)) (a : Fin σ),
      creationOrder (P ++ [a]) = creationOrder P ++ newLabels P a ∧
      (∀ x, x ∈ newLabels P a ↔ x <:+: P ++ [a] ∧ ¬ x <:+: P) ∧
      (∀ x ∈ newLabels P a, ∃ y, y <:+ P ∧ x = y ++ [a]) ∧
      ∀ x y, y <:+ x → x ++ [a] <:+: P → y ++ [a] <:+: P) ∧
    (∀ (T : List (Fin σ)) (s : State T), s ∈ (automaton T).accept ↔
      Relation.ReflTransGen (SuffixLink T) ⟨T, List.infix_rfl⟩ s) ∧
    (∀ T : List (Fin σ), Nat.card (State T) ≤ T.length * (T.length + 1) / 2 + 1) ∧
    (∀ a b : Fin σ, a ≠ b →
      (Function.Injective fun p : ℕ × ℕ => List.replicate p.1 a ++ List.replicate p.2 b) ∧
      ∀ k : ℕ, (∀ i j, i ≤ k → j ≤ k → List.replicate i a ++ List.replicate j b <:+:
          List.replicate k a ++ List.replicate k b) ∧
        k * k ≤ Nat.card (State (List.replicate k a ++ List.replicate k b))) ∧
    ∃ w S : ℕ → ℕ, WordRAM.FineGrainedWidth w ∧ ∀ T : List (Fin σ), Fits T w S := by
  refine ⟨?_, ?_, ?_, fun T w S t program s addr => card_state_le_of_storesTrie, ?_,
    mem_accept_iff_reflTransGen_suffixLink, card_state_le, ?_, exists_fineGrainedWidth_fits σ⟩
  · intro T P w S input hfit hPT hin
    obtain ⟨s, R, M, hs, hsim, -, hrep⟩ := run_checkpoint hfit hPT hin
    obtain ⟨hwS, hroom⟩ := hfit
    rw [← length_creationOrder] at hroom
    have hN := Nat.mul_le_mul_left (σ + 2) (length_creationOrder_le hPT)
    refine ⟨s, hs, hrep.storesTrie (hwS _).2 (by omega) hsim, fun c hc hle => ?_⟩
    rw [← length_creationOrder] at hle
    rw [hsim.mem]
    simp only [hrep.fresh c hle]
    rfl
  · intro T w S hfit
    obtain ⟨s, R, M, hs, hsim, hregs, hrep⟩ := run_checkpoint hfit List.prefix_rfl fun _ _ => rfl
    obtain ⟨hwS, hroom⟩ := hfit
    rw [← length_creationOrder] at hroom
    rw [ite_eq_left rfl] at hsim
    obtain ⟨R', M', hrun, hrep'⟩ := run_marks (by omega) hroom T R M List.suffix_rfl hregs
      ⟨hrep.arc, hrep.link_nil, hrep.link_cons, fun x hx => by
        rw [hrep.mark x hx, ite_eq_right]
        rintro ⟨h1, h2⟩
        have := h1.length_le
        omega, hrep.fresh⟩
    obtain ⟨s', hs', hsim'⟩ := hsim.run (hwS _).2 hrun
    refine ⟨s', (WordRAM.runsIn_iff ..).2 ⟨hwS, ?_⟩, hrep'.storesTrie (hwS _).2 hroom hsim', ?_⟩
    · have h := runExact_of_runFor (runFor_trans hs hs') (by rw [hsim'.pc]; exact Nat.le_refl 35)
      rw [show 10 * Nat.card (State T) + 14 * T.length + 4 * (T.length + 1) =
        10 * Nat.card (State T) + 18 * T.length + 4 by omega] at h
      exact h
    · intro u
      have hu := (mem_creationOrder T _).2 u.2
      have hlt := (addr_lt (B := T.length + 1) hu (i := 1) (by omega)).trans_le hroom
      have hm := hrep'.mark _ hu
      refine ⟨fun ha => hsim'.holds (hwS _).2 hlt ?_ (hm.trans (ite_eq_left ha)),
        fun ha => hsim'.holds (hwS _).2 hlt ?_ (hm.trans (ite_eq_right ha))⟩ <;> omega
  · intro T
    have := length_lt_card_state T
    exact ⟨this, by omega⟩
  · refine fun P a => ⟨creationOrder_concat P a, fun x => mem_newLabels P x a, fun x hx => ?_,
      fun x y => extension_infix_of_suffix⟩
    obtain ⟨h1, h2⟩ := (mem_newLabels P x a).1 hx
    exact ((infix_concat_iff_exists P x a).1 h1).resolve_left h2
  · exact fun a b hab => ⟨replicate_append_replicate_injective hab, fun k =>
      ⟨fun i j => replicate_append_replicate_infix a b, sq_le_card_state hab k⟩⟩

end Cslib.Algorithms.Lean.SuffixTrie.Online
