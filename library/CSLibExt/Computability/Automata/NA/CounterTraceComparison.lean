/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.MultiDiscountedSum
public import CSLibExt.Computability.Decidability.TwoRegisterMinsky
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Two-counter command traces and integral discounted-sum automata

The input is a list of commands, with in-range jumps and a prescribed guard before each
counter decrement. The machine uses two-register Minsky configurations, but a conditional
jump leaves both registers unchanged, unlike a combined test and decrement. Halting at zero
requires an explicit halt with both registers empty, not just a missing instruction.

The output format is a finite table for an integral discounted-sum automaton over a finite
encoded alphabet. Both input lists and output tables have fixed encodings, independent of
whether a machine halts. The command-trace alphabet for a list of length `n` has `5 * n + 5`
letters.
-/

@[expose] public section

namespace Cslib.Automata.MultiDiscountedSum

open Cslib.Decidability

namespace CounterTrace

/-- A two-counter command, with registers `0` and `1` and zero-based instruction labels.
The two targets of `branch` are for a zero and a positive register, respectively.

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, machine definition. -/
inductive Command where
  /-- Increment a register and advance. -/
  | inc (c : Fin 2)
  /-- Decrement a positive register and advance. -/
  | dec (c : Fin 2)
  /-- Jump unconditionally. -/
  | jump (k : ℕ)
  /-- Jump to `z` if register `c` is zero and to `p` otherwise. -/
  | branch (c : Fin 2) (z p : ℕ)
  /-- Stop. -/
  | halt
  deriving DecidableEq

/-- Encode a command by a tag and its operands, using `none` for halt. -/
instance Command.instPrimcodable : Primcodable Command :=
  Primcodable.ofEquiv (Option ((Fin 2 ⊕ Fin 2) ⊕ (ℕ ⊕ Fin 2 × ℕ × ℕ))) {
    toFun
      | .inc c => some (.inl (.inl c))
      | .dec c => some (.inl (.inr c))
      | .jump k => some (.inr (.inl k))
      | .branch c z p => some (.inr (.inr (c, z, p)))
      | .halt => none
    invFun
      | some (.inl (.inl c)) => .inc c
      | some (.inl (.inr c)) => .dec c
      | some (.inr (.inl k)) => .jump k
      | some (.inr (.inr (c, z, p))) => .branch c z p
      | none => .halt
    left_inv a := by cases a <;> rfl
    right_inv a := by rcases a with _ | ((_ | _) | (_ | ⟨_, _, _⟩)) <;> rfl }

/-- The explicit jump targets of a command, counting both arms of a conditional jump. -/
def Command.targets : Command → List ℕ
  | .jump k => [k]
  | .branch _ z p => [z, p]
  | _ => []

/-- All explicit jump targets lie in the list. Each decrement at `j` is immediately preceded
by a test of the same register that loops on zero and jumps to `j` otherwise. No other
command can name `j` as a jump target.

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, restrictions on commands. -/
def IsMachine (M : List Command) : Prop :=
  (∀ a ∈ M, ∀ k ∈ a.targets, k < M.length) ∧
    ∀ (j : Fin M.length) (c : Fin 2), M[j] = .dec c →
      0 < j.val ∧ M[j.val - 1]? = some (.branch c (j.val - 1) j.val) ∧
      ∀ i : Fin M.length, j.val ∈ M[i].targets → i.val + 1 = j.val

/-- The jump bounds and decrement guards of a finite command list are decidable. -/
instance instDecidableIsMachine (M : List Command) : Decidable (IsMachine M) := by
  unfold IsMachine
  infer_instance

/-- A step between two Minsky configurations at labels of the command list. An increment
adds one and a decrement requires a positive register and subtracts one; both advance to
the next label. A jump preserves the registers, taking its specified target or, for a
conditional, the target selected by the zero test. There is no step from a halt, from a
missing command, or to a label outside the list.

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, run definition. -/
def Step (M : List Command) (s t : Minsky.Configuration) : Prop :=
  let v := s.val.regs
  t.val.pc < M.length ∧
    match M[s.val.pc]? with
    | some (.inc c) => t.val = ⟨s.val.pc + 1, Function.update v c.val (v c.val + 1)⟩
    | some (.dec c) => 0 < v c.val ∧
        t.val = ⟨s.val.pc + 1, Function.update v c.val (v c.val - 1)⟩
    | some (.jump k) => t.val = ⟨k, v⟩
    | some (.branch c z p) => t.val = ⟨if v c.val = 0 then z else p, v⟩
    | _ => False

/-- Starting at label zero with both registers zero, the list reaches an explicit halt with
both registers zero after finitely many steps, possibly none. An empty list does not qualify.

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, definition of 0-halting. -/
def ZeroHalts (M : List Command) : Prop :=
  ∃ t : Minsky.Configuration,
    Relation.ReflTransGen (Step M) ⟨counterInit [], by simp [counterInit]⟩ t ∧
      M[t.val.pc]? = some .halt ∧ t.val.regs 0 = 0 ∧ t.val.regs 1 = 0

/-- The trace alphabet for `n` commands. `none` denotes halt. In the left summand, the two
copies of `Fin 2` denote increments and decrements. In the right summand, a target label
comes with either no test (unconditional jump) or a register in one of two copies of `Fin 2`
(zero and positive branches, respectively).

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, alphabet in the lemma. -/
abbrev Letter (n : ℕ) := Option ((Fin 2 ⊕ Fin 2) ⊕ Fin n × Option (Fin 2 ⊕ Fin 2))

/-- For any number `n` of commands, the trace alphabet has four updates, one halt and five
jumps per label. -/
theorem card_letter (n : ℕ) : Fintype.card (Letter n) = 5 * n + 5 := by
  simp [Letter, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  omega

end CounterTrace

/-- A finite description of an integral discounted-sum automaton. States are numbered from
zero. An edge key consists of the source, encoded letter and destination. Its data `(a, b, d)`
stand for rational weight `a / (b + 1)` and integer discount factor `d + 2`. -/
structure IntegralTable where
  /-- Number of states. -/
  size : ℕ
  /-- Initial state numbers. Out-of-range entries are ignored. -/
  initial : List ℕ
  /-- Transition data, with the first entry for each key taking precedence. -/
  edges : List ((ℕ × ℕ × ℕ) × ℤ × ℕ × ℕ)

namespace IntegralTable

/-- Encode a table by the product of its state count, initial list and edge list. -/
instance instPrimcodable : Primcodable IntegralTable :=
  Primcodable.ofEquiv (ℕ × List ℕ × List ((ℕ × ℕ × ℕ) × ℤ × ℕ × ℕ)) {
    toFun T := (T.size, T.initial, T.edges)
    invFun x := ⟨x.1, x.2.1, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- Look up the first entry for two states of `T` and a letter of an encoded alphabet. -/
def lookup (T : IntegralTable) {α : Type} [enc : Encodable α] (e : Fin T.size × α × Fin T.size) :
    Option (ℤ × ℕ × ℕ) :=
  T.edges.lookup (e.1.val, Encodable.encode e.2.1, e.2.2.val)

/-- Decode `T` over a finite encoded alphabet. The starts are the listed states in range.
A triple is a transition exactly when its lookup succeeds, with data `(a, b, d)` giving
weight `a / (b + 1)` and discount `d + 2`. There is no totality requirement. -/
def toAutomaton (T : IntegralTable) (α : Type) [fin : Finite α] [enc : Encodable α] :
    MultiDiscountedSum (Fin T.size) α where
  toNA := {
    start := {q | q.val ∈ T.initial}
    Tr := fun q a r ↦ (T.lookup (q, a, r)).isSome }
  weight e :=
    let data := (T.lookup e.val).get e.property
    (data.1 : ℚ) / (data.2.1 + 1)
  discount e := ((T.lookup e.val).get e.property).2.2 + 2
  one_lt_discount e := by
    exact_mod_cast (show 1 < ((T.lookup e.val).get e.property).2.2 + 2 by omega)

/-- Every table over a finite encoded alphabet decodes to an automaton with integral
discount factors. -/
theorem isIntegral (T : IntegralTable) (α : Type) [fin : Finite α] [enc : Encodable α] :
    (T.toAutomaton α).IsIntegral := by
  intro e
  refine ⟨(((T.lookup e.val).get e.property).2.2 : ℤ) + 2, ?_⟩
  simp [toAutomaton]

end IntegralTable

end Cslib.Automata.MultiDiscountedSum
