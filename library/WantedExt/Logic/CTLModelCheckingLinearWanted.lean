/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.CTL.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace Cslib.CTLModelCheckingLinearWanted

open Cslib.CTL

/-- Formula length counts each operator and atomic operand once. -/
def formulaLength {Atom : Type*} : Formula Atom → ℕ
  | .atom _ | .top => 1
  | .not f | .existsNext f | .existsGlobally f => 1 + formulaLength f
  | .and f g | .existsUntil f g | .forallUntil f g =>
      1 + formulaLength f + formulaLength g

/-- A register value has exactly three forms: `number` carrying a natural number,
`list` carrying a `List ℕ`, or `formula` carrying a CTL formula `Formula Atom`. -/
inductive Value (Atom : Type*) where
  | number : ℕ → Value Atom
  | list : List ℕ → Value Atom
  | formula : Formula Atom → Value Atom

def Value.toNat {Atom : Type*} : Value Atom → ℕ
  | .number n => n
  | _ => 0

/-- The primitive operations are `constant n`, with `n : ℕ`; `copy`, `add`,
`subtract`, `less`, `equal`, `load`; `nil`, `cons`, `head`, `tail`, `isNil`;
and `tag`, `left`, `right`, `successors`, `label`. Their results are defined by
`evaluate`. -/
inductive Operation where
  | constant : ℕ → Operation
  | copy | add | subtract | less | equal | load
  | nil | cons | head | tail | isNil
  | tag | left | right | successors | label

/-- An instruction has one of four forms. All register addresses and program counters
are natural numbers.
* `assign destination operation first second next` evaluates `operation` on
  `memory first` and `memory second`, writes the result to `destination`, and jumps to `next`.
* `store address source next` writes `memory source` to `(memory address).toNat`
  and jumps to `next`.
* `branch condition yes no` jumps to `no` if `(memory condition).toNat = 0`,
  and to `yes` otherwise.
* `halt` stops execution. -/
inductive Instruction where
  | assign (destination : ℕ) (operation : Operation) (first second next : ℕ)
  | store (address source next : ℕ)
  | branch (condition yes no : ℕ)
  | halt

structure Machine (Atom : Type*) where
  pc : ℕ
  memory : ℕ → Value Atom

/-- Evaluate a primitive operation on values `x` and `y`, with the given `memory`,
successor array, and Boolean atom-label interface `test`.
* `constant n` returns `.number n`; `copy` returns `x`.
* `add` and `subtract` return `.number (x.toNat + y.toNat)` and
  `.number (x.toNat - y.toNat)`, respectively; natural-number subtraction is truncated.
  `less` and `equal` return `.number 1` when `x.toNat < y.toNat` and
  `x.toNat = y.toNat`, respectively, and `.number 0` otherwise.
  In every use of `toNat`, a nonnumeric value coerces to zero.
* `load` returns `memory x.toNat`; `nil` returns `.list []`.
* `cons` returns `.list (x.toNat :: xs)` when `y = .list xs`,
  and `.list [x.toNat]` when `y` is not a list.
* `head` returns `.number n` when `x = .list (n :: xs)`, and `.number 0` otherwise.
  `tail` returns `.list xs` when `x = .list (n :: xs)`, and `.list []` otherwise.
  Thus these defaults apply both to empty lists and to nonlists.
* `isNil` returns `.number 1` only when `x = .list []`, and `.number 0` otherwise.
* `tag` returns a numeric formula tag: atom = 0, top = 1, not = 2, and = 3,
  EX (`existsNext`) = 4, EU (`existsUntil`) = 5, EG (`existsGlobally`) = 6,
  and AU (`forallUntil`) = 7. A nonformula receives `.number 8`.
* `left` returns `.formula f` for the operand of not, EX, or EG, or the first operand
  of and, EU, or AU. `right` returns `.formula g` for the second operand of and, EU,
  or AU. Either operation returns `.number 0` if `x` has no such formula child.
* `successors` returns the successor list at index `x.toNat` as a `Value.list`,
  or `.list []` when that index is out of range.
* `label` returns `.number 1` exactly when `y = .formula (.atom a)`,
  `x.toNat < successors.size`, and `test` is true for that state index and atom `a`.
  It returns `.number 0` when the test is false, the state is out of range,
  or `y` is not an atom formula.

The intended computational model treats each primitive operation, including `test`, as
unit cost and treats lists and formula subtrees as shared references, without traversal or
copying by these operations. The successor array is materialized input. These are cost-model
conventions, not properties proved by this definition. -/
def evaluate {Atom : Type*} (successors : Array (List ℕ))
    (test : Fin successors.size → Atom → Bool) (memory : ℕ → Value Atom)
    (operation : Operation) (x y : Value Atom) : Value Atom :=
  match operation with
  | .constant n => .number n
  | .copy => x
  | .add => .number (x.toNat + y.toNat)
  | .subtract => .number (x.toNat - y.toNat)
  | .less => .number (if x.toNat < y.toNat then 1 else 0)
  | .equal => .number (if x.toNat = y.toNat then 1 else 0)
  | .load => memory x.toNat
  | .nil => .list []
  | .cons => match y with
      | .list xs => .list (x.toNat :: xs)
      | _ => .list [x.toNat]
  | .head => match x with
      | .list (n :: _) => .number n
      | _ => .number 0
  | .tail => match x with
      | .list (_ :: xs) => .list xs
      | _ => .list []
  | .isNil => match x with
      | .list [] => .number 1
      | _ => .number 0
  | .tag => .number (match x with
      | .formula (.atom _) => 0
      | .formula .top => 1
      | .formula (.not _) => 2
      | .formula (.and _ _) => 3
      | .formula (.existsNext _) => 4
      | .formula (.existsUntil _ _) => 5
      | .formula (.existsGlobally _) => 6
      | .formula (.forallUntil _ _) => 7
      | _ => 8)
  | .left => match x with
      | .formula (.not f) | .formula (.existsNext f) | .formula (.existsGlobally f)
      | .formula (.and f _) | .formula (.existsUntil f _) | .formula (.forallUntil f _) =>
          .formula f
      | _ => .number 0
  | .right => match x with
      | .formula (.and _ g) | .formula (.existsUntil _ g) | .formula (.forallUntil _ g) =>
          .formula g
      | _ => .number 0
  | .successors => .list (successors[x.toNat]?.getD [])
  | .label => match y with
      | .formula (.atom a) =>
          if h : x.toNat < successors.size then
            .number (if test ⟨x.toNat, h⟩ a then 1 else 0)
          else .number 0
      | _ => .number 0

/-- Execute the instruction at `m.pc`.
* `assign destination operation first second next` updates `m.memory` at `destination`
  with `evaluate successors test m.memory operation (m.memory first) (m.memory second)`
  and sets `pc` to `next`.
* `store address source next` updates `m.memory` at `(m.memory address).toNat`
  with `m.memory source` and sets `pc` to `next`.
* `branch condition yes no` preserves memory and sets `pc` to `no` when
  `(m.memory condition).toNat = 0`, and to `yes` otherwise.
A missing instruction or `halt` leaves the entire machine unchanged. -/
def step {Atom : Type*} (program : Array Instruction) (successors : Array (List ℕ))
    (test : Fin successors.size → Atom → Bool) (m : Machine Atom) : Machine Atom :=
  match program[m.pc]? with
  | some (.assign destination operation first second next) =>
      ⟨next, Function.update m.memory destination
        (evaluate successors test m.memory operation (m.memory first) (m.memory second))⟩
  | some (.store address source next) =>
      ⟨next, Function.update m.memory (m.memory address).toNat (m.memory source)⟩
  | some (.branch condition yes no) =>
      { m with pc := if (m.memory condition).toNat = 0 then no else yes }
  | _ => m

/-- The initial machine has `pc = 0`. Memory address 0 contains `.number n`,
address 1 contains `.formula f`, and every other address contains `.number 0`. -/
def initial {Atom : Type*} (n : ℕ) (f : Formula Atom) : Machine Atom :=
  ⟨0, fun address =>
    if address = 0 then .number n else if address = 1 then .formula f else .number 0⟩

/-- For a finite Kripke structure with a total transition relation, one finite RAM program
and one positive constant, uniform over all input types, structures, and formulas, determine
satisfaction of every CTL formula at every state in `O(length(f) * (|S| + |R|))` unit-cost
operations, where `length(f)` is `formulaLength f`. States are indexed by `index`;
successor lists are in range, contain each edge once, and correspond exactly to transitions
after forgetting their labels. The Boolean interface `test` supplies correct constant-time
atom-label tests.

The witnessing program, started by `initial successors.size f`, reaches `halt` and leaves
memory address 0 specifying the base address `(final.memory 0).toNat` of the Boolean answer
array. At this base plus `(index s).val`, it stores numeric 1 or 0 according as `f` is or is
not satisfied at `s`, for every state `s`.

The cost counts instruction execution, including any construction of reverse adjacency or
work lists. Under the intended unit-cost and shared-reference conventions, every instruction
uses only a bounded number of primitive operations. The exact bound is
`time ≤ C * (formulaLength f * (successors.size + (successors.toList.map List.length).sum) + 1)`.
The additive constant accommodates the empty structure. No finiteness of the atom or label
types is required.

Source: E. M. Clarke, E. A. Emerson and A. P. Sistla, "Automatic verification of finite-state
concurrent systems using temporal logic specifications", ACM Transactions on Programming
Languages and Systems 8(2):244–263 (1986), Sections 2–3 and Theorem 3.1. -/
public theorem_wanted model_checking_linear_time :
    ∃ (program : Array Instruction) (C : ℕ), 0 < C ∧
      ∀ (State Atom Label : Type*) (successors : Array (List ℕ))
        (index : State ≃ Fin successors.size) (lts : Cslib.LTS State Label)
        (valuation : State → Atom → Prop) (test : Fin successors.size → Atom → Bool),
        (∀ s : Fin successors.size, ∀ t ∈ successors[s], t < successors.size) →
        (∀ s : Fin successors.size, (successors[s]).Nodup) →
        (∀ s t : State, (index t).val ∈ successors[index s] ↔ ∃ a, lts.Tr s a t) →
        Serial lts →
        (∀ s a, test (index s) a = true ↔ valuation s a) →
        ∀ f : Formula Atom, ∃ (time : ℕ) (final : Machine Atom),
          Nat.iterate (step program successors test) time (initial successors.size f) = final ∧
          program[final.pc]? = some .halt ∧
          (∀ s : State, ∃ b : Bool,
            final.memory ((final.memory 0).toNat + (index s).val) =
              .number (if b then 1 else 0) ∧
            (b = true ↔ Satisfies lts valuation s f)) ∧
          time ≤ C * (formulaLength f *
            (successors.size + (successors.toList.map List.length).sum) + 1)

end Cslib.CTLModelCheckingLinearWanted
