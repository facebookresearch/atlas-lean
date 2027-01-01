/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Structured stack programs and their multi-tape machines

A small structured language for space-bounded computations on CSLib's multi-tape model. A store
holds a finite register, finitely many Boolean stacks, the position of the read-only input head
and the word written so far on the output. Atomic actions read the register, the input symbol and
the top of every stack, and act on all of them at once; programs combine actions by sequencing,
branching and looping.

`Exec x B p S T` says that the program `p` takes the store `S` to the store `T` on the input `x`,
every stack staying of length at most `B` throughout. `exists_machine` compiles a program into one
binary finite-state multi-tape machine with one work tape per stack: whenever the program takes
the initial store to `T` within `B`, the machine halts with the output of `T` and visits at most
`B + 1` cells of each work tape.

## Main definitions

- `StackProgram.StackOp`, `StackProgram.Act`: actions on one stack and on a whole store.
- `StackProgram.Prog`: structured programs.
- `StackProgram.Store`, `StackProgram.Exec`: stores and bounded executions.

## Main results

- `StackProgram.exists_machine`: the compiled machine, with its output and space.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing

variable {K σ : Type} {x : List Bool}

/-! ### Stores and actions -/

/-- **Input symbols.** The symbol of the input word `x` under an input head at position `p`, where
`0 ≤ p ≤ |x| + 1`: blank (`none`) at the two boundary positions `0` and `|x| + 1`, and the `p`-th
letter of `x` in between. -/
def inputAt (x : List Bool) (p : Fin (x.length + 2)) : Option Bool :=
  if p.val = 0 then none else x[p.val - 1]?

/-- **Stack operations.** What one action does to one Boolean stack: nothing, remove the top, push a
bit, or replace the top by a bit (pushing it on an empty stack). -/
inductive StackOp where
  /-- Leave the stack unchanged. -/
  | keep
  /-- Remove the top, if any. -/
  | pop
  /-- Push the bit `b`. -/
  | push (b : Bool)
  /-- Replace the top by the bit `b`, or push `b` on an empty stack. -/
  | repl (b : Bool)

/-- **Effect of a stack operation.** The stack after an operation, where a stack is the list of its
bits, the top first: `keep` leaves it unchanged, `pop` removes the top, if any, `push b` puts the
bit `b` on top, and `repl b` replaces the top by `b`, or puts `b` on an empty stack. -/
def StackOp.apply : StackOp → List Bool → List Bool
  | .keep, l => l
  | .pop, l => l.tail
  | .push b, l => b :: l
  | .repl b, l => b :: l.tail

/-- The operation `keep` leaves every stack unchanged. -/
@[simp] lemma StackOp.apply_keep (l : List Bool) : StackOp.keep.apply l = l := rfl

/-- The operation `pop` removes the top of a stack, and leaves the empty stack empty. -/
@[simp] lemma StackOp.apply_pop (l : List Bool) : StackOp.pop.apply l = l.tail := rfl

/-- The operation `push b` puts the bit `b` on top of a stack. -/
@[simp] lemma StackOp.apply_push (b : Bool) (l : List Bool) :
    (StackOp.push b).apply l = b :: l := rfl

/-- The operation `repl b` replaces the top of a stack by the bit `b`, and turns the empty stack
into the one that holds just `b`. -/
@[simp] lemma StackOp.apply_repl (b : Bool) (l : List Bool) :
    (StackOp.repl b).apply l = b :: l.tail := rfl

/-- **Actions.** What one atomic action of a program with the stacks `K` and the registers `σ` does:
the new register, an operation on every stack, a move of the input head and an optional output
symbol. Unless they are given, no stack changes, the input head stays and nothing is written. -/
structure Act (K σ : Type) where
  /-- The new register. -/
  reg : σ
  /-- The operation on each stack. -/
  stk : K → StackOp := fun _ => .keep
  /-- The move of the input head. -/
  mv : SignType := 0
  /-- The symbol written on the output, if any. -/
  emit : Option Bool := none

/-- **Stores.** A register in `σ`, a Boolean stack for every name in `K`, the position of the input
head on the input word `x`, and the output written so far. -/
@[ext]
structure Store (K σ : Type) (x : List Bool) where
  /-- The register. -/
  reg : σ
  /-- The stacks, tops first. -/
  stk : K → List Bool
  /-- The position of the input head, from `0` to `|x| + 1`. -/
  pos : Fin (x.length + 2)
  /-- The output written so far. -/
  out : List Bool

/-- The value on a store of a function `f` of the register, the input symbol and the stack tops: `f`
is applied to the register, to the symbol under the input head and to the tops of all stacks, the
top of an empty stack being `none`. -/
def Store.eval {α : Type} (S : Store K σ x)
    (f : σ → Option Bool → (K → Option Bool) → α) : α :=
  f S.reg (inputAt x S.pos) (fun k => (S.stk k).head?)

/-- **Effect of an action.** The store after an action: the register is replaced, every stack
undergoes its operation, the input head moves, except that it stays where it is on an attempt to
leave the positions `0, …, |x| + 1`, and the output symbol, if any, is appended to the output. -/
def Act.run (a : Act K σ) (S : Store K σ x) : Store K σ x :=
  ⟨a.reg, fun k => (a.stk k).apply (S.stk k), moveInputPos S.pos a.mv, S.out ++ a.emit.toList⟩

/-- Every stack of the store `S` has length at most `B`. -/
def Store.Fits (S : Store K σ x) (B : ℕ) : Prop := ∀ k, (S.stk k).length ≤ B

/-- The initial store with register `r₀`: all stacks are empty, the input head is at position `1`,
where the first letter of a nonempty input word is, and nothing has been written. -/
def Store.init (r₀ : σ) : Store K σ x := ⟨r₀, fun _ => [], 1, []⟩

/-! ### Programs -/

/-- **Stack programs.** Programs with the stacks `K` and the registers `σ`, built from atomic
actions by sequencing, branching and looping. The action that is taken and the outcome of a test
depend on the register, the input symbol and the stack tops. -/
inductive Prog (K σ : Type) where
  /-- One atomic action, chosen from the register, the input symbol and the stack tops. -/
  | act (f : σ → Option Bool → (K → Option Bool) → Act K σ)
  /-- The program `p` followed by the program `q`. -/
  | seq (p q : Prog K σ)
  /-- The program `p` if the test `c` holds, and `q` otherwise. -/
  | ite (c : σ → Option Bool → (K → Option Bool) → Bool) (p q : Prog K σ)
  /-- The program `p` repeated as long as the test `c` holds. -/
  | loop (c : σ → Option Bool → (K → Option Bool) → Bool) (p : Prog K σ)

/-- Sequencing of programs: `p ;; q` runs the program `p` and then the program `q`. -/
scoped infixr:60 " ;; " => Prog.seq

/-- **Bounded execution.** `Exec x B p S T` says that on the input word `x` the program `p` takes
the store `S` to the store `T`, all stacks being of length at most `B` in every store on the way,
`S` and `T` included. An atomic action is executed in one step; a sequence by executing its two
parts in turn; a test by executing the branch it selects; and a loop by stopping if its test fails,
and otherwise by executing its body and then the loop again. -/
inductive Exec (x : List Bool) (B : ℕ) :
    Prog K σ → Store K σ x → Store K σ x → Prop
  /-- An atomic action is executed in one step. -/
  | act {f : σ → Option Bool → (K → Option Bool) → Act K σ} {S : Store K σ x} (h : S.Fits B)
      (h' : ((S.eval f).run S).Fits B) : Exec x B (.act f) S ((S.eval f).run S)
  /-- The two parts of a sequence are executed in turn. -/
  | seq {p q : Prog K σ} {S T U : Store K σ x} (h : Exec x B p S T) (h' : Exec x B q T U) :
      Exec x B (.seq p q) S U
  /-- If the test holds, the first branch is executed. -/
  | iteT {c : σ → Option Bool → (K → Option Bool) → Bool} {p q : Prog K σ} {S T : Store K σ x}
      (hS : S.Fits B) (hc : S.eval c = true) (h : Exec x B p S T) : Exec x B (.ite c p q) S T
  /-- If the test fails, the second branch is executed. -/
  | iteF {c : σ → Option Bool → (K → Option Bool) → Bool} {p q : Prog K σ} {S T : Store K σ x}
      (hS : S.Fits B) (hc : S.eval c = false) (h : Exec x B q S T) : Exec x B (.ite c p q) S T
  /-- A loop whose test fails stops at once. -/
  | loopF {c : σ → Option Bool → (K → Option Bool) → Bool} {p : Prog K σ} {S : Store K σ x}
      (hS : S.Fits B) (hc : S.eval c = false) : Exec x B (.loop c p) S S
  /-- A loop whose test holds executes its body and then the loop again. -/
  | loopT {c : σ → Option Bool → (K → Option Bool) → Bool} {p : Prog K σ} {S T U : Store K σ x}
      (hS : S.Fits B) (hc : S.eval c = true) (h : Exec x B p S T)
      (h' : Exec x B (.loop c p) T U) : Exec x B (.loop c p) S U

/-! ### Labelled micro-steps -/

/- One step of a labelled machine whose heads stand on the tops of its stacks: the next label
(`none` to stop), the new register, a write and a move on each tape, a move of the input head and
an optional output symbol. -/
private structure Micro (K σ L : Type) where
  /- the next label -/
  next : Option L
  /- the new register -/
  reg : σ
  /- the write and the move on each tape -/
  tape : K → Option (Option Bool) × SignType := fun _ => (none, 0)
  /- the move of the input head -/
  mv : SignType := 0
  /- the output symbol -/
  emit : Option Bool := none

/- The labels of the machine of a program. -/
private def Prog.Lbl : Prog K σ → Type
  | .act _ => Option (K → Option Bool)
  | .seq p q => p.Lbl ⊕ q.Lbl
  | .ite _ p q => Option (p.Lbl ⊕ q.Lbl)
  | .loop _ p => Option p.Lbl

/- The first label of a program. -/
private def Prog.start : (p : Prog K σ) → p.Lbl
  | .act _ => (none : Option (K → Option Bool))
  | .seq p _ => Sum.inl p.start
  | .ite _ p q => (none : Option (p.Lbl ⊕ q.Lbl))
  | .loop _ p => (none : Option p.Lbl)

/- The first half of a stack operation on a tape whose head stands on the top `t`. -/
private def StackOp.first : StackOp → Option Bool → Option (Option Bool) × SignType
  | .keep, _ => (none, 0)
  | .pop, none => (none, 0)
  | .pop, some _ => (some none, -1)
  | .push _, _ => (none, 1)
  | .repl _, none => (none, 1)
  | .repl b, some _ => (some (some b), 0)

/- The bit left to write in the second half of a stack operation. -/
private def StackOp.pend : StackOp → Option Bool → Option Bool
  | .push b, _ => some b
  | .repl b, none => some b
  | _, _ => none

/- The micro-steps of a program. -/
private def Prog.micro :
    (p : Prog K σ) → p.Lbl → σ → Option Bool → (K → Option Bool) → Micro K σ p.Lbl
  | .act f, l, r, i, t =>
    match (show Option (K → Option Bool) from l) with
    | none =>
      ⟨some (some fun k => ((f r i t).stk k).pend (t k) : Option (K → Option Bool)), (f r i t).reg,
        fun k => ((f r i t).stk k).first (t k), (f r i t).mv, (f r i t).emit⟩
    | some w => ⟨none, r, fun k => ((w k).map some, 0), 0, none⟩
  | .seq p q, l, r, i, t =>
    match (show p.Lbl ⊕ q.Lbl from l) with
    | .inl l =>
      ⟨some ((p.micro l r i t).next.elim (Sum.inr q.start) Sum.inl), (p.micro l r i t).reg,
        (p.micro l r i t).tape, (p.micro l r i t).mv, (p.micro l r i t).emit⟩
    | .inr l =>
      ⟨(q.micro l r i t).next.map Sum.inr, (q.micro l r i t).reg, (q.micro l r i t).tape,
        (q.micro l r i t).mv, (q.micro l r i t).emit⟩
  | .ite c p q, l, r, i, t =>
    match (show Option (p.Lbl ⊕ q.Lbl) from l) with
    | none =>
      ⟨some (some (bif c r i t then .inl p.start else .inr q.start) : Option (p.Lbl ⊕ q.Lbl)), r,
        fun _ => (none, 0), 0, none⟩
    | some (.inl l) =>
      ⟨(p.micro l r i t).next.map fun l => (some (.inl l) : Option (p.Lbl ⊕ q.Lbl)),
        (p.micro l r i t).reg, (p.micro l r i t).tape, (p.micro l r i t).mv, (p.micro l r i t).emit⟩
    | some (.inr l) =>
      ⟨(q.micro l r i t).next.map fun l => (some (.inr l) : Option (p.Lbl ⊕ q.Lbl)),
        (q.micro l r i t).reg, (q.micro l r i t).tape, (q.micro l r i t).mv, (q.micro l r i t).emit⟩
  | .loop c p, l, r, i, t =>
    match (show Option p.Lbl from l) with
    | none =>
      ⟨bif c r i t then some (some p.start : Option p.Lbl) else none, r, fun _ => (none, 0), 0,
        none⟩
    | some l =>
      ⟨some ((p.micro l r i t).next : Option p.Lbl), (p.micro l r i t).reg, (p.micro l r i t).tape,
        (p.micro l r i t).mv, (p.micro l r i t).emit⟩

/- Every program over finitely many stacks has finitely many labels. -/
private instance Prog.finite_lbl [Finite K] : (p : Prog K σ) → Finite p.Lbl
  | .act _ => inferInstanceAs (Finite (Option (K → Option Bool)))
  | .seq p q =>
    have _h₁ := Prog.finite_lbl p
    have _h₂ := Prog.finite_lbl q
    inferInstanceAs (Finite (p.Lbl ⊕ q.Lbl))
  | .ite _ p q =>
    have _h₁ := Prog.finite_lbl p
    have _h₂ := Prog.finite_lbl q
    inferInstanceAs (Finite (Option (p.Lbl ⊕ q.Lbl)))
  | .loop _ p =>
    have := Prog.finite_lbl p
    inferInstanceAs (Finite (Option p.Lbl))

/-! ### Raw tapes -/

/- The tapes, heads, input head and output of a machine with one tape per stack. -/
@[ext]
private structure Raw (K : Type) (x : List Bool) where
  /- the tapes -/
  tape : K → ℤ → Option Bool
  /- the heads -/
  head : K → ℤ
  /- the input head -/
  pos : Fin (x.length + 2)
  /- the output -/
  out : List Bool

/- A stack written on a tape: its bottom at cell `1`, its top at the cell of its length. -/
private def stackTape (l : List Bool) (z : ℤ) : Option Bool :=
  if 1 ≤ z then l.reverse[(z - 1).toNat]? else none

/- The tapes holding the stacks of a store, each head on the top of its stack. -/
private def Store.raw (S : Store K σ x) : Raw K x :=
  ⟨fun k => stackTape (S.stk k), fun k => ((S.stk k).length : ℤ), S.pos, S.out⟩

/- The effect of a micro-step on the tapes. -/
private def Micro.run {L : Type} (m : Micro K σ L) (c : Raw K x) : Raw K x :=
  ⟨fun k => match (m.tape k).1 with
    | none => c.tape k
    | some s => Function.update (c.tape k) (c.head k) s,
    fun k => c.head k + ((m.tape k).2 : ℤ), moveInputPos c.pos m.mv, c.out ++ m.emit.toList⟩

/- The micro-step taken by a labelled machine at a label, a register and given tapes. -/
private def stepAt {L : Type} (μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L) (l : L)
    (a : σ × Raw K x) : Micro K σ L :=
  μ l a.1 (inputAt x a.2.pos) fun k => a.2.tape k (a.2.head k)

/- One micro-step of a labelled machine, ending with every head between `0` and `B`. -/
private def MStep {L : Type} (μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L) (B : ℕ)
    (a b : Option L × σ × Raw K x) : Prop :=
  ∃ l, a.1 = some l ∧
    b = ((stepAt μ l a.2).next, (stepAt μ l a.2).reg, (stepAt μ l a.2).run a.2.2) ∧
    ∀ k, 0 ≤ b.2.2.head k ∧ b.2.2.head k ≤ B

/- Finitely many micro-steps. -/
private abbrev Reach {L : Type} (μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L)
    (B : ℕ) : Option L × σ × Raw K x → Option L × σ × Raw K x → Prop :=
  Relation.ReflTransGen (MStep μ B)

private lemma stackTape_length (l : List Bool) : stackTape l (l.length : ℤ) = l.head? := by
  unfold stackTape
  cases l with
  | nil => simp
  | cons b l =>
    rw [ite_eq_left (by simp)]
    have : (((b :: l).length : ℤ) - 1).toNat = l.reverse.length := by simp
    rw [this]
    simp

private lemma stackTape_cons (b : Bool) (l : List Bool) :
    stackTape (b :: l) = Function.update (stackTape l) ((l.length : ℤ) + 1) (some b) := by
  funext z
  unfold stackTape
  by_cases hz : z = (l.length : ℤ) + 1
  · subst hz
    rw [Function.update_self, ite_eq_left (by omega)]
    have : ((l.length : ℤ) + 1 - 1).toNat = l.reverse.length := by simp
    rw [this]
    simp
  · rw [Function.update_of_ne hz]
    split_ifs with h
    · by_cases h2 : (z - 1).toNat < l.length
      · rw [List.reverse_cons, List.getElem?_append_left (by simpa using h2)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

private lemma stackTape_tail (b : Bool) (l : List Bool) :
    Function.update (stackTape (b :: l)) ((l.length : ℤ) + 1) none = stackTape l := by
  rw [stackTape_cons, Function.update_idem]
  funext z
  by_cases hz : z = (l.length : ℤ) + 1
  · subst hz
    rw [Function.update_self]
    unfold stackTape
    rw [ite_eq_left (by omega), List.getElem?_eq_none (by simp)]
  · rw [Function.update_of_ne hz]

/- The two halves of a stack operation carry it out on the tape of the stack. -/
private lemma op_halves (o : StackOp) (l : List Bool) :
    (l.length : ℤ) + ((o.first l.head?).2 : ℤ) = ((o.apply l).length : ℤ) ∧
      (match (o.pend l.head?).map some with
        | none => (match (o.first l.head?).1 with
            | none => stackTape l
            | some s => Function.update (stackTape l) (l.length : ℤ) s)
        | some s => Function.update (match (o.first l.head?).1 with
            | none => stackTape l
            | some s => Function.update (stackTape l) (l.length : ℤ) s)
              ((l.length : ℤ) + ((o.first l.head?).2 : ℤ)) s) = stackTape (o.apply l) := by
  cases o with
  | keep => simp [StackOp.first, StackOp.pend]
  | pop =>
    cases l with
    | nil => simp [StackOp.first, StackOp.pend]
    | cons b l =>
      refine ⟨?_, ?_⟩
      · simp [StackOp.first, SignType.cast]
      · simpa [StackOp.first, StackOp.pend] using stackTape_tail b l
  | push b =>
    refine ⟨?_, ?_⟩
    · simp [StackOp.first]
    · simpa [StackOp.first, StackOp.pend] using (stackTape_cons b l).symm
  | repl b =>
    cases l with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp [StackOp.first]
      · simpa [StackOp.first, StackOp.pend] using (stackTape_cons b []).symm
    | cons a l =>
      refine ⟨?_, ?_⟩
      · simp [StackOp.first]
      · simp [StackOp.first, StackOp.pend, stackTape_cons]

/- Runs of a labelled machine carried along a relabelling. -/
private lemma Reach.lift {L L' : Type} {μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L}
    {μ' : L' → σ → Option Bool → (K → Option Bool) → Micro K σ L'} {B : ℕ} (φ : L → L')
    (ψ : Option L → Option L') (hψ : ∀ l, ψ (some l) = some (φ l))
    (hμ : ∀ l r i t, μ' (φ l) r i t = ⟨ψ (μ l r i t).next, (μ l r i t).reg, (μ l r i t).tape,
      (μ l r i t).mv, (μ l r i t).emit⟩)
    {a b : Option L × σ × Raw K x} (h : Reach μ B a b) :
    Reach μ' B (ψ a.1, a.2) (ψ b.1, b.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.tail ?_
    obtain ⟨l, hl, hb, hB⟩ := hs
    refine ⟨φ l, by rw [hl, hψ], ?_, hB⟩
    dsimp only [stepAt]
    rw [hμ, hb]
    rfl

private lemma Store.tops (S : Store K σ x) :
    (fun k => S.raw.tape k (S.raw.head k)) = fun k => (S.stk k).head? :=
  funext fun _ => stackTape_length _

private lemma Store.stepAt_raw {L : Type}
    (μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L) (l : L) (S : Store K σ x) :
    stepAt μ l (S.reg, S.raw) = μ l S.reg (inputAt x S.pos) fun k => (S.stk k).head? := by
  unfold stepAt
  rw [S.tops]
  rfl

private lemma Store.Fits.raw {S : Store K σ x} {B : ℕ} (h : S.Fits B) (k : K) :
    0 ≤ S.raw.head k ∧ S.raw.head k ≤ B :=
  ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (h k)⟩

/- A micro-step that only changes the label and the register leaves the tapes unchanged. -/
private lemma Micro.run_idle {L : Type} (n : Option L) (r : σ) (c : Raw K x) :
    (⟨n, r, fun _ => (none, 0), 0, none⟩ : Micro K σ L).run c = c := by
  refine Raw.ext rfl (funext fun _ => ?_) ?_ ?_ <;> simp [Micro.run]

private lemma MStep.idle {L : Type} {μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L}
    {B : ℕ} {l : L} {n : Option L} {S : Store K σ x} (hS : S.Fits B)
    (h : (μ l S.reg (inputAt x S.pos) fun k => (S.stk k).head?) =
      ⟨n, S.reg, fun _ => (none, 0), 0, none⟩) :
    MStep μ B (some l, S.reg, S.raw) (n, S.reg, S.raw) := by
  refine ⟨l, rfl, ?_, hS.raw⟩
  dsimp only
  rw [S.stepAt_raw, h, Micro.run_idle]

/- The two micro-steps of an action. -/
private lemma reach_act {f : σ → Option Bool → (K → Option Bool) → Act K σ} {S : Store K σ x}
    {B : ℕ} (h' : ((S.eval f).run S).Fits B) :
    Reach (Prog.act f).micro B (some (Prog.act f).start, S.reg, S.raw)
      (none, ((S.eval f).run S).reg, ((S.eval f).run S).raw) := by
  have hm₁ : stepAt (Prog.act f).micro (Prog.act f).start (S.reg, S.raw) =
      ⟨some (some fun k => ((S.eval f).stk k).pend (S.stk k).head? :
        Option (K → Option Bool)), (S.eval f).reg,
        fun k => ((S.eval f).stk k).first (S.stk k).head?, (S.eval f).mv, (S.eval f).emit⟩ :=
    S.stepAt_raw _ _
  have hhead : ∀ k, ((stepAt (Prog.act f).micro (Prog.act f).start
      (S.reg, S.raw)).run S.raw).head k = ((((S.eval f).run S).stk k).length : ℤ) := by
    intro k
    rw [hm₁]
    exact (op_halves ((S.eval f).stk k) (S.stk k)).1
  refine Relation.ReflTransGen.tail (.single ⟨(Prog.act f).start, rfl, rfl,
    fun k => ?_⟩) ⟨(some fun k => ((S.eval f).stk k).pend (S.stk k).head? :
      Option (K → Option Bool)), ?_, ?_, h'.raw⟩
  · change 0 ≤ ((stepAt _ _ _).run S.raw).head k ∧ ((stepAt _ _ _).run S.raw).head k ≤ B
    rw [hhead k]
    exact h'.raw k
  · dsimp only
    rw [hm₁]
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (S.eval f).reg = (stepAt _ _ _).reg
      rw [hm₁]
      rfl
    · dsimp only
      rw [hm₁]
      refine Raw.ext (funext fun k => ?_) (funext fun k => ?_) ?_ ?_
      · exact (op_halves ((S.eval f).stk k) (S.stk k)).2.symm
      · have := (op_halves ((S.eval f).stk k) (S.stk k)).1
        change ((((S.eval f).stk k).apply (S.stk k)).length : ℤ) = ((S.stk k).length : ℤ) +
          ((((S.eval f).stk k).first (S.stk k).head?).2 : ℤ) + ((0 : SignType) : ℤ)
        rw [this]
        simp
      · exact (moveInputPos_zero _).symm
      · exact (List.append_nil _).symm

/- **Executions run on the tapes.** An execution of a program is a run of its micro-steps, from
the tapes of the first store to those of the second. -/
private lemma Exec.reach {B : ℕ} {p : Prog K σ} {S T : Store K σ x} (h : Exec x B p S T) :
    Reach p.micro B (some p.start, S.reg, S.raw) (none, T.reg, T.raw) := by
  induction h with
  | act _ h' => exact reach_act h'
  | @seq p q S T U _ _ ih₁ ih₂ =>
    have h₁ := ih₁.lift (μ' := (Prog.seq p q).micro) (fun l => (Sum.inl l : p.Lbl ⊕ q.Lbl))
      (fun o => some (o.elim (Sum.inr q.start) Sum.inl : p.Lbl ⊕ q.Lbl)) (fun _ => rfl)
      (fun _ _ _ _ => rfl)
    have h₂ := ih₂.lift (μ' := (Prog.seq p q).micro) (fun l => (Sum.inr l : p.Lbl ⊕ q.Lbl))
      (Option.map Sum.inr) (fun _ => rfl) (fun _ _ _ _ => rfl)
    exact h₁.trans h₂
  | @iteT c p q S T hS hc _ ih =>
    have h₁ := ih.lift (μ' := (Prog.ite c p q).micro)
      (fun l => (some (.inl l) : Option (p.Lbl ⊕ q.Lbl)))
      (Option.map fun l => (some (.inl l) : Option (p.Lbl ⊕ q.Lbl))) (fun _ => rfl)
      (fun _ _ _ _ => rfl)
    refine .head (MStep.idle hS ?_) h₁
    change Micro.mk (some (some (bif S.eval c then _ else _))) _ _ _ _ = _
    rw [hc]
    rfl
  | @iteF c p q S T hS hc _ ih =>
    have h₁ := ih.lift (μ' := (Prog.ite c p q).micro)
      (fun l => (some (.inr l) : Option (p.Lbl ⊕ q.Lbl)))
      (Option.map fun l => (some (.inr l) : Option (p.Lbl ⊕ q.Lbl))) (fun _ => rfl)
      (fun _ _ _ _ => rfl)
    refine .head (MStep.idle hS ?_) h₁
    change Micro.mk (some (some (bif S.eval c then _ else _))) _ _ _ _ = _
    rw [hc]
    rfl
  | @loopF c p S hS hc =>
    refine .single (MStep.idle hS ?_)
    change Micro.mk (bif S.eval c then _ else _) _ _ _ _ = _
    rw [hc]
    rfl
  | @loopT c p S T U hS hc _ _ ih₁ ih₂ =>
    have h₁ := ih₁.lift (μ' := (Prog.loop c p).micro) (fun l => (some l : Option p.Lbl))
      (fun o => some (o : Option p.Lbl)) (fun _ => rfl) (fun _ _ _ _ => rfl)
    refine .head (MStep.idle hS ?_) (h₁.trans ih₂)
    change Micro.mk (bif S.eval c then _ else _) _ _ _ _ = _
    rw [hc]
    rfl

/-! ### The machine of a program -/

/- The multi-tape machine of a labelled machine, with one work tape per stack. -/
private noncomputable def machine {L : Type} {k : ℕ} (e : K ≃ Fin k)
    (μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L) (l₀ : L) (r₀ : σ) :
    MultiTapeTM k Bool (L × σ) :=
  MultiTapeTM.ofTr (l₀, r₀) fun q i w =>
    ⟨(μ q.1 q.2 i fun j => w (e j)).mv, fun j => (μ q.1 q.2 i fun j => w (e j)).tape (e.symm j),
      (μ q.1 q.2 i fun j => w (e j)).emit,
      (μ q.1 q.2 i fun j => w (e j)).next.map fun l => (l, (μ q.1 q.2 i fun j => w (e j)).reg)⟩

/- The configuration of the machine holding given raw tapes. -/
private def cfgOf {L : Type} {k : ℕ} (e : K ≃ Fin k) (a : Option L × σ × Raw K x) :
    Cfg k Bool (L × σ) x :=
  ⟨a.1.map fun l => (l, a.2.1), a.2.2.pos, fun j => a.2.2.tape (e.symm j),
    fun j => a.2.2.head (e.symm j), a.2.2.out⟩

/-- The symbol that a configuration of a multi-tape machine on the input word `x` reads on the input
tape is `inputAt x p`, where `p` is the position of its input head: blank at the boundary positions
`0` and `|x| + 1`, and the `p`-th letter of `x` in between. -/
lemma inputSymbol_eq_inputAt {k : ℕ} {State : Type*} (c : Cfg k Bool State x) :
    c.inputSymbol = inputAt x c.inputPos := by
  have hp := c.inputPos.isLt
  unfold Cfg.inputSymbol inputAt
  by_cases h0 : c.inputPos = 0
  · simp [h0]
  · have h0' : c.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
    by_cases h1 : c.inputPos.val = x.length + 1
    · simp [h0, h1]
    · simp only [h0, ↓reduceDIte, h1, h0', ↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega)]

private lemma MStep.step {L : Type} {k : ℕ} (e : K ≃ Fin k)
    {μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L} {l₀ : L} {r₀ : σ} {B : ℕ}
    {a b : Option L × σ × Raw K x} (h : MStep μ B a b) :
    (machine e μ l₀ r₀).step (cfgOf e a) = cfgOf e b := by
  obtain ⟨l, hl, hb, -⟩ := h
  have hst : (cfgOf e a).state = some (l, a.2.1) := by simp [cfgOf, hl]
  have hw : (fun j => (cfgOf e a).workTapeSymbols (e j)) =
      fun j => a.2.2.tape j (a.2.2.head j) := by
    funext j
    simp [Cfg.workTapeSymbols, cfgOf]
  rw [MultiTapeTM.step_of_state hst, inputSymbol_eq_inputAt, machine, MultiTapeTM.tr_ofTr]
  dsimp only
  rw [hw, hb]
  have hμ : (μ l a.2.1 (inputAt x (cfgOf e a).inputPos) fun j => a.2.2.tape j (a.2.2.head j)) =
      stepAt μ l a.2 := rfl
  rw [hμ]
  generalize stepAt μ l a.2 = m
  refine Cfg.ext rfl rfl (funext fun j => ?_) rfl rfl
  cases h : (m.tape (e.symm j)).1 <;> simp [Action.apply, cfgOf, Micro.run, h]

/- A run of micro-steps is a run of the machine, its heads staying between `0` and `B`. -/
private lemma Reach.run {L : Type} {k : ℕ} (e : K ≃ Fin k)
    {μ : L → σ → Option Bool → (K → Option Bool) → Micro K σ L} {l₀ : L} {r₀ : σ} {B : ℕ}
    {a b : Option L × σ × Raw K x} (h : Reach μ B a b)
    (ha : ∀ k, 0 ≤ a.2.2.head k ∧ a.2.2.head k ≤ B) :
    ∃ t, (machine e μ l₀ r₀).runFrom (cfgOf e a) t = cfgOf e b ∧
      ∀ t' ≤ t, ∀ j, 0 ≤ ((machine e μ l₀ r₀).runFrom (cfgOf e a) t').workTapePos j ∧
        ((machine e μ l₀ r₀).runFrom (cfgOf e a) t').workTapePos j ≤ B := by
  induction h with
  | refl =>
    refine ⟨0, rfl, fun t' ht' j => ?_⟩
    obtain rfl : t' = 0 := by omega
    exact ha _
  | @tail b c _ hs ih =>
    obtain ⟨t, ht, hh⟩ := ih
    have h1 : (machine e μ l₀ r₀).runFrom (cfgOf e a) (t + 1) = cfgOf e c := by
      rw [MultiTapeTM.runFrom_succ, ht]
      exact hs.step e
    refine ⟨t + 1, h1, fun t' ht' j => ?_⟩
    rcases Nat.lt_or_ge t t' with hlt | hge
    · obtain rfl : t' = t + 1 := by omega
      rw [h1]
      obtain ⟨_, _, _, hB⟩ := hs
      exact hB _
    · exact hh t' hge j

/-- **The machine of a program.** For a program `p` over finitely many stacks and a finite register,
and an initial register `r₀`, there is one multi-tape machine over the Boolean alphabet, with
finitely many states, such that whenever `p` takes the initial store with register `r₀` on an input
`x` to a store `T` with all stacks of length at most `B` throughout, the machine halts on `x` with
the output of `T` and every computation path on `x` visits at most `|K| * (B + 1)` work-tape cells,
where `|K|` is the number of stacks. -/
theorem exists_machine [Fintype K] [Finite σ] (p : Prog K σ) (r₀ : σ) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      ∀ (x : List Bool) (B : ℕ) (T : Store K σ x), Exec x B p (Store.init r₀) T →
        tm.Computes x T.out ∧ tm.RunsInSpace x (Fintype.card K * (B + 1)) := by
  classical
  let e := Fintype.equivFin K
  refine ⟨_, p.Lbl × σ, inferInstance, machine e p.micro p.start r₀, fun x B T h => ?_⟩
  set tm := machine e p.micro p.start r₀ with htm
  have hinit : cfgOf e (some p.start, r₀, (Store.init r₀ : Store K σ x).raw) = tm.initCfg x := by
    refine Cfg.ext rfl rfl (funext fun j => funext fun z => ?_) rfl rfl
    simp [cfgOf, Store.raw, Store.init, stackTape]
  obtain ⟨t, ht, hh⟩ := Reach.run e (l₀ := p.start) (r₀ := r₀) h.reach
    (fun k => ⟨Int.natCast_nonneg _, by simp [Store.raw, Store.init]⟩)
  change tm.runFrom (cfgOf e (some p.start, r₀, (Store.init r₀ : Store K σ x).raw)) t = _ at ht
  change ∀ t' ≤ t, ∀ j, 0 ≤ (tm.runFrom (cfgOf e (some p.start, r₀,
    (Store.init r₀ : Store K σ x).raw)) t').workTapePos j ∧ (tm.runFrom (cfgOf e (some p.start, r₀,
    (Store.init r₀ : Store K σ x).raw)) t').workTapePos j ≤ B at hh
  rw [hinit] at ht hh
  have hhalt : (tm.runFrom (tm.initCfg x) t).Halted := by
    rw [ht]
    rfl
  have hall : ∀ t' j, 0 ≤ (tm.runFrom (tm.initCfg x) t').workTapePos j ∧
      (tm.runFrom (tm.initCfg x) t').workTapePos j ≤ B := by
    intro t' j
    rcases Nat.le_total t' t with hle | hge
    · exact hh t' hle j
    · rw [tm.runFrom_eq_of_halt _ hge hhalt]
      exact hh t le_rfl j
  refine ⟨⟨t, hhalt, by rw [ht]; rfl⟩, fun q => ?_⟩
  refine (MultiTapeNTM.RunPath.space_le_sum_card q.toRunPath
    (S := fun _ => Finset.Icc (0 : ℤ) B) ?_).trans (le_of_eq ?_)
  · rintro _ ⟨n, rfl⟩ i
    rw [MultiTapeTM.runPath_apply_eq_runFrom, q.head_eq]
    exact Finset.mem_Icc.mpr (hall n i)
  · simp [Int.card_Icc]

end Cslib.Turing.MultiTapeTM.StackProgram
