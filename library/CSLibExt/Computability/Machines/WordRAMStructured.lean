/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common

/-!
# Structured programs for the word-RAM

Straight-line blocks, sequencing, two-way branching and loops, compiled to the branch-and-counter
instruction lists of `CSLibExt.Computability.Machines.WordRAM`. The big-step semantics `Exec`
works on stores of natural numbers and counts instructions. `Exec.runsIn` transfers an execution to
a machine run with the same number of instructions, for a memory whose size lies between the input
length and the number of words.

A store holds natural numbers and the machine holds their residues modulo `2 ^ w`. Addition is
exact on stores, because reduction commutes with it. Every other operation, and every branch, reads
the residues. Loads and stores use the address as it is; `BlockOk` requires it to be below the
memory size.

## Main definitions

* `Code`, `Code.compile`: structured programs and their machine instructions.
* `Exec`: execution in an exact number of instructions.
* `RunsWithin`: execution within a number of instructions that ends in a store with a given
  property, with one rule for each program constructor.
-/

@[expose] public section

namespace Cslib.Computability.Machines.WordRAM

/-- **Word-RAM store.** Registers and memory cells of a word-RAM, both named by natural numbers and
both holding natural numbers. There is no program counter. -/
@[ext]
structure Store where
  /-- The contents of each register. -/
  reg : ℕ → ℕ
  /-- The contents of each memory cell. -/
  mem : ℕ → ℕ

/-- **Word operations on natural numbers.** For a natural width $w$, addition returns the exact sum
$a + b$. Every other operation reduces both arguments modulo $2^w$, applies the word operation to
the two $w$-bit words, and returns the resulting word as a natural number. -/
def evalNat (w : ℕ) (op : Op) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b
  | op => (op.eval (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat

/-- **Effect of a non-branching instruction on a store.** For a natural width $w$, a literal writes
its value to its register, a computation writes the value of its operation on the two source
registers, a load copies the addressed cell to its register, and a store copies its register to the
addressed cell. Nothing is reduced modulo $2^w$ except inside operations other than addition.
A branch leaves the store unchanged. -/
def Store.apply (w : ℕ) (σ : Store) : Instruction → Store
  | .literal dst value => { σ with reg := Function.update σ.reg dst value }
  | .compute dst op a b =>
      { σ with reg := Function.update σ.reg dst (evalNat w op (σ.reg a) (σ.reg b)) }
  | .load dst address => { σ with reg := Function.update σ.reg dst (σ.mem (σ.reg address)) }
  | .store address src => { σ with mem := Function.update σ.mem (σ.reg address) (σ.reg src) }
  | .branch _ _ _ => σ

/-- **Running a block.** For a natural width $w$, the store obtained from a store by the effects of
the instructions of a list, applied one after another from the first to the last. -/
def runBlock (w : ℕ) : List Instruction → Store → Store
  | [], σ => σ
  | i :: block, σ => runBlock w block (σ.apply w i)

/-- **Admissible blocks.** For natural numbers $w$ and $S$, a list of instructions is admissible at
a store when it contains no branch and every load and store in it, reached with the store left by
the instructions before it, uses an address below $S$. -/
def BlockOk (w S : ℕ) : List Instruction → Store → Prop
  | [], _ => True
  | i :: block, σ =>
      (match i with
        | .load _ address => σ.reg address < S
        | .store address _ => σ.reg address < S
        | .branch _ _ _ => False
        | _ => True) ∧ BlockOk w S block (σ.apply w i)

/-- **Structured word-RAM program.** A structured program is a block of instructions, a sequence of
two programs, a choice between two programs on a register, or a loop that runs a guard block and
then, on a register, either repeats its body or stops. -/
inductive Code where
  /-- A straight-line block of instructions. -/
  | block (instructions : List Instruction)
  /-- One program after another. -/
  | seq (first second : Code)
  /-- The first program when the register holds a nonzero word, the second when it holds zero. -/
  | ite (condition : ℕ) (nonzero zero : Code)
  /-- Run the guard; while the register then holds a nonzero word, run the body and start again. -/
  | while (guard : List Instruction) (condition : ℕ) (body : Code)

/-- **Compiled length.** The number of machine instructions that a structured program compiles to:
the length of a block, the sum for a sequence, two more than the sum for a choice, and two more than
guard and body for a loop. -/
def Code.size : Code → ℕ
  | .block instructions => instructions.length
  | .seq first second => first.size + second.size
  | .ite _ nonzero zero => nonzero.size + zero.size + 2
  | .while guard _ body => guard.length + body.size + 2

/-- **Compilation of structured programs.** The machine instructions of a structured program placed
at a natural position $b$, its first program position. A sequence is its first program followed by
its second. A choice is a branch to one of its two programs, the nonzero case, a jump to the
position after the whole choice, and the zero case. A loop is its guard, a branch that goes to the
position after the whole loop on a zero register and to the body otherwise, the body, and a jump
back to $b$. The position after the last instruction is $b$ plus the compiled length. Instructions
of blocks and guards are copied unchanged, so a branch among them may send control elsewhere.

Control is known to reach the position after the last instruction under these hypotheses: the
program has an execution from a store in the sense of `Exec`, which admits no branch in the blocks
and guards it runs, for width $w$ and a number of cells at most $2^w$; the machine's program holds
the compiled instructions from position $b$ on; and the machine starts at $b$ in a state that
represents this store. -/
def Code.compile : Code → ℕ → List Instruction
  | .block instructions, _ => instructions
  | .seq first second, b => first.compile b ++ second.compile (b + first.size)
  | .ite condition nonzero zero, b =>
      .branch condition (b + nonzero.size + 2) (b + 1) ::
        (nonzero.compile (b + 1) ++
          .branch 0 (b + nonzero.size + zero.size + 2) (b + nonzero.size + zero.size + 2) ::
            zero.compile (b + nonzero.size + 2))
  | .while guard condition body, b =>
      guard ++ .branch condition (b + guard.length + body.size + 2) (b + guard.length + 1) ::
        (body.compile (b + guard.length + 1) ++ [.branch 0 b b])

/-- **Exact-time execution of structured programs.** For natural numbers $w$ and $S$, the relation
that a structured program takes a store to a store in exactly $t$ instructions. Blocks and guards
that are run must be admissible at their stores for $w$ and $S$. Conditions are read modulo $2^w$. A
choice costs two instructions beyond its nonzero case and one beyond its zero case; a loop costs one
beyond each guard run and one more for each repetition. The relation is defined on stores;
`Exec.runsIn` compares it with the machine under a condition on the memory size. -/
inductive Exec (w S : ℕ) : Code → Store → ℕ → Store → Prop
  | block {block : List Instruction} {σ : Store} (h : BlockOk w S block σ) :
      Exec w S (.block block) σ block.length (runBlock w block σ)
  | seq {first second : Code} {σ₁ σ₂ σ₃ : Store} {t₁ t₂ : ℕ} (h₁ : Exec w S first σ₁ t₁ σ₂)
      (h₂ : Exec w S second σ₂ t₂ σ₃) : Exec w S (.seq first second) σ₁ (t₁ + t₂) σ₃
  | iteNonzero {condition : ℕ} {nonzero zero : Code} {σ₁ σ₂ : Store} {t : ℕ}
      (hc : σ₁.reg condition % 2 ^ w ≠ 0) (h : Exec w S nonzero σ₁ t σ₂) :
      Exec w S (.ite condition nonzero zero) σ₁ (t + 2) σ₂
  | iteZero {condition : ℕ} {nonzero zero : Code} {σ₁ σ₂ : Store} {t : ℕ}
      (hc : σ₁.reg condition % 2 ^ w = 0) (h : Exec w S zero σ₁ t σ₂) :
      Exec w S (.ite condition nonzero zero) σ₁ (t + 1) σ₂
  | whileDone {guard : List Instruction} {condition : ℕ} {body : Code} {σ : Store}
      (hg : BlockOk w S guard σ) (hc : (runBlock w guard σ).reg condition % 2 ^ w = 0) :
      Exec w S (.while guard condition body) σ (guard.length + 1) (runBlock w guard σ)
  | whileStep {guard : List Instruction} {condition : ℕ} {body : Code} {σ₁ σ₂ σ₃ : Store}
      {t₁ t₂ : ℕ} (hg : BlockOk w S guard σ₁)
      (hc : (runBlock w guard σ₁).reg condition % 2 ^ w ≠ 0)
      (h₁ : Exec w S body (runBlock w guard σ₁) t₁ σ₂)
      (h₂ : Exec w S (.while guard condition body) σ₂ t₂ σ₃) :
      Exec w S (.while guard condition body) σ₁ (guard.length + 2 + t₁ + t₂) σ₃

/-- **Machine states representing a store.** A machine state with $S$ cells of width $w$ represents
a store when each register, and each of the $S$ cells, holds the residue modulo $2^w$ of the
corresponding entry of the store. The program counter and the entries of the store at addresses $S$
and above are unconstrained. -/
structure Store.Represents {w S : ℕ} (σ : Store) (s : State w S) : Prop where
  /-- Registers agree modulo the word range. -/
  reg : ∀ r, s.reg r = BitVec.ofNat w (σ.reg r)
  /-- Cells below the memory size agree modulo the word range. -/
  mem : ∀ a : Fin S, s.mem a = BitVec.ofNat w (σ.mem a)

/-- **Initial store.** For a list of natural numbers, the store whose registers are all zero and
whose cell $a$ holds the entry of the list at the zero-based position $a$, or zero past its end. -/
def Store.initial (input : List ℕ) : Store where
  reg _ := 0
  mem a := input.getD a 0

/-- **Timed specification of a structured program.** For natural numbers $w$, $S$ and $T$, a store
and a property of stores, the structured program has an execution from the store, in the sense of
`Exec` for $w$ and $S$, that takes at most $T$ instructions and ends in a store with the
property. -/
def RunsWithin (w S : ℕ) (c : Code) (σ : Store) (T : ℕ) (Q : Store → Prop) : Prop :=
  ∃ t σ', t ≤ T ∧ Exec w S c σ t σ' ∧ Q σ'

@[simp] lemma evalNat_add (w a b : ℕ) : evalNat w .add a b = a + b := rfl

lemma evalNat_eq {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    evalNat w .eq a b = if a % 2 ^ w = b % 2 ^ w then 1 else 0 := by
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  change (Op.eq.eval (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat = _
  rw [Op.eval_eq]
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
  split <;> simp [h1]

lemma evalNat_lt {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    evalNat w .lt a b = if a % 2 ^ w < b % 2 ^ w then 1 else 0 := by
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  change (Op.lt.eval (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat = _
  rw [Op.eval_lt]
  simp only [BitVec.toNat_ofNat]
  split <;> simp [h1]

lemma evalNat_le {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    evalNat w .le a b = if a % 2 ^ w ≤ b % 2 ^ w then 1 else 0 := by
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  change (Op.le.eval (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat = _
  rw [Op.eval_le]
  simp only [BitVec.toNat_ofNat]
  split <;> simp [h1]

/-- For a positive width $w$ and a decidable proposition, take one when the proposition holds and
zero when it fails. The residue of this number modulo $2^w$ is zero exactly when the proposition
fails. -/
lemma truthValue_mod_eq_zero_iff {w : ℕ} (hw : 0 < w) (p : Prop) [Decidable p] :
    (if p then 1 else 0) % 2 ^ w = 0 ↔ ¬p := by
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  split <;> simp_all

lemma runBlock_compute (w dst : ℕ) (op : Op) (a b : ℕ) (σ : Store) :
    runBlock w [.compute dst op a b] σ =
      { σ with reg := Function.update σ.reg dst (evalNat w op (σ.reg a) (σ.reg b)) } := rfl

namespace RunsWithin

variable {w S T T₁ T₂ : ℕ} {σ : Store} {P Q : Store → Prop} {c d : Code}

lemma mono (h : RunsWithin w S c σ T₁ P) (hT : T₁ ≤ T₂) (hPQ : ∀ σ', P σ' → Q σ') :
    RunsWithin w S c σ T₂ Q := by
  obtain ⟨t, σ', ht, he, hP⟩ := h
  exact ⟨t, σ', Nat.le_trans ht hT, he, hPQ _ hP⟩

lemma block {l : List Instruction} (hok : BlockOk w S l σ) (hQ : Q (runBlock w l σ)) :
    RunsWithin w S (.block l) σ l.length Q :=
  ⟨_, _, Nat.le_refl _, .block hok, hQ⟩

lemma seq (h₁ : RunsWithin w S c σ T₁ P) (h₂ : ∀ σ', P σ' → RunsWithin w S d σ' T₂ Q) :
    RunsWithin w S (.seq c d) σ (T₁ + T₂) Q := by
  obtain ⟨t₁, σ₁, ht₁, he₁, hP⟩ := h₁
  obtain ⟨t₂, σ₂, ht₂, he₂, hQ⟩ := h₂ σ₁ hP
  exact ⟨_, σ₂, Nat.add_le_add ht₁ ht₂, .seq he₁ he₂, hQ⟩

lemma ite {r : ℕ} (h₁ : σ.reg r % 2 ^ w ≠ 0 → RunsWithin w S c σ T Q)
    (h₂ : σ.reg r % 2 ^ w = 0 → RunsWithin w S d σ T Q) :
    RunsWithin w S (.ite r c d) σ (T + 2) Q := by
  by_cases hr : σ.reg r % 2 ^ w = 0
  · obtain ⟨t, σ', ht, he, hQ⟩ := h₂ hr
    exact ⟨_, σ', by omega, .iteZero hr he, hQ⟩
  · obtain ⟨t, σ', ht, he, hQ⟩ := h₁ hr
    exact ⟨_, σ', by omega, .iteNonzero hr he, hQ⟩

lemma whileDone {g : List Instruction} {r : ℕ} (hok : BlockOk w S g σ)
    (hc : (runBlock w g σ).reg r % 2 ^ w = 0) (hQ : Q (runBlock w g σ)) :
    RunsWithin w S (.while g r c) σ (g.length + 1) Q :=
  ⟨_, _, Nat.le_refl _, .whileDone hok hc, hQ⟩

lemma whileStep {g : List Instruction} {r : ℕ} (hok : BlockOk w S g σ)
    (hc : (runBlock w g σ).reg r % 2 ^ w ≠ 0) (h₁ : RunsWithin w S c (runBlock w g σ) T₁ P)
    (h₂ : ∀ σ', P σ' → RunsWithin w S (.while g r c) σ' T₂ Q) :
    RunsWithin w S (.while g r c) σ (g.length + 2 + T₁ + T₂) Q := by
  obtain ⟨t₁, σ₁, ht₁, he₁, hP⟩ := h₁
  obtain ⟨t₂, σ₂, ht₂, he₂, hQ⟩ := h₂ σ₁ hP
  exact ⟨_, σ₂, by omega, .whileStep hok hc he₁ he₂, hQ⟩

end RunsWithin

private lemma ofNat_evalNat (w : ℕ) (op : Op) (a b : ℕ) :
    BitVec.ofNat w (evalNat w op a b) = op.eval (BitVec.ofNat w a) (BitVec.ofNat w b) := by
  cases op with
  | add => simp [evalNat, BitVec.ofNat_add]
  | _ => rw [evalNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp

/-- `code` sits in `program` at position `b`. -/
private def CodeAt (program : List Instruction) (b : ℕ) (code : List Instruction) : Prop :=
  ∃ pre post, pre.length = b ∧ program = pre ++ (code ++ post)

private lemma CodeAt.left {program l₁ l₂ : List Instruction} {b : ℕ}
    (h : CodeAt program b (l₁ ++ l₂)) : CodeAt program b l₁ := by
  obtain ⟨pre, post, hpre, rfl⟩ := h
  exact ⟨pre, l₂ ++ post, hpre, by simp⟩

private lemma CodeAt.right {program l₁ l₂ : List Instruction} {b : ℕ}
    (h : CodeAt program b (l₁ ++ l₂)) : CodeAt program (b + l₁.length) l₂ := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ l₁, post, by simp, by simp⟩

private lemma CodeAt.tail {program l : List Instruction} {i : Instruction} {b : ℕ}
    (h : CodeAt program b (i :: l)) : CodeAt program (b + 1) l :=
  CodeAt.right (l₁ := [i]) h

private lemma CodeAt.head {program l : List Instruction} {i : Instruction} {b : ℕ}
    (h : CodeAt program b (i :: l)) : program[b]? = some i := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp

private lemma Code.length_compile (c : Code) (b : ℕ) : (c.compile b).length = c.size := by
  induction c generalizing b with
  | block => rfl
  | seq _ _ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]
  | ite _ _ _ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]; omega
  | «while» _ _ _ ih => simp [compile, size, ih]; omega

private lemma Store.Represents.update {w S : ℕ} {σ : Store} {s : State w S}
    (h : σ.Represents s) (dst value pc : ℕ) {word : BitVec w}
    (hword : word = BitVec.ofNat w value) :
    Store.Represents { σ with reg := Function.update σ.reg dst value }
      { s with pc := pc, reg := Function.update s.reg dst word } := by
  refine ⟨fun r => ?_, h.mem⟩
  by_cases hr : r = dst
  · subst hr
    simpa using hword
  · simpa [Function.update_of_ne hr] using h.reg r

private lemma runExact_branch {w S : ℕ} {program : List Instruction} {s : State w S}
    {b r z nz : ℕ} (hpc : s.pc = b) (hi : program[b]? = some (.branch r z nz)) (u : ℕ) :
    runExact program (u + 1) s =
      runExact program u { s with pc := if s.reg r = 0 then z else nz } := by
  subst hpc
  simp [runExact_succ, hi, step_branch]

private lemma runBlock_sound {w S : ℕ} (hS : S ≤ 2 ^ w) {program : List Instruction} :
    ∀ {block : List Instruction} {σ : Store} {b : ℕ} {s : State w S}, BlockOk w S block σ →
      CodeAt program b block → s.pc = b → σ.Represents s →
      ∃ s' : State w S, s'.pc = b + block.length ∧ (runBlock w block σ).Represents s' ∧
        ∀ u, runExact program (block.length + u) s = runExact program u s' := by
  intro block
  induction block with
  | nil => exact fun {σ b s} _ _ hpc hs => ⟨s, by simpa using hpc, hs, fun u => by simp⟩
  | cons i block ih =>
      intro σ b s hok hcode hpc hs
      obtain ⟨hi, hok⟩ := hok
      suffices hstep : ∃ s₁ : State w S, step i s = some s₁ ∧ s₁.pc = b + 1 ∧
          (σ.apply w i).Represents s₁ by
        obtain ⟨s₁, hs₁, hpc₁, hrep₁⟩ := hstep
        obtain ⟨s', hpc', hrep', hrun⟩ := ih hok hcode.tail hpc₁ hrep₁
        refine ⟨s', by rw [hpc', List.length_cons]; omega, hrep', fun u => ?_⟩
        rw [List.length_cons, Nat.add_right_comm, runExact_succ, hpc, hcode.head]
        simp [hs₁, hrun]
      have haddr : ∀ {r}, σ.reg r < S → (s.reg r).toNat = σ.reg r := fun {r} hr => by
        rw [hs.reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr hS)]
      cases i with
      | literal dst value =>
          exact ⟨_, step_literal s dst value, by simp [hpc], hs.update dst value _ rfl⟩
      | compute dst op a c =>
          refine ⟨_, step_compute s dst op a c, by simp [hpc], hs.update dst _ _ ?_⟩
          rw [ofNat_evalNat, hs.reg, hs.reg]
      | load dst address =>
          have hr := haddr hi
          have hlt : (s.reg address).toNat < S := by rw [hr]; exact hi
          refine ⟨_, (step_load s dst address).trans (dite_eq_left hlt), by simp [hpc],
            hs.update dst _ _ ?_⟩
          rw [hs.mem]
          simp only [hr]
      | store address src =>
          have hr := haddr hi
          have hlt : (s.reg address).toNat < S := by rw [hr]; exact hi
          refine ⟨_, (step_store s address src).trans (dite_eq_left hlt), by simp [hpc], hs.reg,
            fun a => ?_⟩
          by_cases ha : a = ⟨(s.reg address).toNat, hlt⟩
          · have hval : (a : ℕ) = σ.reg address := by rw [ha]; exact hr
            simp only [Store.apply, hval, Function.update_self]
            rw [ha, Function.update_self, hs.reg]
          · have hne : (a : ℕ) ≠ σ.reg address := fun h => ha (Fin.ext (h.trans hr.symm))
            simp only [Store.apply, Function.update_of_ne hne]
            rw [Function.update_of_ne ha, hs.mem]
      | branch => exact hi.elim

private lemma reg_eq_zero_iff {w S : ℕ} {σ : Store} {s : State w S} (hs : σ.Represents s)
    (r : ℕ) : s.reg r = 0 ↔ σ.reg r % 2 ^ w = 0 := by
  rw [hs.reg, ← BitVec.toNat_inj]
  simp

private theorem Exec.sound {w S : ℕ} (hS : S ≤ 2 ^ w) {program : List Instruction} {c : Code}
    {σ σ' : Store} {t : ℕ} (h : Exec w S c σ t σ') :
    ∀ {b : ℕ} {s : State w S}, CodeAt program b (c.compile b) → s.pc = b → σ.Represents s →
      ∃ s' : State w S, s'.pc = b + c.size ∧ σ'.Represents s' ∧
        ∀ u, runExact program (t + u) s = runExact program u s' := by
  induction h with
  | block h =>
      intro b s hcode hpc hs
      rw [Code.compile] at hcode
      exact runBlock_sound hS h hcode hpc hs
  | @seq first second σ₁ σ₂ σ₃ t₁ t₂ _ _ ih₁ ih₂ =>
      intro b s hcode hpc hs
      rw [Code.compile] at hcode
      obtain ⟨s₁, hpc₁, hs₁, hrun₁⟩ := ih₁ hcode.left hpc hs
      have hright := hcode.right
      rw [Code.length_compile] at hright
      obtain ⟨s₂, hpc₂, hs₂, hrun₂⟩ := ih₂ hright hpc₁ hs₁
      exact ⟨s₂, by rw [hpc₂, Code.size, Nat.add_assoc], hs₂, fun u => by
        rw [Nat.add_assoc, hrun₁, hrun₂]⟩
  | @iteNonzero condition nonzero zero σ₁ σ₂ t hc _ ih =>
      intro b s hcode hpc hs
      rw [Code.compile] at hcode
      have hne : s.reg condition ≠ 0 := fun h => hc ((reg_eq_zero_iff hs _).mp h)
      obtain ⟨s₁, hpc₁, hs₁, hrun₁⟩ := ih (s := { s with pc := b + 1 }) hcode.tail.left rfl
        ⟨hs.reg, hs.mem⟩
      have hjump := hcode.tail.right.head
      rw [Code.length_compile] at hjump
      refine ⟨{ s₁ with pc := b + nonzero.size + zero.size + 2 }, by simp [Code.size]; omega,
        ⟨hs₁.reg, hs₁.mem⟩, fun u => ?_⟩
      rw [show t + 2 + u = (t + (u + 1)) + 1 by omega, runExact_branch hpc hcode.head,
        ite_eq_right hne, hrun₁, runExact_branch hpc₁ hjump, ite_self]
  | @iteZero condition nonzero zero σ₁ σ₂ t hc _ ih =>
      intro b s hcode hpc hs
      rw [Code.compile] at hcode
      have hz : s.reg condition = 0 := (reg_eq_zero_iff hs _).mpr hc
      have hright := hcode.tail.right.tail
      rw [Code.length_compile, show b + 1 + nonzero.size + 1 = b + nonzero.size + 2 by omega]
        at hright
      obtain ⟨s₁, hpc₁, hs₁, hrun₁⟩ := ih (s := { s with pc := b + nonzero.size + 2 }) hright rfl
        ⟨hs.reg, hs.mem⟩
      refine ⟨s₁, by rw [hpc₁, Code.size]; omega, hs₁, fun u => ?_⟩
      rw [Nat.add_right_comm, runExact_branch hpc hcode.head, ite_eq_left hz, hrun₁]
  | @whileDone guard condition body σ hg hc =>
      intro b s hcode hpc hs
      rw [Code.compile] at hcode
      obtain ⟨s₁, hpc₁, hs₁, hrun₁⟩ := runBlock_sound hS hg hcode.left hpc hs
      have hz : s₁.reg condition = 0 := (reg_eq_zero_iff hs₁ _).mpr hc
      refine ⟨{ s₁ with pc := b + guard.length + body.size + 2 }, by simp [Code.size]; omega,
        ⟨hs₁.reg, hs₁.mem⟩, fun u => ?_⟩
      rw [Nat.add_assoc, hrun₁, Nat.add_comm 1 u, runExact_branch hpc₁ hcode.right.head,
        ite_eq_left hz]
  | @whileStep guard condition body σ₁ σ₂ σ₃ t₁ t₂ hg hc _ _ ih₁ ih₂ =>
      intro b s hcode hpc hs
      have hloop := hcode
      rw [Code.compile] at hcode
      obtain ⟨s₁, hpc₁, hs₁, hrun₁⟩ := runBlock_sound hS hg hcode.left hpc hs
      have hne : s₁.reg condition ≠ 0 := fun h => hc ((reg_eq_zero_iff hs₁ _).mp h)
      obtain ⟨s₂, hpc₂, hs₂, hrun₂⟩ := ih₁ (s := { s₁ with pc := b + guard.length + 1 })
        hcode.right.tail.left rfl ⟨hs₁.reg, hs₁.mem⟩
      have hjump := hcode.right.tail.right.head
      rw [Code.length_compile] at hjump
      obtain ⟨s₃, hpc₃, hs₃, hrun₃⟩ := ih₂ (s := { s₂ with pc := b }) hloop rfl ⟨hs₂.reg, hs₂.mem⟩
      refine ⟨s₃, hpc₃, hs₃, fun u => ?_⟩
      rw [show guard.length + 2 + t₁ + t₂ + u = guard.length + ((t₁ + ((t₂ + u) + 1)) + 1) by omega,
        hrun₁, runExact_branch hpc₁ hcode.right.head, ite_eq_right hne, hrun₂,
        runExact_branch hpc₂ hjump, ite_self, hrun₃]

/-- **Structured executions are machine runs.** Let $w$ and $S$ be functions on the natural numbers
with $m \le S(m) \le 2^{w(m)}$ for every $m$, and let a structured program take the initial store of
a list $x$ of $n$ natural numbers to a store $\sigma$ in exactly $t$ instructions, for width $w(n)$
and $S(n)$ cells. Then the program compiled at position zero runs on the word-RAM in exactly $t$
instructions on the $n$ entries of $x$ reduced modulo $2^{w(n)}$, and its final state represents
$\sigma$. -/
theorem Exec.runsIn {w S : ℕ → ℕ} (hwS : ∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) {input : List ℕ} {c : Code}
    {σ : Store} {t : ℕ}
    (h : Exec (w input.length) (S input.length) c (.initial input) t σ) :
    ∃ s : State (w input.length) (S input.length),
      RunsIn (c.compile 0) w S (fun i : Fin input.length => BitVec.ofNat _ input[i]) t s ∧
        σ.Represents s := by
  obtain ⟨s, hpc, hs, hrun⟩ := h.sound (hwS _).2 (program := c.compile 0) (b := 0)
    (s := { pc := 0, reg := fun _ => 0, mem := fun a =>
      if h : a.val < input.length then BitVec.ofNat _ input[a.val] else 0 })
    ⟨[], [], rfl, by simp⟩ rfl
    ⟨fun _ => rfl, fun a => by
      by_cases ha : a.val < input.length <;> simp [Store.initial, ha]⟩
  refine ⟨s, (runsIn_iff ..).mpr ⟨hwS, ?_⟩, hs⟩
  have := hrun 0
  rw [runExact_zero, ite_eq_left (by rw [Code.length_compile, hpc]; omega), Nat.add_zero] at this
  exact this

end Cslib.Computability.Machines.WordRAM
