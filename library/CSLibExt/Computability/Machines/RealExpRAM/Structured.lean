/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM

/-!
# Structured programs for the unit-cost real RAM

`Cslib.Computability.RealExpRAM.run` executes a flat list of instructions with absolute branch
targets. This file adds a small structured language on top of it, with sequencing, conditionals
and while loops, a compiler to instruction lists, and a big-step semantics that counts executed
instructions; the compiler is correct for that semantics. A program proved to execute in the
big-step semantics within a cost bound therefore halts under `run` within that bound plus one.

## Main definitions

* `Instruction.apply`: the effect of a non-control instruction on memory.
* `Prog`: structured programs: `skip`, one instruction, sequencing, `ite a b p q` (run `p` if word
  `a` is at most word `b`, else `q`) and `loop a b body` (repeat `body` while word `a` is at most
  word `b`).
* `Prog.compile`: the instruction list of a program placed at a given address, and
  `Prog.toCode`, the program placed at address `0` and followed by `halt`.
* `Prog.Exec p mem mem' c`: `p` started on memory `mem` ends on `mem'` after executing `c`
  instructions.
* `Prog.forLoop i lim one body`: the counting loop running `body` for word `i` from `0` to word
  `lim`, given word `one` holding `1`.
* `Prog.noExp`: the check that a program has no `exp` instruction.
* `Prog.Spec p mem C Q`: `p` started on `mem` ends within `C` instructions on a memory satisfying
  `Q`.
* `Prog.iLit`, `Prog.iAdd`, `Prog.iSub`, `Prog.iMul`, `Prog.iRead` and `Prog.iWrite`: the
  one-instruction programs, with the specifications `Prog.Spec.lit'`, `Prog.Spec.add'` and so on,
  whose postconditions name the final memory.
* `Prog.Keeps S mem mem'`: the frame condition that cells outside `S` keep their values, and
  `Prog.bv`, a Boolean as the real `0` or `1`.

## Main results

* `Prog.Exec.run_toCode`: `p.toCode`, the program followed by `halt`, halts on the final memory
  after `c + 1` instructions.
* `Prog.exp_not_mem_toCode`: a program checked by `Prog.noExp` has no `exp` instruction.
* `Prog.Spec` and its rules: specifications of programs by cost bounds and postconditions, with
  `Prog.Spec.loop` for a loop run through `N` iterations of a body of cost at most `C`, at cost
  at most `N * (C + 2) + 1`, and `Prog.Spec.forLoop` for a counting loop `Prog.forLoop`.

## Conventions

The cost of a run counts every executed instruction: each instruction of `op`, each test of a
conditional or loop, and each jump that closes the `then` branch of a conditional or an iteration
of a loop. The compiled code places a program at an address and jumps to absolute addresses,
so `Prog.toCode` places it at address `0`. Memory is an arbitrary function `ℕ → ℝ`: nothing here
assumes that cells are initialized, and indirect reads and writes need cells holding natural
numbers, as in `Cslib.Computability.RealExpRAM.run`.
-/

@[expose] public section

namespace Cslib.Computability.RealExpRAM

/-- **Effect of a non-control instruction.** The memory after executing `i` on `mem`, with the
effect that `Cslib.Computability.RealExpRAM.run` gives it, or `none` when `i` is a branch or
`halt`, or reads or writes through a cell that does not hold a natural number. -/
noncomputable def Instruction.apply : Instruction → (ℕ → ℝ) → Option (ℕ → ℝ)
  | .literal d k, mem => some (Function.update mem d k)
  | .read d a, mem =>
    if mem a = (⌊mem a⌋₊ : ℕ) then some (Function.update mem d (mem ⌊mem a⌋₊)) else none
  | .write a b, mem =>
    if mem a = (⌊mem a⌋₊ : ℕ) then some (Function.update mem ⌊mem a⌋₊ (mem b)) else none
  | .add d a b, mem => some (Function.update mem d (mem a + mem b))
  | .sub d a b, mem => some (Function.update mem d (mem a - mem b))
  | .mul d a b, mem => some (Function.update mem d (mem a * mem b))
  | .div d a b, mem => some (Function.update mem d (mem a / mem b))
  | .exp d a, mem => some (Function.update mem d (Real.exp (mem a)))
  | .branchLE _ _ _ _, _ => none
  | .halt, _ => none

private theorem run_succ_of_apply {code : List Instruction} {pc fuel : ℕ} {mem mem' : ℕ → ℝ}
    {i : Instruction} (hc : code[pc]? = some i) (hi : i.apply mem = some mem') :
    run code (fuel + 1) pc mem = run code fuel (pc + 1) mem' := by
  cases i with
  | read d a =>
    simp only [Instruction.apply] at hi
    split_ifs at hi with h
    cases hi
    simp only [run, hc]
    split
    · rfl
    · contradiction
  | write a b =>
    simp only [Instruction.apply] at hi
    split_ifs at hi with h
    cases hi
    simp only [run, hc]
    split
    · rfl
    · contradiction
  | branchLE => simp [Instruction.apply] at hi
  | halt => simp [Instruction.apply] at hi
  | _ => simp only [Instruction.apply, Option.some.injEq] at hi; subst hi; simp [run, hc]

private theorem run_succ_of_branchLE {code : List Instruction} {pc fuel a b yes no : ℕ}
    {mem : ℕ → ℝ} (hc : code[pc]? = some (.branchLE a b yes no)) :
    run code (fuel + 1) pc mem = run code fuel (if mem a ≤ mem b then yes else no) mem := by
  simp [run, hc]

private theorem run_succ_of_halt {code : List Instruction} {pc fuel : ℕ} {mem : ℕ → ℝ}
    (hc : code[pc]? = some .halt) : run code (fuel + 1) pc mem = some mem := by
  simp [run, hc]

/-- **Structured program.** The constructors are `skip`; `op i`, the single instruction `i`;
`seq p q`, `p` followed by `q`; `ite a b p q`, which is meant to run `p` when word `a` is at most
word `b` and `q` otherwise; and `loop a b body`, which is meant to repeat `body` while word `a` is
at most word `b`. `Prog.compile` gives their code and `Prog.Exec` their executions. -/
inductive Prog where
  | skip
  | op (i : Instruction)
  | seq (p q : Prog)
  | ite (a b : ℕ) (p q : Prog)
  | loop (a b : ℕ) (body : Prog)

namespace Prog

/-- **Length of a compiled program.** The number of instructions that `Prog.compile` emits for a
program: none for `skip`, one for an instruction, the sum of the parts for a sequence, and the
parts plus two for a conditional or a loop. -/
def length : Prog → ℕ
  | skip => 0
  | op _ => 1
  | seq p q => p.length + q.length
  | ite _ _ p q => p.length + q.length + 2
  | loop _ _ body => body.length + 2

/-- **Compiled program.** The instruction list of `p` placed at address `o`. A conditional
branches into its first or second part and its first part jumps over the second; a loop tests
its condition at its first instruction and its body jumps back to it. Unconditional jumps are
`branchLE 0 0 t t`, which compares word `0` with itself. -/
def compile : Prog → ℕ → List Instruction
  | skip, _ => []
  | op i, _ => [i]
  | seq p q, o => p.compile o ++ q.compile (o + p.length)
  | ite a b p q, o =>
    [.branchLE a b (o + 1) (o + p.length + 2)] ++ p.compile (o + 1) ++
      [.branchLE 0 0 (o + p.length + q.length + 2) (o + p.length + q.length + 2)] ++
      q.compile (o + p.length + 2)
  | loop a b body, o =>
    [.branchLE a b (o + 1) (o + body.length + 2)] ++ body.compile (o + 1) ++ [.branchLE 0 0 o o]

@[simp]
private theorem length_compile (p : Prog) (o : ℕ) : (p.compile o).length = p.length := by
  induction p generalizing o <;> simp [compile, length, Nat.add_assoc, *]

/-- **Program code.** The program `p` placed at address `0`, followed by `halt`. -/
def toCode (p : Prog) : List Instruction := p.compile 0 ++ [.halt]

/-- **Big-step semantics.** `Exec p mem mem' c`: started on memory `mem`, the program `p` ends
on memory `mem'` after executing `c` instructions. An instruction `op i` executes when
`Instruction.apply` gives it a result, so never when `i` is a branch or `halt`, and costs one.
The test of a conditional or loop costs one each time it runs, and so does the jump at the end of
the first part of a conditional and at the end of each iteration of a loop. -/
inductive Exec : Prog → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → Prop
  | skip (mem : ℕ → ℝ) : Exec skip mem mem 0
  | op {i : Instruction} {mem mem' : ℕ → ℝ} (h : i.apply mem = some mem') : Exec (op i) mem mem' 1
  | seq {p q : Prog} {m₁ m₂ m₃ : ℕ → ℝ} {c₁ c₂ : ℕ} (hp : Exec p m₁ m₂ c₁)
      (hq : Exec q m₂ m₃ c₂) : Exec (seq p q) m₁ m₃ (c₁ + c₂)
  | iteTrue {a b : ℕ} {p q : Prog} {mem mem' : ℕ → ℝ} {c : ℕ} (h : mem a ≤ mem b)
      (hp : Exec p mem mem' c) : Exec (ite a b p q) mem mem' (c + 2)
  | iteFalse {a b : ℕ} {p q : Prog} {mem mem' : ℕ → ℝ} {c : ℕ} (h : ¬ mem a ≤ mem b)
      (hq : Exec q mem mem' c) : Exec (ite a b p q) mem mem' (c + 1)
  | loopDone {a b : ℕ} {body : Prog} {mem : ℕ → ℝ} (h : ¬ mem a ≤ mem b) :
      Exec (loop a b body) mem mem 1
  | loopStep {a b : ℕ} {body : Prog} {m₁ m₂ m₃ : ℕ → ℝ} {c₁ c₂ : ℕ} (h : m₁ a ≤ m₁ b)
      (hb : Exec body m₁ m₂ c₁) (hl : Exec (loop a b body) m₂ m₃ c₂) :
      Exec (loop a b body) m₁ m₃ (c₁ + c₂ + 2)

/-- **Code placement.** The list `l` occurs in `code` from address `o`. -/
private def CodeAt (code : List Instruction) (o : ℕ) (l : List Instruction) : Prop :=
  ∀ i < l.length, code[o + i]? = l[i]?

private theorem CodeAt.append_left {code : List Instruction} {o : ℕ} {l₁ l₂ : List Instruction}
    (h : CodeAt code o (l₁ ++ l₂)) : CodeAt code o l₁ := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem CodeAt.append_right {code : List Instruction} {o : ℕ} {l₁ l₂ : List Instruction}
    (h : CodeAt code o (l₁ ++ l₂)) : CodeAt code (o + l₁.length) l₂ := by
  intro i hi
  have := h (l₁.length + i) (by simp; omega)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
  rw [← this, Nat.add_assoc]

private theorem CodeAt.head {code : List Instruction} {o : ℕ} {x : Instruction}
    {l : List Instruction} (h : CodeAt code o (x :: l)) : code[o]? = some x := by
  simpa using h 0 (by simp)

private theorem CodeAt.tail {code : List Instruction} {o : ℕ} {x : Instruction}
    {l : List Instruction} (h : CodeAt code o (x :: l)) : CodeAt code (o + 1) l := by
  simpa using (CodeAt.append_right (l₁ := [x]) (l₂ := l) (by simpa using h))

private theorem CodeAt.mid {code : List Instruction} {o : ℕ} {l₁ : List Instruction}
    {x : Instruction}
    {l₂ : List Instruction} (h : CodeAt code o (l₁ ++ x :: l₂)) :
    code[o + l₁.length]? = some x :=
  h.append_right.head

/-- **Compiler correctness.** If `p` executes from `mem` to `mem'` in `c` instructions and its
code sits at address `o`, then `run` from address `o` executes those `c` instructions and
continues at the end of the program on `mem'`. -/
private theorem Exec.run_eq {p : Prog} {mem mem' : ℕ → ℝ} {c : ℕ} (h : Exec p mem mem' c) :
    ∀ {code : List Instruction} {o : ℕ}, CodeAt code o (p.compile o) →
      ∀ fuel, run code (c + fuel) o mem = run code fuel (o + p.length) mem' := by
  induction h with
  | skip mem => intro code o _ fuel; simp [length]
  | op hi =>
    intro code o hc fuel
    have h0 : code[o]? = some _ := CodeAt.head (l := []) (by simpa [compile] using hc)
    rw [Nat.add_comm 1 fuel, run_succ_of_apply h0 hi]
    rfl
  | seq _ _ ihp ihq =>
    intro code o hc fuel
    simp only [compile] at hc
    have hp := hc.append_left
    have hq := hc.append_right
    rw [length_compile] at hq
    rw [Nat.add_assoc, ihp hp, ihq hq]
    simp only [length, Nat.add_assoc]
  | @iteTrue a b p q mem mem' c hab _ ih =>
    intro code o hc fuel
    have hc' : CodeAt code o (.branchLE a b (o + 1) (o + p.length + 2) :: (p.compile (o + 1) ++
        .branchLE 0 0 (o + p.length + q.length + 2) (o + p.length + q.length + 2) ::
          q.compile (o + p.length + 2))) := by
      simpa [compile] using hc
    have hjmp := hc'.tail.mid
    rw [length_compile] at hjmp
    rw [show c + 2 + fuel = (c + (fuel + 1)) + 1 by omega, run_succ_of_branchLE hc'.head]
    simp only [hab, ↓reduceIte]
    rw [ih hc'.tail.append_left, run_succ_of_branchLE hjmp]
    simp only [le_refl, ↓reduceIte, length]
    congr 1
    omega
  | @iteFalse a b p q mem mem' c hab _ ih =>
    intro code o hc fuel
    have hc' : CodeAt code o (.branchLE a b (o + 1) (o + p.length + 2) :: (p.compile (o + 1) ++
        .branchLE 0 0 (o + p.length + q.length + 2) (o + p.length + q.length + 2) ::
          q.compile (o + p.length + 2))) := by
      simpa [compile] using hc
    have hq := hc'.tail.append_right.tail
    rw [length_compile, show o + 1 + p.length + 1 = o + p.length + 2 by omega] at hq
    rw [show c + 1 + fuel = (c + fuel) + 1 by omega, run_succ_of_branchLE hc'.head]
    simp only [hab, ↓reduceIte]
    rw [ih hq]
    simp only [length]
    congr 1
    omega
  | @loopDone a b body mem hab =>
    intro code o hc fuel
    have hc' : CodeAt code o (.branchLE a b (o + 1) (o + body.length + 2) ::
        (body.compile (o + 1) ++ [.branchLE 0 0 o o])) := by
      simpa [compile] using hc
    rw [Nat.add_comm 1 fuel, run_succ_of_branchLE hc'.head]
    simp only [hab, ↓reduceIte, length, Nat.add_assoc]
  | @loopStep a b body m₁ m₂ m₃ c₁ c₂ hab _ _ ihb ihl =>
    intro code o hc fuel
    have hc' : CodeAt code o (.branchLE a b (o + 1) (o + body.length + 2) ::
        (body.compile (o + 1) ++ [.branchLE 0 0 o o])) := by
      simpa [compile] using hc
    have hjmp := hc'.tail.mid
    rw [length_compile] at hjmp
    rw [show c₁ + c₂ + 2 + fuel = (c₁ + ((c₂ + fuel) + 1)) + 1 by omega,
      run_succ_of_branchLE hc'.head]
    simp only [hab, ↓reduceIte]
    rw [ihb hc'.tail.append_left, run_succ_of_branchLE hjmp]
    simp only [le_refl, ↓reduceIte]
    rw [ihl hc]

/-- **Halting of a whole program.** If `p` executes from `mem` to `mem'` in `c` instructions,
then `p.toCode` started at address `0` on `mem` halts on `mem'` after `c + 1` instructions. -/
theorem Exec.run_toCode {p : Prog} {mem mem' : ℕ → ℝ} {c : ℕ} (h : Exec p mem mem' c) :
    run p.toCode (c + 1) 0 mem = some mem' := by
  have hc : CodeAt p.toCode 0 (p.compile 0) := by
    intro i hi
    simp [toCode, List.getElem?_append_left hi]
  rw [h.run_eq hc 1]
  apply run_succ_of_halt
  simp [toCode]

/-- **Loops with an invariant.** If, for `t < N`, the invariant `I t` keeps the loop condition
true and a run of the body of cost at most `C` reaches `I (t + 1)`, and `I N` makes the condition
false, then from `I 0` the loop ends in `I N` within `N * (C + 2) + 1` instructions. -/
private theorem Exec.loop_of_invariant {a b : ℕ} {body : Prog} (I : ℕ → (ℕ → ℝ) → Prop) (N C : ℕ)
    (hstep : ∀ t < N, ∀ mem, I t mem →
      mem a ≤ mem b ∧ ∃ mem' c, Exec body mem mem' c ∧ c ≤ C ∧ I (t + 1) mem')
    (hstop : ∀ mem, I N mem → ¬ mem a ≤ mem b) {mem : ℕ → ℝ} (h0 : I 0 mem) :
    ∃ mem' c, Exec (loop a b body) mem mem' c ∧ c ≤ N * (C + 2) + 1 ∧ I N mem' := by
  suffices ∀ d t, t + d = N → ∀ mem, I t mem →
      ∃ mem' c, Exec (loop a b body) mem mem' c ∧ c ≤ d * (C + 2) + 1 ∧ I N mem' from
    this N 0 (by omega) mem h0
  intro d
  induction d with
  | zero =>
    intro t ht mem hI
    subst ht
    exact ⟨mem, 1, Exec.loopDone (hstop mem (by simpa using hI)), by omega, by simpa using hI⟩
  | succ d ih =>
    intro t ht mem hI
    obtain ⟨hab, mem₁, c₁, hb, hc₁, hI₁⟩ := hstep t (by omega) mem hI
    obtain ⟨mem₂, c₂, hl, hc₂, hI₂⟩ := ih (t + 1) (by omega) mem₁ hI₁
    refine ⟨mem₂, c₁ + c₂ + 2, Exec.loopStep hab hb hl, ?_, hI₂⟩
    nlinarith

/-! ### Single instructions -/

private theorem Exec.literal (d k : ℕ) (mem : ℕ → ℝ) :
    Exec (Prog.op (.literal d k)) mem (Function.update mem d k) 1 :=
  Exec.op rfl

private theorem Exec.add (d a b : ℕ) (mem : ℕ → ℝ) :
    Exec (Prog.op (.add d a b)) mem (Function.update mem d (mem a + mem b)) 1 :=
  Exec.op rfl

private theorem Exec.sub (d a b : ℕ) (mem : ℕ → ℝ) :
    Exec (Prog.op (.sub d a b)) mem (Function.update mem d (mem a - mem b)) 1 :=
  Exec.op rfl

private theorem Exec.mul (d a b : ℕ) (mem : ℕ → ℝ) :
    Exec (Prog.op (.mul d a b)) mem (Function.update mem d (mem a * mem b)) 1 :=
  Exec.op rfl

private theorem Exec.read {d a : ℕ} {mem : ℕ → ℝ} {n : ℕ} (h : mem a = n) :
    Exec (Prog.op (.read d a)) mem (Function.update mem d (mem n)) 1 := by
  apply Exec.op
  simp [Instruction.apply, h]

private theorem Exec.write {a b : ℕ} {mem : ℕ → ℝ} {n : ℕ} (h : mem a = n) :
    Exec (Prog.op (.write a b)) mem (Function.update mem n (mem b)) 1 := by
  apply Exec.op
  simp [Instruction.apply, h]

/-! ### Counting loops -/

/-- **Counting loop.** The program that sets word `i` to `0`, then, while word `i` is at most word
`lim`, runs `body` and adds word `one` to word `i`. -/
def forLoop (i lim one : ℕ) (body : Prog) : Prog :=
  seq (op (.literal i 0)) (loop i lim (seq body (op (.add i i one))))

/-- **Counting loops with an invariant.** Suppose that, for `t < N`, whenever `I t` holds with
word `i` equal to `t`, word `lim` to `N - 1` and word `one` to `1`, the body ends within `C`
instructions with those three words unchanged and with `I (t + 1)` holding once word `i` is set
to `t + 1`. Then from `I 0`, holding once word `i` is set to `0`, the loop ends in `I N` within
`N * (C + 3) + 2` instructions. -/
private theorem Exec.forLoop {i lim one : ℕ} {body : Prog} (N C : ℕ) (I : ℕ → (ℕ → ℝ) → Prop)
    (hil : i ≠ lim) (hio : i ≠ one)
    (hbody : ∀ t < N, ∀ mem, I t mem → mem i = t → mem lim = (N : ℝ) - 1 → mem one = 1 →
      ∃ mem' c, Exec body mem mem' c ∧ c ≤ C ∧ mem' i = t ∧ mem' lim = (N : ℝ) - 1 ∧
        mem' one = 1 ∧ I (t + 1) (Function.update mem' i ((t : ℝ) + 1)))
    {mem : ℕ → ℝ} (hlim : mem lim = (N : ℝ) - 1) (hone : mem one = 1)
    (h0 : I 0 (Function.update mem i 0)) :
    ∃ mem' c, Exec (Prog.forLoop i lim one body) mem mem' c ∧ c ≤ N * (C + 3) + 2 ∧ I N mem' ∧
      mem' i = N ∧ mem' lim = (N : ℝ) - 1 ∧ mem' one = 1 := by
  let J : ℕ → (ℕ → ℝ) → Prop := fun t m =>
    I t m ∧ m i = t ∧ m lim = (N : ℝ) - 1 ∧ m one = 1
  have hJ0 : J 0 (Function.update mem i 0) := by
    refine ⟨h0, by simp, ?_, ?_⟩
    · rw [Function.update_of_ne (Ne.symm hil)]; exact hlim
    · rw [Function.update_of_ne (Ne.symm hio)]; exact hone
  obtain ⟨mem', c, hl, hc, hJ⟩ := Exec.loop_of_invariant (a := i) (b := lim)
    (body := Prog.seq body (Prog.op (.add i i one))) J N (C + 1) (by
      intro t ht m ⟨hI, hmi, hml, hmo⟩
      refine ⟨?_, ?_⟩
      · rw [hmi, hml]
        have : (t : ℝ) + 1 ≤ N := by exact_mod_cast ht
        linarith
      · obtain ⟨m', c', hb, hc', hm'i, hm'l, hm'o, hI'⟩ := hbody t ht m hI hmi hml hmo
        refine ⟨_, c' + 1, Exec.seq hb (Exec.add i i one m'), by omega, ?_⟩
        rw [hm'i, hm'o]
        refine ⟨hI', by simp, ?_, ?_⟩
        · rw [Function.update_of_ne (Ne.symm hil)]; exact hm'l
        · rw [Function.update_of_ne (Ne.symm hio)]; exact hm'o) (by
      intro m ⟨_, hmi, hml, _⟩
      rw [hmi, hml]
      linarith) hJ0
  have hlit := Exec.literal i 0 mem
  rw [Nat.cast_zero] at hlit
  refine ⟨mem', 1 + c, Exec.seq hlit hl, ?_, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  have : (N * (C + 1 + 2) + 1 : ℕ) = N * (C + 3) + 1 := by ring
  omega

/-! ### Programs without `exp` -/

/-- **Programs without `exp`.** `p.noExp` is `true` exactly when no instruction `op i` of `p` is
an `exp` instruction. -/
def noExp : Prog → Bool
  | skip => true
  | op (.exp _ _) => false
  | op _ => true
  | seq p q => p.noExp && q.noExp
  | ite _ _ p q => p.noExp && q.noExp
  | loop _ _ body => body.noExp

private theorem exp_not_mem_compile {p : Prog} (h : p.noExp = true) (o a b : ℕ) :
    Instruction.exp a b ∉ p.compile o := by
  induction p generalizing o with
  | skip => simp [compile]
  | op i => cases i <;> simp_all [noExp, compile]
  | seq p q ihp ihq =>
    simp only [noExp, Bool.and_eq_true] at h
    simp [compile, ihp h.1, ihq h.2]
  | ite a' b' p q ihp ihq =>
    simp only [noExp, Bool.and_eq_true] at h
    simp [compile, ihp h.1, ihq h.2]
  | loop a' b' body ih =>
    simp only [noExp] at h
    simp [compile, ih h]

/-- **Code without `exp`.** If `p.noExp` holds, then no instruction `exp a b` occurs in the code
`p.toCode`. -/
theorem exp_not_mem_toCode {p : Prog} (h : p.noExp = true) (a b : ℕ) :
    Instruction.exp a b ∉ p.toCode := by
  simp [toCode, exp_not_mem_compile h]

/-! ### Specifications -/

/-- **Specification.** `Spec p mem C Q`: the program `p` has an execution `Prog.Exec` from the
memory `mem` that executes at most `C` instructions and ends on a memory satisfying `Q`. -/
def Spec (p : Prog) (mem : ℕ → ℝ) (C : ℕ) (Q : (ℕ → ℝ) → Prop) : Prop :=
  ∃ mem' c, Exec p mem mem' c ∧ c ≤ C ∧ Q mem'

theorem Spec.mono {p : Prog} {mem : ℕ → ℝ} {C C' : ℕ} {Q Q' : (ℕ → ℝ) → Prop}
    (h : Spec p mem C Q) (hC : C ≤ C') (hQ : ∀ m, Q m → Q' m) : Spec p mem C' Q' := by
  obtain ⟨m, c, he, hc, hq⟩ := h
  exact ⟨m, c, he, hc.trans hC, hQ m hq⟩

theorem Spec.seq {p q : Prog} {mem : ℕ → ℝ} {C₁ C₂ : ℕ} {Q R : (ℕ → ℝ) → Prop}
    (hp : Spec p mem C₁ Q) (hq : ∀ m, Q m → Spec q m C₂ R) :
    Spec (Prog.seq p q) mem (C₁ + C₂) R := by
  obtain ⟨m₁, c₁, he₁, hc₁, hq₁⟩ := hp
  obtain ⟨m₂, c₂, he₂, hc₂, hq₂⟩ := hq m₁ hq₁
  exact ⟨m₂, c₁ + c₂, Exec.seq he₁ he₂, by omega, hq₂⟩

theorem Spec.skip {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop} (h : Q mem) : Spec Prog.skip mem 0 Q :=
  ⟨mem, 0, Exec.skip mem, le_rfl, h⟩

theorem Spec.literal {d k : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop}
    (h : Q (Function.update mem d k)) : Spec (Prog.op (.literal d k)) mem 1 Q :=
  ⟨_, 1, Exec.literal d k mem, le_rfl, h⟩

theorem Spec.add {d a b : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop}
    (h : Q (Function.update mem d (mem a + mem b))) : Spec (Prog.op (.add d a b)) mem 1 Q :=
  ⟨_, 1, Exec.add d a b mem, le_rfl, h⟩

theorem Spec.sub {d a b : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop}
    (h : Q (Function.update mem d (mem a - mem b))) : Spec (Prog.op (.sub d a b)) mem 1 Q :=
  ⟨_, 1, Exec.sub d a b mem, le_rfl, h⟩

theorem Spec.mul {d a b : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop}
    (h : Q (Function.update mem d (mem a * mem b))) : Spec (Prog.op (.mul d a b)) mem 1 Q :=
  ⟨_, 1, Exec.mul d a b mem, le_rfl, h⟩

theorem Spec.read {d a n : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop} (ha : mem a = n)
    (h : Q (Function.update mem d (mem n))) : Spec (Prog.op (.read d a)) mem 1 Q :=
  ⟨_, 1, Exec.read ha, le_rfl, h⟩

theorem Spec.write {a b n : ℕ} {mem : ℕ → ℝ} {Q : (ℕ → ℝ) → Prop} (ha : mem a = n)
    (h : Q (Function.update mem n (mem b))) : Spec (Prog.op (.write a b)) mem 1 Q :=
  ⟨_, 1, Exec.write ha, le_rfl, h⟩

theorem Spec.ite {a b : ℕ} {p q : Prog} {mem : ℕ → ℝ} {C₁ C₂ : ℕ} {Q : (ℕ → ℝ) → Prop}
    (hp : mem a ≤ mem b → Spec p mem C₁ Q) (hq : ¬ mem a ≤ mem b → Spec q mem C₂ Q) :
    Spec (Prog.ite a b p q) mem (max C₁ C₂ + 2) Q := by
  by_cases h : mem a ≤ mem b
  · obtain ⟨m, c, he, hc, hQ⟩ := hp h
    exact ⟨m, c + 2, Exec.iteTrue h he, by omega, hQ⟩
  · obtain ⟨m, c, he, hc, hQ⟩ := hq h
    exact ⟨m, c + 1, Exec.iteFalse h he, by omega, hQ⟩

theorem Spec.ite_pos {a b : ℕ} {p q : Prog} {mem : ℕ → ℝ} {C : ℕ} {Q : (ℕ → ℝ) → Prop}
    (h : mem a ≤ mem b) (hp : Spec p mem C Q) : Spec (Prog.ite a b p q) mem (C + 2) Q := by
  obtain ⟨m, c, he, hc, hQ⟩ := hp
  exact ⟨m, c + 2, Exec.iteTrue h he, by omega, hQ⟩

theorem Spec.ite_neg {a b : ℕ} {p q : Prog} {mem : ℕ → ℝ} {C : ℕ} {Q : (ℕ → ℝ) → Prop}
    (h : ¬ mem a ≤ mem b) (hq : Spec q mem C Q) : Spec (Prog.ite a b p q) mem (C + 1) Q := by
  obtain ⟨m, c, he, hc, hQ⟩ := hq
  exact ⟨m, c + 1, Exec.iteFalse h he, by omega, hQ⟩

/-- **Loop rule.** Let `I t` be predicates on memories, for natural numbers `t`. Suppose that
for every `t < N`, every memory `mem` satisfying `I t` passes the test `mem a ≤ mem b` and `body`
started on `mem` ends within `C` instructions on a memory satisfying `I (t + 1)`, and that every
memory satisfying `I N` fails the test. Then `Prog.loop a b body` started on a memory satisfying
`I 0` ends within `N * (C + 2) + 1` instructions on a memory satisfying `I N`. -/
theorem Spec.loop {a b : ℕ} {body : Prog} (I : ℕ → (ℕ → ℝ) → Prop) (N C : ℕ)
    (hstep : ∀ t < N, ∀ mem, I t mem → mem a ≤ mem b ∧ Spec body mem C (I (t + 1)))
    (hstop : ∀ mem, I N mem → ¬ mem a ≤ mem b) {mem : ℕ → ℝ} (h0 : I 0 mem) :
    Spec (Prog.loop a b body) mem (N * (C + 2) + 1) (I N) := by
  obtain ⟨m, c, he, hc, hI⟩ := Exec.loop_of_invariant I N C (fun t ht m hm => by
    obtain ⟨hab, m', c', he', hc', hI'⟩ := hstep t ht m hm
    exact ⟨hab, m', c', he', hc', hI'⟩) hstop h0
  exact ⟨m, c, he, hc, hI⟩

/-- **Counting loop rule.** Let `I t` be predicates on memories, for natural numbers `t`, and let
word `i` differ from words `lim` and `one`. Suppose that for every `t < N`, `body` started on a
memory satisfying `I t` in which words `i`, `lim` and `one` hold `t`, the real number `N - 1` and
`1` ends within `C` instructions on a memory `m'` in which these words still hold `t`, `N - 1` and
`1` and such that `m'` with word `i` set to `t + 1` satisfies `I (t + 1)`. Then
`Prog.forLoop i lim one body`, started on a memory `mem` in which words `lim` and `one` hold
`N - 1` and `1` and such that `mem` with word `i` set to `0` satisfies `I 0`, ends within
`N * (C + 3) + 2` instructions on a memory satisfying `I N` in which words `i`, `lim` and `one`
hold `N`, `N - 1` and `1`. -/
theorem Spec.forLoop {i lim one : ℕ} {body : Prog} (N C : ℕ) (I : ℕ → (ℕ → ℝ) → Prop)
    (hil : i ≠ lim) (hio : i ≠ one)
    (hbody : ∀ t < N, ∀ mem, I t mem → mem i = t → mem lim = (N : ℝ) - 1 → mem one = 1 →
      Spec body mem C (fun m' => m' i = t ∧ m' lim = (N : ℝ) - 1 ∧ m' one = 1 ∧
        I (t + 1) (Function.update m' i ((t : ℝ) + 1))))
    {mem : ℕ → ℝ} (hlim : mem lim = (N : ℝ) - 1) (hone : mem one = 1)
    (h0 : I 0 (Function.update mem i 0)) :
    Spec (Prog.forLoop i lim one body) mem (N * (C + 3) + 2)
      (fun m' => I N m' ∧ m' i = N ∧ m' lim = (N : ℝ) - 1 ∧ m' one = 1) := by
  obtain ⟨m, c, he, hc, hI, hi, hl, ho⟩ := Exec.forLoop N C I hil hio
    (fun t ht m hI hmi hml hmo => by
      obtain ⟨m', c', he', hc', h1, h2, h3, h4⟩ := hbody t ht m hI hmi hml hmo
      exact ⟨m', c', he', hc', h1, h2, h3, h4⟩) hlim hone h0
  exact ⟨m, c, he, hc, hI, hi, hl, ho⟩

/-! ### Instruction shorthands, frames and Boolean words -/

/-- **Literal instruction.** `iLit d k` is the one-instruction program `op (.literal d k)`. -/
abbrev iLit (d k : ℕ) : Prog := .op (.literal d k)

/-- **Addition instruction.** `iAdd d a b` is the one-instruction program `op (.add d a b)`. -/
abbrev iAdd (d a b : ℕ) : Prog := .op (.add d a b)

/-- **Subtraction instruction.** `iSub d a b` is the one-instruction program `op (.sub d a b)`. -/
abbrev iSub (d a b : ℕ) : Prog := .op (.sub d a b)

/-- **Multiplication instruction.** `iMul d a b` is the one-instruction program
`op (.mul d a b)`. -/
abbrev iMul (d a b : ℕ) : Prog := .op (.mul d a b)

/-- **Indirect read instruction.** `iRead d a` is the one-instruction program `op (.read d a)`. -/
abbrev iRead (d a : ℕ) : Prog := .op (.read d a)

/-- **Indirect write instruction.** `iWrite a b` is the one-instruction program
`op (.write a b)`. -/
abbrev iWrite (a b : ℕ) : Prog := .op (.write a b)

theorem Spec.add' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iAdd d a b) mem 1 (· = Function.update mem d (mem a + mem b)) := Spec.add rfl

theorem Spec.sub' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iSub d a b) mem 1 (· = Function.update mem d (mem a - mem b)) := Spec.sub rfl

theorem Spec.mul' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iMul d a b) mem 1 (· = Function.update mem d (mem a * mem b)) := Spec.mul rfl

theorem Spec.lit' (d k : ℕ) (mem : ℕ → ℝ) :
    Spec (iLit d k) mem 1 (· = Function.update mem d k) := Spec.literal rfl

theorem Spec.read' {d a : ℕ} {mem : ℕ → ℝ} {n : ℕ} (ha : mem a = n) :
    Spec (iRead d a) mem 1 (· = Function.update mem d (mem n)) := Spec.read ha rfl

theorem Spec.write' {a b : ℕ} {mem : ℕ → ℝ} {n : ℕ} (ha : mem a = n) :
    Spec (iWrite a b) mem 1 (· = Function.update mem n (mem b)) := Spec.write ha rfl

/-- **Frame condition.** `Keeps S mem mem'`: every cell `x` with `¬ S x` holds the same value in
`mem'` as in `mem`. -/
abbrev Keeps (S : ℕ → Prop) (mem mem' : ℕ → ℝ) : Prop := ∀ x, ¬ S x → mem' x = mem x

/-- **Boolean word.** `bv b` is the real number `b.toNat`: `1` for `true` and `0` for `false`. -/
abbrev bv (b : Bool) : ℝ := (b.toNat : ℝ)

theorem one_le_bv {b : Bool} : (1 : ℝ) ≤ bv b ↔ b = true := by
  cases b <;> simp [bv]

end Prog

end Cslib.Computability.RealExpRAM
