/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.RAMMachines

/-!
# Structured programs for the random-access machine

`Cslib.Decidability.ramExecN` executes a flat list of instructions with absolute jump targets.
This file adds a small structured language with assignments, sequencing, conditionals and while
loops, a compiler to instruction lists, a big-step semantics that counts executed instructions,
and rules that bound the cost of a program and describe the registers at its end.

An input list starts in registers `1, …, n`, where a program also wants to keep its variables.
For `K ≥ 3`, `RAMCmd.relocate K` moves it to consecutive registers from register `n + K + 1` on, so
that registers `0, …, K` are free for variables and all registers after the input hold `0`.

## Main definitions

* `RAMAnswersWithin`: a program answers a yes-no question about one input list within a number
  of steps.
* `RAMCmd`, `RAMCmd.compile`: structured programs and their instruction lists.
* `RAMCmd.Runs`: the executions of a structured program, with their costs.
* `RAMCmd.Spec`: a program ends within a number of steps in registers with a given property.
* `RAMCmd.eval`: the registers after a program without loops.
* `RAMCmd.relocate`: the program that moves the input.

## Main results

* `RAMCmd.Runs.ramExecN_compile`: the compiled program executes each run with the same number of
  steps.
* `RAMCmd.Spec.ramAnswersWithin`: from a specification of a structured program to the steps of the
  random-access machine.
* `RAMCmd.Spec.of_loopFree`, `RAMCmd.Spec.seq` and `RAMCmd.Spec.loop`: rules for programs without
  loops, sequences and loops.
* `RAMCmd.spec_relocate`: the specification of `RAMCmd.relocate`.

## References

The machine is `Cslib.Decidability.ramStep`. The structured language is introduced here.
-/

@[expose] public section

namespace Cslib.Decidability

/-- **Answering a question about one input within a time bound.** For a RAM program, a list
`w = (w₁, …, wₙ)` of natural numbers, a proposition `P` and a bound `b`: started with `n` in
register `0`, `wᵢ` in register `i` for `1 ≤ i ≤ n`, and `0` in every other register, in the
accumulator and in the program counter, the program has halted after some number `t ≤ b` of steps,
with `1` in the accumulator if `P` holds and `0` if it does not. The input convention is that of
`Cslib.Decidability.RAMDecidesWithin`. -/
def RAMAnswersWithin (prog : List RAMInstr) (w : List ℕ) (P : Prop) (b : ℕ) : Prop :=
  ∃ t ≤ b, prog.length ≤ (ramExecN prog t (ramInit (w.length :: w))).pc ∧
    (P ∧ (ramExecN prog t (ramInit (w.length :: w))).acc = 1 ∨
      ¬ P ∧ (ramExecN prog t (ramInit (w.length :: w))).acc = 0)

/-- **Deciding a predicate on words answers it for each word.** For a coding `e` of letters by
natural numbers, a RAM program decides a predicate `L` on words within the bound `B` exactly when,
for every word `w`, it answers `L w` on the codes of the letters of `w` within `B w` steps. -/
theorem ramDecidesWithin_iff_forall_ramAnswersWithin {T : Type*} (e : T → ℕ)
    (prog : List RAMInstr) (L : List T → Prop) (B : List T → ℕ) :
    RAMDecidesWithin e prog L B ↔ ∀ w, RAMAnswersWithin prog (w.map e) (L w) (B w) := by
  simp only [RAMDecidesWithin, RAMAnswersWithin, List.length_map]

/-- **Structured RAM program.** The constructors are: do nothing; assign to a store destination
the value of an operand, changed by a list of further operands that are added (`true`) or
subtracted with truncation at `0` (`false`) from left to right; run two programs one after the
other; run the first of two programs if an operand is `0` and the second otherwise; and repeat a
program while an operand is not `0`. -/
inductive RAMCmd where
  | skip : RAMCmd
  | set (d : RAMDest) (a : RAMAddr) (bs : List (Bool × RAMAddr)) : RAMCmd
  | seq (p q : RAMCmd) : RAMCmd
  | ifz (a : RAMAddr) (p q : RAMCmd) : RAMCmd
  | loop (a : RAMAddr) (p : RAMCmd) : RAMCmd

namespace RAMCmd

/-- **Operand value in given registers.** The number that an operand of the random-access machine
denotes when the registers have the given contents. -/
def res (s : ℕ → ℕ) : RAMAddr → ℕ
  | .imm n => n
  | .dir r => s r
  | .ind r => s (s r)

/-- **Store destination in given registers.** The register that a store destination of the
random-access machine denotes when the registers have the given contents. -/
def dest (s : ℕ → ℕ) : RAMDest → ℕ
  | .dir r => r
  | .ind r => s r

/-- **Effect of one summand.** Adds the value of the operand to `x` if the flag is `true`, and
subtracts it with truncation at `0` if the flag is `false`. -/
def bump (s : ℕ → ℕ) (x : ℕ) (b : Bool × RAMAddr) : ℕ :=
  if b.1 then x + res s b.2 else x - res s b.2

/-- **Length of a compiled program.** The number of instructions that `RAMCmd.compile` emits. -/
def size : RAMCmd → ℕ
  | skip => 0
  | set _ _ bs => bs.length + 2
  | seq p q => p.size + q.size
  | ifz _ p q => q.size + p.size + 3
  | loop _ p => p.size + 3

/-- **Compiled program.** The instruction list of a structured program placed at address `o`. A
conditional loads its operand, jumps to its first program if the operand is `0`, and otherwise
runs its second program and jumps to the end. A loop loads its operand, leaves if it is `0`, and
otherwise runs its body and jumps back. -/
def compile : RAMCmd → ℕ → List RAMInstr
  | skip, _ => []
  | set d a bs, _ => .load a :: (bs.map fun b ↦ if b.1 then .add b.2 else .sub b.2) ++ [.store d]
  | seq p q, o => p.compile o ++ q.compile (o + p.size)
  | ifz a p q, o => [.load a, .jz (o + q.size + 3)] ++ q.compile (o + 2) ++
      [.jump (o + q.size + p.size + 3)] ++ p.compile (o + q.size + 3)
  | loop a p, o => [.load a, .jz (o + p.size + 3)] ++ p.compile (o + 2) ++ [.jump o]

/-- The compiled program has the announced length, at every address. -/
@[simp] theorem length_compile (c : RAMCmd) (o : ℕ) : (c.compile o).length = c.size := by
  induction c generalizing o with
  | skip => rfl
  | set d a bs => simp [compile, size]
  | seq p q hp hq => simp [compile, size, hp, hq]
  | ifz a p q hp hq => simp only [compile, size, List.length_append, hp, hq, List.length_cons,
      List.length_nil]; omega
  | loop a p hp => simp only [compile, size, List.length_append, hp, List.length_cons,
      List.length_nil]; omega

/-- **Executions of structured programs.** The relation between a program, registers `s`, registers
`s'` and a number `n` which says that the program, started in registers `s`, ends in registers `s'`
after `n` steps. Every instruction of the compiled program that is executed counts as one step. -/
inductive Runs : RAMCmd → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop where
  | skip (s) : Runs skip s s 0
  | set (d a bs s) :
      Runs (set d a bs) s (Function.update s (dest s d) (bs.foldl (bump s) (res s a)))
        (bs.length + 2)
  | seq {p q s t u m n} (hp : Runs p s t m) (hq : Runs q t u n) : Runs (seq p q) s u (m + n)
  | ifz_zero {a p q s t n} (h : res s a = 0) (hp : Runs p s t n) : Runs (ifz a p q) s t (n + 2)
  | ifz_ne {a p q s t n} (h : res s a ≠ 0) (hq : Runs q s t n) : Runs (ifz a p q) s t (n + 3)
  | loop_zero {a p s} (h : res s a = 0) : Runs (.loop a p) s s 2
  | loop_ne {a p s t u m n} (h : res s a ≠ 0) (hp : Runs p s t m) (hw : Runs (.loop a p) t u n) :
      Runs (.loop a p) s u (m + n + 3)

/-- The code `c` stands in the program `prog` from address `o` on. -/
private def At (prog : List RAMInstr) (o : ℕ) (c : List RAMInstr) : Prop :=
  ∀ i < c.length, prog[o + i]? = c[i]?

private theorem At.left {prog : List RAMInstr} {o : ℕ} {c d : List RAMInstr}
    (h : At prog o (c ++ d)) : At prog o c := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem At.right {prog : List RAMInstr} {o : ℕ} {c d : List RAMInstr}
    (h : At prog o (c ++ d)) : At prog (o + c.length) d := fun i hi ↦ by
  rw [add_assoc, h (c.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp

private theorem At.head {prog : List RAMInstr} {o : ℕ} {i : RAMInstr} {c : List RAMInstr}
    (h : At prog o (i :: c)) : prog[o]? = some i := by simpa using h 0 (by simp)

private theorem At.tail {prog : List RAMInstr} {o : ℕ} {i : RAMInstr} {c : List RAMInstr}
    (h : At prog o (i :: c)) : At prog (o + 1) c := At.right (c := [i]) h

private theorem ramExecN_add (prog : List RAMInstr) (m n : ℕ) (s : RAMState) :
    ramExecN prog (m + n) s = ramExecN prog n (ramExecN prog m s) := by
  rw [ramExecN, add_comm, Function.iterate_add_apply]
  rfl

private theorem ramExecN_one (prog : List RAMInstr) (s : RAMState) :
    ramExecN prog 1 s = ramStep prog s := rfl

private theorem ramResolve_eq (o a : ℕ) (s : ℕ → ℕ) (x : RAMAddr) :
    ramResolve ⟨o, a, s⟩ x = res s x := by cases x <;> rfl

private theorem ramExecN_bumps {prog : List RAMInstr} {bs : List (Bool × RAMAddr)} {o : ℕ}
    (h : At prog o (bs.map fun b ↦ if b.1 then .add b.2 else .sub b.2)) (x : ℕ) (s : ℕ → ℕ) :
    ramExecN prog bs.length ⟨o, x, s⟩ = ⟨o + bs.length, bs.foldl (bump s) x, s⟩ := by
  induction bs generalizing o x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, add_comm bs.length 1, ramExecN_add, ramExecN_one]
    have hstep : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, bump s x b, s⟩ := by
      have := At.head h
      rcases b with ⟨_ | _, a⟩ <;> simp only [ramStep] <;> rw [this] <;>
        simp [bump, ramResolve_eq]
    rw [hstep, ih (At.tail h), List.foldl_cons, add_assoc]

/-- **Correctness of the compiler.** If the structured program `c` runs from registers `s` to
registers `s'` in `n` steps, then every machine program that contains the code of `c` compiled for
address `o` from address `o` on gets, in `n` steps and from every accumulator value, from the
start of this code to its end with registers `s'`. -/
theorem Runs.ramExecN_compile {c : RAMCmd} {s s' : ℕ → ℕ} {n : ℕ} (h : Runs c s s' n)
    {prog : List RAMInstr} {o : ℕ}
    (hc : ∀ i < (c.compile o).length, prog[o + i]? = (c.compile o)[i]?) (x : ℕ) :
    ∃ x', ramExecN prog n ⟨o, x, s⟩ = ⟨o + c.size, x', s'⟩ := by
  change At prog o (c.compile o) at hc
  induction h generalizing o x with
  | skip s => exact ⟨x, rfl⟩
  | set d a bs s =>
    have h₁ : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head hc]
      simp [ramResolve_eq]
    have h₂ := ramExecN_bumps (At.tail (At.left hc)) (res s a) s
    have h₃ := At.head (At.right hc)
    refine ⟨bs.foldl (bump s) (res s a), ?_⟩
    rw [show bs.length + 2 = 1 + (bs.length + 1) by omega, ramExecN_add, ramExecN_one, h₁,
      ramExecN_add, h₂, ramExecN_one]
    simp only [List.length_cons, List.length_map] at h₃
    simp only [ramStep]
    rw [show o + 1 + bs.length = o + (bs.length + 1) by omega, h₃]
    simp only [size, RAMState.mk.injEq, true_and]
    exact ⟨by omega, by cases d <;> rfl⟩
  | seq hp hq ihp ihq =>
    obtain ⟨y, hy⟩ := ihp x (At.left hc)
    have hr := At.right hc
    rw [length_compile] at hr
    obtain ⟨z, hz⟩ := ihq y hr
    exact ⟨z, by rw [ramExecN_add, hy, hz, size, add_assoc]⟩
  | @ifz_zero a p q s t n h hp ih =>
    have h₁ : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.left (At.left (At.left hc)))]
      simp [ramResolve_eq]
    have h₂ : ramStep prog ⟨o + 1, res s a, s⟩ = ⟨o + q.size + 3, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.tail (At.left (At.left (At.left hc))))]
      simp [h]
    have hr := At.right hc
    simp only [List.length_append, length_compile, List.length_cons, List.length_nil] at hr
    rw [show o + (0 + 1 + 1 + q.size + (0 + 1)) = o + q.size + 3 by omega] at hr
    obtain ⟨y, hy⟩ := ih (res s a) hr
    refine ⟨y, ?_⟩
    rw [show n + 2 = 1 + (1 + n) by omega, ramExecN_add, ramExecN_one, h₁, ramExecN_add,
      ramExecN_one, h₂, hy]
    simp only [size, RAMState.mk.injEq, and_true]
    omega
  | @ifz_ne a p q s t n h hq ih =>
    have h₁ : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.left (At.left (At.left hc)))]
      simp [ramResolve_eq]
    have h₂ : ramStep prog ⟨o + 1, res s a, s⟩ = ⟨o + 2, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.tail (At.left (At.left (At.left hc))))]
      simp [h]
    obtain ⟨y, hy⟩ := ih (o := o + 2) (res s a) (At.right (At.left (At.left hc)))
    have hj := At.head (At.right (At.left hc))
    simp only [List.length_append, length_compile, List.length_cons, List.length_nil] at hj
    refine ⟨y, ?_⟩
    rw [show n + 3 = 1 + (1 + (n + 1)) by omega, ramExecN_add, ramExecN_one, h₁, ramExecN_add,
      ramExecN_one, h₂, ramExecN_add, hy, ramExecN_one]
    simp only [ramStep]
    rw [show o + 2 + q.size = o + (0 + 1 + 1 + q.size) by omega, hj]
    simp only [size, RAMState.mk.injEq, and_true]
    omega
  | @loop_zero a p s h =>
    have h₁ : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.left (At.left hc))]
      simp [ramResolve_eq]
    have h₂ : ramStep prog ⟨o + 1, res s a, s⟩ = ⟨o + p.size + 3, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.tail (At.left (At.left hc)))]
      simp [h]
    exact ⟨res s a, by rw [show 2 = 1 + 1 by rfl, ramExecN_add, ramExecN_one, ramExecN_one,
      h₁, h₂, size, add_assoc]⟩
  | @loop_ne a p s t u m n h hp hw ihp ihw =>
    have h₁ : ramStep prog ⟨o, x, s⟩ = ⟨o + 1, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.left (At.left hc))]
      simp [ramResolve_eq]
    have h₂ : ramStep prog ⟨o + 1, res s a, s⟩ = ⟨o + 2, res s a, s⟩ := by
      simp only [ramStep]
      rw [At.head (At.tail (At.left (At.left hc)))]
      simp [h]
    obtain ⟨y, hy⟩ := ihp (o := o + 2) (res s a) (At.right (At.left hc))
    have hj := At.head (At.right hc)
    simp only [List.length_append, length_compile, List.length_cons, List.length_nil] at hj
    obtain ⟨z, hz⟩ := ihw y hc
    refine ⟨z, ?_⟩
    rw [show m + n + 3 = 1 + (1 + (m + (1 + n))) by omega, ramExecN_add, ramExecN_one, h₁,
      ramExecN_add, ramExecN_one, h₂, ramExecN_add, hy, ramExecN_add, ramExecN_one]
    have h₃ : ramStep prog ⟨o + 2 + p.size, y, t⟩ = ⟨o, y, t⟩ := by
      simp only [ramStep]
      rw [show o + 2 + p.size = o + (0 + 1 + 1 + p.size) by omega, hj]
    rw [h₃, hz]

/-- **Specification of a structured program.** Started in registers `s`, the program ends within
`b` machine steps, in registers with the property `Q`. -/
def Spec (c : RAMCmd) (s : ℕ → ℕ) (b : ℕ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ s' n, Runs c s s' n ∧ n ≤ b ∧ Q s'

/-- **Weakening a specification.** A specification stays valid for a larger bound and a weaker
property of the final registers. -/
theorem Spec.mono {c : RAMCmd} {s : ℕ → ℕ} {b b' : ℕ} {Q Q' : (ℕ → ℕ) → Prop} (h : Spec c s b Q)
    (hb : b ≤ b') (hQ : ∀ t, Q t → Q' t) : Spec c s b' Q' := by
  obtain ⟨t, n, hr, hn, ht⟩ := h
  exact ⟨t, n, hr, hn.trans hb, hQ t ht⟩

/-- **Specification of a sequence.** If the first program ends within `b` steps with property `Q`,
and the second one, started in any registers with property `Q`, ends within `b'` steps with
property `R`, then the sequence ends within `b + b'` steps with property `R`. -/
theorem Spec.seq {c d : RAMCmd} {s : ℕ → ℕ} {b b' : ℕ} {Q R : (ℕ → ℕ) → Prop} (h : Spec c s b Q)
    (h' : ∀ t, Q t → Spec d t b' R) : Spec (seq c d) s (b + b') R := by
  obtain ⟨t, n, hr, hn, ht⟩ := h
  obtain ⟨u, n', hr', hn', hu⟩ := h' t ht
  exact ⟨u, _, .seq hr hr', by omega, hu⟩

/-- The program that runs the listed programs one after the other. -/
def block (cs : List RAMCmd) : RAMCmd := cs.foldr seq skip

/-- **Specification of a loop with credit.** Let `I n` be a property of registers for each natural
number `n`, an invariant with measure `n`, and let `c` be a number of steps for each unit of the
measure. Suppose that from all registers with property `I n` in which the operand of the loop is not
`0`, the body ends within some number `b` of steps in registers with property `I n'` for some `n'`
with `b + 3 + c * n' ≤ c * n`. Then from registers with property `I n`, the loop ends within
`c * n + 2` steps, in registers with property `I n'` for some `n' ≤ n` in which the operand is
`0`. -/
theorem Spec.loop_of_credit {a : RAMAddr} {p : RAMCmd} {c : ℕ} (I : ℕ → (ℕ → ℕ) → Prop)
    (hbody : ∀ n s, I n s → res s a ≠ 0 →
      ∃ b, Spec p s b fun t ↦ ∃ n', b + 3 + c * n' ≤ c * n ∧ I n' t) {n : ℕ}
    {s : ℕ → ℕ} (hs : I n s) :
    Spec (.loop a p) s (c * n + 2) fun t ↦ ∃ n' ≤ n, I n' t ∧ res t a = 0 := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : res s a = 0
    · exact ⟨s, 2, .loop_zero h, by omega, n, le_rfl, hs, h⟩
    · obtain ⟨b, t, k, hr, hk, n', hle, ht⟩ := hbody n s hs h
      have hlt : n' < n := by
        by_contra hn
        have := Nat.mul_le_mul_left c (Nat.not_lt.mp hn)
        omega
      obtain ⟨u, k', hr', hk', n'', hle', hu⟩ := ih n' hlt ht
      exact ⟨u, _, .loop_ne h hr hr', by omega, n'', by omega, hu⟩

/-- **Specification of a loop.** Let `I n` be a property of registers for each natural number `n`,
an invariant with measure `n`. Suppose that from all registers with property `I n` in which the
operand of the loop is not `0`, the body ends within `b` steps in registers with property `I n'` for
some `n' < n`. Then from registers with property `I n`, the loop ends within `(b + 3) * n + 2`
steps, in registers with property `I n'` for some `n' ≤ n` in which the operand is `0`. -/
theorem Spec.loop {a : RAMAddr} {p : RAMCmd} {b : ℕ} (I : ℕ → (ℕ → ℕ) → Prop)
    (hbody : ∀ n s, I n s → res s a ≠ 0 → Spec p s b fun t ↦ ∃ n' < n, I n' t) {n : ℕ}
    {s : ℕ → ℕ} (hs : I n s) :
    Spec (.loop a p) s ((b + 3) * n + 2) fun t ↦ ∃ n' ≤ n, I n' t ∧ res t a = 0 := by
  refine Spec.loop_of_credit I (fun n s hs h ↦ ⟨b, (hbody n s hs h).mono le_rfl ?_⟩) hs
  rintro t ⟨n', hlt, ht⟩
  refine ⟨n', ?_, ht⟩
  have := Nat.mul_le_mul_left (b + 3) (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at this
  omega

/-- **Programs without loops.** Whether a structured program contains no loop. -/
def loopFree : RAMCmd → Bool
  | skip => true
  | set _ _ _ => true
  | seq p q => p.loopFree && q.loopFree
  | ifz _ p q => p.loopFree && q.loopFree
  | loop _ _ => false

/-- **Registers after a program without loops.** For a program without loops, the registers in
which it ends when started in given registers. Loops are skipped, so the value has this meaning
only for programs without loops. -/
def eval : RAMCmd → (ℕ → ℕ) → ℕ → ℕ
  | skip, s => s
  | set d a bs, s => Function.update s (dest s d) (bs.foldl (bump s) (res s a))
  | seq p q, s => q.eval (p.eval s)
  | ifz a p q, s => if res s a = 0 then p.eval s else q.eval s
  | loop _ _, s => s

/-- **Specification of a program without loops.** A program without loops executes each of its
instructions at most once, so it ends within as many steps as its compiled code is long, in the
registers that `RAMCmd.eval` gives. -/
theorem Spec.of_loopFree {c : RAMCmd} (hc : c.loopFree = true) {s : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hQ : Q (c.eval s)) : Spec c s c.size Q := by
  have key : ∀ (c : RAMCmd), c.loopFree = true → ∀ s, ∃ n ≤ c.size, Runs c s (c.eval s) n := by
    intro c
    induction c with
    | skip => exact fun _ s ↦ ⟨0, le_rfl, .skip s⟩
    | set d a bs => exact fun _ s ↦ ⟨_, le_rfl, .set d a bs s⟩
    | seq p q hp hq =>
      intro h s
      rw [loopFree, Bool.and_eq_true] at h
      obtain ⟨m, hm, hr⟩ := hp h.1 s
      obtain ⟨n, hn, hr'⟩ := hq h.2 (p.eval s)
      exact ⟨m + n, Nat.add_le_add hm hn, .seq hr hr'⟩
    | ifz a p q hp hq =>
      intro h s
      rw [loopFree, Bool.and_eq_true] at h
      by_cases h₀ : res s a = 0
      · obtain ⟨m, hm, hr⟩ := hp h.1 s
        refine ⟨m + 2, by simp only [size]; omega, ?_⟩
        rw [eval, ite_eq_left h₀]
        exact .ifz_zero h₀ hr
      · obtain ⟨m, hm, hr⟩ := hq h.2 s
        refine ⟨m + 3, by simp only [size]; omega, ?_⟩
        rw [eval, ite_eq_right h₀]
        exact .ifz_ne h₀ hr
    | loop a p => exact fun h ↦ absurd h (by simp [loopFree])
  obtain ⟨n, hn, hr⟩ := key c hc s
  exact ⟨_, n, hr, hn, hQ⟩

/-- **From a specification to the machine.** Suppose that the structured program `c`, started with
the length of `w` in register `0`, the entries of `w` in the registers from `1` on and `0`
elsewhere, ends within `b` steps in registers whose register `r` holds `1` if `P` holds and `0` if
it does not. Then the code of `c` followed by loading register `r` answers `P` on the input `w`
within `b + 1` steps of the random-access machine. -/
theorem Spec.ramAnswersWithin {c : RAMCmd} {w : List ℕ} {P : Prop} {b r : ℕ}
    (h : Spec c (ramInit (w.length :: w)).regs b fun s ↦ P ∧ s r = 1 ∨ ¬ P ∧ s r = 0) :
    RAMAnswersWithin (c.compile 0 ++ [.load (.dir r)]) w P (b + 1) := by
  obtain ⟨s, n, hr, hn, hs⟩ := h
  obtain ⟨x, hx⟩ := hr.ramExecN_compile (prog := c.compile 0 ++ [.load (.dir r)]) (o := 0)
    (fun i hi ↦ by rw [zero_add, List.getElem?_append_left hi]) 0
  have hstep : ramExecN (c.compile 0 ++ [.load (.dir r)]) (n + 1) (ramInit (w.length :: w)) =
      ⟨c.size + 1, s r, s⟩ := by
    rw [ramExecN_add]
    change ramExecN _ 1 (ramExecN _ n ⟨0, 0, (ramInit (w.length :: w)).regs⟩) = _
    rw [hx, ramExecN_one, zero_add]
    simp [ramStep, ramResolve]
  refine ⟨n + 1, by omega, ?_⟩
  rw [hstep]
  exact ⟨by simp, hs⟩

/-! ## Making room for variables -/

/-- The first `i` steps of moving the registers `1, …, K` to the place that register `0` points to:
when step `j + 1` is done, register `j + 1` points to the free place after the words moved. -/
def saveWords : ℕ → RAMCmd
  | 0 => skip
  | i + 1 => seq (saveWords i) (seq (set (.ind i) (.dir (i + 1)) [])
      (set (.dir (i + 1)) (.dir i) [(true, .imm 1)]))

/-- The body of the loop that moves the remaining input words. Register `1` points to the next
word, register `2` to its new place, and register `3` counts the words that are left. -/
def copyWord : RAMCmd :=
  seq (set (.ind 2) (.ind 1) []) (seq (set (.dir 1) (.dir 1) [(true, .imm 1)])
    (seq (set (.dir 2) (.dir 2) [(true, .imm 1)]) (set (.dir 3) (.dir 3) [(false, .imm 1)])))

/-- **Moving the input out of the way.** For a number `K ≥ 3` of variables and an input of length
`n`, given in the registers from `1` on with `n` in register `0` and `0` in all later registers,
the program that changes register `0` to `n + K + 1` and moves the input to the registers from
`n + K + 1` on: first the words in registers `1, …, K`, and then the others in a loop that keeps its
variables in registers `1`, `2` and `3`. The number `K` must be at least `3` to leave room for these
variables; `RAMCmd.spec_relocate` states the effect. -/
def relocate (K : ℕ) : RAMCmd :=
  seq (seq (set (.dir 0) (.dir 0) [(true, .imm (K + 1))]) (seq (saveWords K)
    (seq (set (.dir 1) (.imm (K + 1)) []) (seq (set (.dir 2) (.dir 0) [(true, .imm K)])
      (set (.dir 3) (.dir 0) [(false, .imm (2 * K + 1))])))))
    (.loop (.dir 3) copyWord)

private theorem loopFree_saveWords (i : ℕ) : (saveWords i).loopFree = true := by
  induction i with
  | zero => rfl
  | succ i ih => simp [saveWords, loopFree, ih]

private theorem size_saveWords (i : ℕ) : (saveWords i).size = 5 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [saveWords, size, ih]; omega

private theorem eval_saveWords {s : ℕ → ℕ} {B K : ℕ} (h₀ : s 0 = B) (hK : K < B) (i : ℕ)
    (hi : i ≤ K) :
    (∀ j ≤ i, (saveWords i).eval s j = B + j) ∧
      (∀ j < i, (saveWords i).eval s (B + j) = s (j + 1)) ∧
      ∀ x, i < x → (x < B ∨ B + i ≤ x) → (saveWords i).eval s x = s x := by
  induction i with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ absurd hj (by omega), fun x _ _ ↦ rfl⟩
    obtain rfl : j = 0 := by omega
    exact h₀
  | succ i ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have hp : (saveWords i).eval s i = B + i := h₁ i le_rfl
    have hw : (saveWords i).eval s (i + 1) = s (i + 1) := h₃ (i + 1) (by omega) (by omega)
    have hval : ∀ x, (saveWords (i + 1)).eval s x =
        if x = i + 1 then B + i + 1 else if x = B + i then s (i + 1) else
          (saveWords i).eval s x := by
      intro x
      simp only [saveWords, eval, dest, res, bump, List.foldl_cons, List.foldl_nil, hp, hw,
        Function.update_apply]
      rw [ite_eq_right (by omega : ¬ i = B + i)]
      simp
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hval]
      split_ifs with h h'
      · omega
      · omega
      · exact h₁ j (by omega)
    · rw [hval, ite_eq_right (by omega)]
      split_ifs with h
      · rw [show j = i by omega]
      · exact h₂ j (by omega)
    · rw [hval, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h₃ x (by omega) (by omega)

/-- **Specification of moving the input.** For at least three variables, `K ≥ 3`, and an input
list `w`, the program `RAMCmd.relocate K`, started with the length of `w` in register `0`, the
entries of `w` in the registers from `1` on and `0` elsewhere, ends within
`14 * w.length + 5 * K + 13` steps. Then register `0` holds `w.length + K + 1`, and from this
register on the registers hold the entries of `w` followed by zeros. -/
theorem spec_relocate {K : ℕ} (hK : 3 ≤ K) (w : List ℕ) :
    Spec (relocate K) (ramInit (w.length :: w)).regs (14 * w.length + 5 * K + 13) fun t ↦
      t 0 = w.length + K + 1 ∧ ∀ i, t (w.length + K + 1 + i) = w.getD i 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = (ramInit (w.length :: w)).regs := ⟨_, rfl⟩
  have hs₀ : s 0 = w.length := by rw [hs]; rfl
  have hsw : ∀ i, s (i + 1) = w.getD i 0 := fun i ↦ by rw [hs]; rfl
  have hsz : ∀ x, w.length < x → s x = 0 := by
    rintro (_ | x) hx
    · omega
    · rw [hsw, List.getD_eq_default _ _ (by omega)]
  rw [← hs]
  generalize hN : w.length = N at *
  let I : (ℕ → ℕ) → Prop := fun t ↦ ∃ i ≤ N - K, t 0 = N + K + 1 ∧ t 1 = K + 1 + i ∧
    t 2 = N + K + 1 + K + i ∧ t 3 = N - K - i ∧ (∀ j < K + i, t (N + K + 1 + j) = s (j + 1)) ∧
      ∀ x, K < x → (x < N + K + 1 ∨ N + K + 1 + K + i ≤ x) → t x = s x
  have hinit : Spec (seq (set (.dir 0) (.dir 0) [(true, .imm (K + 1))]) (seq (saveWords K)
      (seq (set (.dir 1) (.imm (K + 1)) []) (seq (set (.dir 2) (.dir 0) [(true, .imm K)])
        (set (.dir 3) (.dir 0) [(false, .imm (2 * K + 1))]))))) s (5 * K + 11) fun t ↦
      I t ∧ t 3 ≤ N := by
    refine (Spec.of_loopFree (by simp [loopFree, loopFree_saveWords]) ?_).mono
      (by simp [size, size_saveWords]; omega) (fun _ h ↦ h)
    obtain ⟨u, hu⟩ : ∃ u, u = Function.update s 0 (N + K + 1) := ⟨_, rfl⟩
    have hu₀ : u 0 = N + K + 1 := by rw [hu]; simp
    have hux : ∀ x, x ≠ 0 → u x = s x := fun x hx ↦ by rw [hu, Function.update_of_ne hx]
    obtain ⟨h₁, h₂, h₃⟩ := eval_saveWords hu₀ (by omega) K le_rfl
    have hv : ∀ x, eval (seq (set (.dir 0) (.dir 0) [(true, .imm (K + 1))]) (seq (saveWords K)
        (seq (set (.dir 1) (.imm (K + 1)) []) (seq (set (.dir 2) (.dir 0) [(true, .imm K)])
          (set (.dir 3) (.dir 0) [(false, .imm (2 * K + 1))]))))) s x =
        if x = 3 then N + K + 1 - (2 * K + 1) else if x = 2 then N + K + 1 + K else
          if x = 1 then K + 1 else (saveWords K).eval u x := by
      intro x
      have hu' : Function.update s 0 (N + (K + 1)) = u := by rw [hu, add_assoc]
      simp [eval, dest, res, bump, Function.update_apply, hs₀, hu', h₁ 0 (by omega)]
    refine ⟨⟨0, by omega, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun x hx hx' ↦ ?_⟩, ?_⟩
    · rw [hv]; simpa using h₁ 0 (by omega)
    · rw [hv]; simp
    · rw [hv]; simp
    · rw [hv]; simp; omega
    · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        h₂ j (by omega), hux _ (by omega)]
    · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        h₃ x hx (by omega), hux _ (by omega)]
    · rw [hv]; simp; omega
  have hloop : ∀ t, I t ∧ t 3 ≤ N → Spec (.loop (.dir 3) copyWord) t (14 * N + 2) fun t ↦
      t 0 = N + K + 1 ∧ ∀ i, t (N + K + 1 + i) = w.getD i 0 := by
    rintro t ⟨ht, hle⟩
    refine (Spec.loop (b := 11) (fun n t ↦ I t ∧ t 3 = n) ?_ ⟨ht, rfl⟩).mono
      (by have := Nat.mul_le_mul_left 14 hle; omega) ?_
    · rintro _ t ⟨⟨i, hi, h₀, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩ hne
      change t 3 ≠ 0 at hne
      refine Spec.of_loopFree rfl ?_
      have hv : ∀ x, copyWord.eval t x = if x = 3 then t 3 - 1 else if x = 2 then t 2 + 1 else
          if x = 1 then t 1 + 1 else if x = N + K + 1 + K + i then s (K + i + 1) else t x := by
        intro x
        have hw : t (t 1) = s (K + i + 1) := by
          rw [h₁, h₅ _ (by omega) (by omega)]
          congr 1
          omega
        simp [copyWord, eval, dest, res, bump, Function.update_apply, hw, h₂,
          show ∀ c ≤ 3, ¬ c = N + K + 1 + K + i by omega]
      refine ⟨_, ?_, ⟨i + 1, by omega, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun x hx hx' ↦ ?_⟩, rfl⟩
      · rw [hv]; simp; omega
      · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), h₀]
      · rw [hv]; simp; omega
      · rw [hv]; simp; omega
      · rw [hv]; simp; omega
      · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs with h
        · rw [show j = K + i by omega]
        · exact h₄ j (by omega)
      · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact h₅ x hx (by omega)
    · rintro u ⟨_, _, ⟨⟨i, hi, h₀, h₁, h₂, h₃, h₄, h₅⟩, _⟩, hz⟩
      change u 3 = 0 at hz
      refine ⟨h₀, fun j ↦ ?_⟩
      by_cases hj : j < K + i
      · rw [h₄ j hj, hsw]
      · rw [h₅ _ (by omega) (by omega), hsz _ (by omega), List.getD_eq_default _ _ (by omega)]
  exact (hinit.seq hloop).mono (by omega) (fun _ h ↦ h)

end RAMCmd

end Cslib.Decidability
