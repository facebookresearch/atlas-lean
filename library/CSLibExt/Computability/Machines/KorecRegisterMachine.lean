/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Fintype.Card

/-!
# Korec's register machine model and program-size measures

Register machines with natural-number registers and increment and conditional decrement-and-jump
instructions at the labels of a finite label set with one halt label; their size, the number of
registers and of non-halting instructions; their evaluation under Korec's input-output
convention; and strong universality, bundled in `korecRegisterMachines`.

## References

* [I. Korec, *Small universal register machines* (Section 2)][korec1996small]
  (not read; unverified)
* [J. C. Shepherdson and H. E. Sturgis, *Computability of recursive functions*
  (Section 2)][shepherdson1963computability] (not read; unverified)
-/

public section

namespace Cslib.Computability.Machines.KorecRegisterMachine

-- The instruction at a non-halting label, over the registers `Fin m` and the labels `B`:
-- `ADD(r), k` increments `R_r` and jumps to `k`; `SUB(r), k, ℓ` decrements `R_r` and jumps to `k`
-- when `R_r > 0`, and jumps to `ℓ` when `R_r = 0`.
inductive Instr (m : ℕ) (B : Type*) where
  | add (r : Fin m) (k : B)
  | sub (r : Fin m) (k ℓ : B)

-- A register machine `(m, B, i₀, h, P)` with the registers `Fin m` and the labels `B`: the start
-- label `i₀`, the halt label `h`, and the instruction `P j` at each non-halting label `j`.
structure Machine (m : ℕ) (B : Type*) where
  start : B
  halt : B
  prog : {j : B // j ≠ halt} → Instr m B

attribute [nolint docBlame] Instr Machine Machine.start Machine.halt Machine.prog

namespace Machine

variable {m : ℕ} {B : Type*}

-- One step from a configuration, a label and the register contents: none at the halt label, and
-- otherwise the instruction at the label.
def step [DecidableEq B] (M : Machine m B) (c : B × (Fin m → ℕ)) : Option (B × (Fin m → ℕ)) :=
  if h : c.1 = M.halt then none
  else
    match M.prog ⟨c.1, h⟩ with
    | .add r k => some (k, Function.update c.2 r (c.2 r + 1))
    | .sub r k ℓ =>
      if c.2 r = 0 then some (ℓ, c.2) else some (k, Function.update c.2 r (c.2 r - 1))

-- The registers at the start under Korec's input convention: the input `a` in `R₁`, the input `b`
-- in `R₂` and `0` in every other register; an input with no register is dropped.
def initRegs (m a b : ℕ) : Fin m → ℕ :=
  fun r => if r.val = 1 then a else if r.val = 2 then b else 0

-- The output on the inputs `a` and `b`: the content of `R₀` once the run from the start label with
-- the registers `initRegs m a b` reaches the halt label; undefined when the run never halts.
def eval [DecidableEq B] [NeZero m] (M : Machine m B) (a b : ℕ) : Part ℕ :=
  (StateTransition.eval M.step (M.start, initRegs m a b)).map fun c => c.2 0

-- The size `(m, s)`: the number of registers and the number of non-halting labels.
def size [Fintype B] [DecidableEq B] (M : Machine m B) : ℕ × ℕ :=
  (m, Fintype.card {j : B // j ≠ M.halt})

end Machine

-- An effective numbering `φ` of the unary partial computable functions: the universal function
-- `(e, x) ↦ φ_e(x)` is partial computable and every unary partial computable function is a `φ_e`.
def IsEffectiveNumbering (φ : ℕ → ℕ →. ℕ) : Prop :=
  Partrec₂ φ ∧ ∀ f : ℕ →. ℕ, Partrec f → ∃ e, φ e = f

-- Strong universality: for some effective numbering `φ` and some computable code `g`, the machine
-- on the inputs `g(e)` and `x` outputs `φ_e(x)`, and diverges exactly when `φ_e(x)` is undefined.
def Machine.StronglyUniversal {m : ℕ} {B : Type*} [DecidableEq B] [NeZero m] (U : Machine m B) :
    Prop :=
  ∃ (φ : ℕ → ℕ →. ℕ) (g : ℕ → ℕ), IsEffectiveNumbering φ ∧ Computable g ∧
    ∀ e x, U.eval (g e) x = φ e x

attribute [nolint docBlame] Machine.step Machine.initRegs Machine.eval Machine.size
  IsEffectiveNumbering Machine.StronglyUniversal

/-! ### The page's notion -/

/-- **Korec's register machine model and program-size measures.** A register machine
$M = (m, B, i_0, h, P)$ has the registers $R_0, \dots, R_{m-1}$, which hold natural numbers, a
finite set $B$ of labels with a start label $i_0$ and a halt label $h$, and one instruction at each
of the $s$ labels $j \ne h$: $j : (\mathrm{ADD}(r), k)$ increments $R_r$ and jumps to $k$, and
$j : (\mathrm{SUB}(r), k, \ell)$ decrements $R_r$ and jumps to $k$ if $R_r > 0$, and otherwise jumps
to $\ell$ with $R_r = 0$; the machine stops at $h$. For $m \ge 1$ registers and a finite label
set, the first component gives the size $(m, s)$ of a machine. The second gives its output on the
inputs $a$ and $b$: the content of $R_0$ when the run started at $i_0$ with $a$ in $R_1$, $b$ in
$R_2$ and $0$ in every other register reaches $h$, undefined if it never does. The third holds of
a strongly universal machine $U$: for some effective numbering $\varphi$ of the unary partial
computable functions and some computable code $g$, $U$ on the inputs $g(e)$ and $x$ halts with the
output $\varphi_e(x)$ when $\varphi_e(x)$ is defined, and diverges otherwise.

Indexing the registers by $0, \dots, m - 1$ and representing the program as a map on the
non-halting labels is introduced here. Dropping an input that has no register, when $m \le 2$, is
introduced here. Reading an effective numbering as one whose universal function
$(e, x) \mapsto \varphi_e(x)$ is partial computable and which lists every unary partial computable
function is introduced here.

Source: as defined on the repository page [Korec's register machine model and program-size
measures](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/turing-machines/universal-machines/small-universal-turing-and-register-machines/korec-register-machine-model-and-size-measures.md),
which credits [I. Korec, *Small universal register machines* (Section 2)][korec1996small]
(not read; unverified) and [J. C. Shepherdson and H. E. Sturgis, *Computability of recursive
functions* (Section 2)][shepherdson1963computability] (not read; unverified). -/
def korecRegisterMachines (m : ℕ) [NeZero m] (B : Type*) [Fintype B] [DecidableEq B] :
    (Machine m B → ℕ × ℕ) × (Machine m B → ℕ → ℕ → Part ℕ) × (Machine m B → Prop) :=
  (Machine.size, Machine.eval, Machine.StronglyUniversal)

/-! ### Characterisation lemmas -/

/-- **The bundle.** The bundle consists of the size, the evaluation and strong universality.

Source: derived here. -/
theorem korecRegisterMachines_eq (m : ℕ) [NeZero m] (B : Type*) [Fintype B] [DecidableEq B] :
    korecRegisterMachines m B = (Machine.size, Machine.eval, Machine.StronglyUniversal) := by
  unfold korecRegisterMachines; rfl

namespace Machine

variable {m : ℕ} {B : Type*} [DecidableEq B]

/-- **No step at the halt label.** A machine makes no step from the halt label.

Source: derived here. -/
theorem step_halt (M : Machine m B) (R : Fin m → ℕ) : M.step (M.halt, R) = none := by
  simp [step]

/-- **Increment steps.** At a non-halting label carrying $(\mathrm{ADD}(r), k)$, a step increments
$R_r$ and moves to $k$.

Source: derived here. -/
theorem step_add (M : Machine m B) {j : B} (hj : j ≠ M.halt) {r : Fin m} {k : B}
    (hP : M.prog ⟨j, hj⟩ = .add r k) (R : Fin m → ℕ) :
    M.step (j, R) = some (k, Function.update R r (R r + 1)) := by
  unfold step
  rw [dite_eq_right hj]
  simp only [hP]

/-- **Conditional decrement steps.** At a non-halting label carrying $(\mathrm{SUB}(r), k, \ell)$,
a step moves to $\ell$ when $R_r = 0$, and otherwise decrements $R_r$ and moves to $k$.

Source: derived here. -/
theorem step_sub (M : Machine m B) {j : B} (hj : j ≠ M.halt) {r : Fin m} {k ℓ : B}
    (hP : M.prog ⟨j, hj⟩ = .sub r k ℓ) (R : Fin m → ℕ) :
    M.step (j, R) =
      if R r = 0 then some (ℓ, R) else some (k, Function.update R r (R r - 1)) := by
  unfold step
  rw [dite_eq_right hj]
  simp only [hP]

/-- **Korec's input convention.** At the start, $R_1$ holds the first input, $R_2$ the second and
every other register $0$.

Source: derived here. -/
theorem initRegs_apply (m a b : ℕ) (r : Fin m) :
    initRegs m a b r = if r.val = 1 then a else if r.val = 2 then b else 0 := by
  unfold initRegs; rfl

/-- **Outputs.** A machine outputs $y$ on the inputs $a$ and $b$ exactly when its run from the start
label with Korec's input registers reaches the halt label with $y$ in $R_0$.

Source: derived here. -/
theorem mem_eval_iff [NeZero m] (M : Machine m B) (a b y : ℕ) :
    y ∈ M.eval a b ↔ ∃ R : Fin m → ℕ,
      StateTransition.Reaches M.step (M.start, initRegs m a b) (M.halt, R) ∧ R 0 = y := by
  unfold eval
  simp only [Part.mem_map_iff, StateTransition.mem_eval]
  constructor
  · rintro ⟨⟨j, R⟩, ⟨hreach, hnone⟩, rfl⟩
    by_cases hj : j = M.halt
    · subst hj
      exact ⟨R, hreach, rfl⟩
    · exfalso
      unfold step at hnone
      rw [dite_eq_right hj] at hnone
      split at hnone
      · simp at hnone
      · split_ifs at hnone
  · rintro ⟨R, hreach, rfl⟩
    exact ⟨(M.halt, R), ⟨hreach, step_halt M R⟩, rfl⟩

/-- **Size.** The size of a machine is its number of registers and its number of non-halting
labels.

Source: derived here. -/
theorem size_eq [Fintype B] (M : Machine m B) :
    M.size = (m, Fintype.card {j : B // j ≠ M.halt}) := by
  unfold size; rfl

/-- **Strong universality.** A machine is strongly universal exactly when, for some effective
numbering and some computable code, it computes each numbered function from its code under
Korec's input convention.

Source: derived here. -/
theorem stronglyUniversal_iff [NeZero m] (U : Machine m B) :
    U.StronglyUniversal ↔ ∃ (φ : ℕ → ℕ →. ℕ) (g : ℕ → ℕ), IsEffectiveNumbering φ ∧ Computable g ∧
      ∀ e x, U.eval (g e) x = φ e x := by
  unfold StronglyUniversal; exact Iff.rfl

end Machine

/-- **Effective numberings.** A numbering is effective exactly when its universal function is
partial computable and it lists every unary partial computable function.

Source: derived here. -/
theorem isEffectiveNumbering_iff (φ : ℕ → ℕ →. ℕ) :
    IsEffectiveNumbering φ ↔ Partrec₂ φ ∧ ∀ f : ℕ →. ℕ, Partrec f → ∃ e, φ e = f := by
  unfold IsEffectiveNumbering; exact Iff.rfl

end Cslib.Computability.Machines.KorecRegisterMachine
