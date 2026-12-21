/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Non-speculative execution of μASM

`Program.lts` labels each step with at most one observation. `Program.runs` retains the two
endpoints but drops silent labels from the trace. The trace function requires termination
from every initial configuration; neither the syntax nor the step relation presupposes it.

## References

* [M. Guarnieri, B. Köpf, J. F. Morales, J. Reineke and A. Sánchez, *SPECTECTOR: Principled
  Detection of Speculative Information Flows* (IEEE S&P 2020, §III, Figures 4–5 and Appendix A,
  Figure 9)][guarnieri2020spectector].
-/

@[expose] public section

namespace Cslib.Security.MuASM

/-- A μASM value is a natural number or `⊥`, represented by `none`.

Source: [Guarnieri et al., *SPECTECTOR* (§III-A, Figure 4)][guarnieri2020spectector]. -/
abbrev Value := Option ℕ

/-- The registers consist of the program counter and ordinary registers indexed by `R`.

Source: [Guarnieri et al., *SPECTECTOR* (§III-A)][guarnieri2020spectector]. -/
inductive Reg (R : Type*) where
  | pc
  | data (x : R)

/-- Expressions have value and register leaves. Unary and binary operators are represented by
their actions on values, without fixing a particular instruction set's arithmetic.

Source: [Guarnieri et al., *SPECTECTOR* (§III-A, Figure 4;
Appendix A, Figure 9)][guarnieri2020spectector]. -/
inductive Expr (R : Type*) where
  | lit (v : Value)
  | reg (x : Reg R)
  | unary (op : Value → Value) (e : Expr R)
  | binary (op : Value → Value → Value) (e₁ e₂ : Expr R)

variable {R : Type*}

/-- Evaluate in a register assignment by looking up registers, preserving literals and applying
operators to the values of their arguments.

Source: [Guarnieri et al., *SPECTECTOR* (Appendix A, Figure 9)][guarnieri2020spectector]. -/
def Expr.eval (a : Reg R → Value) : Expr R → Value
  | .lit v => v
  | .reg x => a x
  | .unary op e => op (e.eval a)
  | .binary op e₁ e₂ => op (e₁.eval a) (e₂.eval a)

/-- The eight μASM instructions. In `condAssign x guard rhs`, zero enables the write. A branch
has a fixed target value, possibly `⊥`, whereas a jump computes its target.

Source: [Guarnieri et al., *SPECTECTOR* (§III-A, Figure 4 and Example 1;
§III-B, Figure 5)][guarnieri2020spectector]. -/
inductive Instr (R : Type*) where
  | skip
  | assign (x : Reg R) (rhs : Expr R)
  | condAssign (x : Reg R) (guard rhs : Expr R)
  | load (x : Reg R) (addr : Expr R)
  | store (x : Reg R) (addr : Expr R)
  | beqz (x : Reg R) (target : Value)
  | jmp (target : Expr R)
  | spbarr

/-- A finite set of distinctly labelled instructions, represented by its lookup function.
`none` means the natural label is absent. Label zero must occur and a branch at `n` may
not target `n + 1`.

Source: [Guarnieri et al., *SPECTECTOR* (§III-A, Figure 4)][guarnieri2020spectector]. -/
structure Program (R : Type*) where
  lookup : ℕ → Option (Instr R)
  finite : {n | lookup n ≠ none}.Finite
  entry : lookup 0 ≠ none
  branch : ∀ n x, lookup n ≠ some (.beqz x (some (n + 1)))

/-- A memory on natural addresses and a register assignment. Memory cells may hold `⊥`;
among registers only `pc` can do so, hence the separate fields for the assignment.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, configurations)][guarnieri2020spectector]. -/
structure Config (R : Type*) where
  mem : ℕ → Value
  regs : R → ℕ
  pc : Value

/-- The register assignment of a configuration, including the program counter.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, configurations)][guarnieri2020spectector]. -/
def Config.read (σ : Config R) : Reg R → Value
  | .pc => σ.pc
  | .data x => some (σ.regs x)

/-- An initial configuration has program counter zero.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, configurations)][guarnieri2020spectector]. -/
def Config.Initial (σ : Config R) : Prop := σ.pc = some 0

/-- A final configuration has program counter `⊥`.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, configurations)][guarnieri2020spectector]. -/
def Config.Final (σ : Config R) : Prop := σ.pc = none

/-- An observation records a read address, a write address or a control transfer's target.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, observations)][guarnieri2020spectector]. -/
inductive Observation where
  | load (addr : ℕ)
  | store (addr : ℕ)
  | pc (target : Value)

namespace Program

open scoped Classical in
/-- One non-speculative step, returning `none` if no rule applies. A successful step returns
an optional observation (`none` for silence) and the next configuration. All reads use the
old state. At a natural counter, a missing label silently sets `pc` to `⊥`. Otherwise:

* `skip` and `spbarr` just advance the counter by one.
* Assignment, conditional assignment and load require an ordinary destination, even when
  the guard fails. They advance by one and write the expression value, the expression value
  only on a zero guard, or the addressed cell, respectively. Only load reveals its address.
* Store writes the source register to memory, reveals the address and advances by one.
* Branch selects its target on zero and the next label otherwise. Jump selects its expression
  value. Both set and reveal the selected counter, including `⊥`.

The configuration domains rule out steps that would index memory at `⊥` or write `⊥` into
an ordinary register. At a final configuration there is no natural label to look up.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, Figure 5;
Appendix A, Figure 9)][guarnieri2020spectector]. -/
noncomputable def step? (p : Program R) (σ : Config R) : Option (Option Observation × Config R) :=
  match σ.pc with
  | none => none
  | some n =>
    let next := { σ with pc := some (n + 1) }
    let write (x : R) (v : Value) (o : Option Observation) :=
      match v with
      | none => none
      | some k => some (o, { next with regs := Function.update σ.regs x k })
    let eval := Expr.eval σ.read
    match p.lookup n with
    | none => some (none, { σ with pc := none })
    | some .skip | some .spbarr => some (none, next)
    | some (.assign .pc _) | some (.condAssign .pc _ _) | some (.load .pc _) => none
    | some (.assign (.data x) e) => write x (eval e) none
    | some (.condAssign (.data x) guard e) =>
      if eval guard = some 0 then write x (eval e) none else some (none, next)
    | some (.load (.data x) e) =>
      match eval e with
      | none => none
      | some i => write x (σ.mem i) (some (.load i))
    | some (.store x e) =>
      match eval e with
      | none => none
      | some i => some (some (.store i), { next with mem := Function.update σ.mem i (σ.read x) })
    | some (.beqz x target) =>
      let dst := if σ.read x = some 0 then target else next.pc
      some (some (.pc dst), { σ with pc := dst })
    | some (.jmp e) => some (some (.pc (eval e)), { σ with pc := eval e })

/-- The non-speculative evaluation relation `p.lts.Tr σ o σ'` holds exactly when `step?`
returns the label `o` and successor `σ'`.

Source: [Guarnieri et al., *SPECTECTOR* (Appendix A, Figure 9)][guarnieri2020spectector]. -/
def lts (p : Program R) : LTS (Config R) (Option Observation) where
  Tr σ o σ' := p.step? σ = some (o, σ')

/-- A run is an initial state, a trace and a final state connected by finitely many steps.
The trace contains the non-silent labels in execution order.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, runs and traces)][guarnieri2020spectector]. -/
def runs (p : Program R) : Set (Config R × List Observation × Config R) :=
  {r | r.1.Initial ∧ r.2.2.Final ∧ ∃ labels, p.lts.MTr r.1 labels r.2.2 ∧
    labels.filterMap id = r.2.1}

/-- Termination means that every initial configuration admits a run to a final configuration.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, runs and traces)][guarnieri2020spectector]. -/
def Terminates (p : Program R) : Prop :=
  ∀ σ : Config R, σ.Initial → ∃ τ σ', (σ, τ, σ') ∈ p.runs

/-- The observation trace of a terminating program from an initial configuration.

Source: [Guarnieri et al., *SPECTECTOR* (§III-B, runs and traces)][guarnieri2020spectector]. -/
noncomputable def trace (p : Program R) (h : p.Terminates) (σ : Config R) (hi : σ.Initial) :
    List Observation := (h σ hi).choose

private theorem final_terminal (p : Program R) {σ : Config R} (hf : σ.Final) :
    p.lts.IsTerminal σ := by
  intro o σ'
  simp [lts, step?, show σ.pc = none from hf]

private theorem final_labels_unique {p : Program R} {σ s t : Config R}
    {as bs : List (Option Observation)} (ha : p.lts.MTr σ as s) (hs : s.Final)
    (hb : p.lts.MTr σ bs t) (ht : t.Final) : as = bs := by
  induction ha generalizing bs with
  | refl =>
    cases hb with
    | refl => rfl
    | stepL h _ => exact (final_terminal p hs _ _ h).elim
  | stepL h _ ih =>
    cases hb with
    | refl => exact (final_terminal p ht _ _ h).elim
    | stepL k rest =>
      unfold lts at h k
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Eq.trans (Eq.symm h) k))
      exact congrArg (_ :: ·) (ih hs rest)

/-- For a terminating program and an initial configuration, a list equals the selected trace
exactly when it occurs in a run from that configuration. Uniqueness is derived here from
deterministic steps and the absence of steps from final configurations. -/
theorem trace_eq_iff (p : Program R) (h : p.Terminates) (σ : Config R) (hi : σ.Initial)
    (τ : List Observation) : p.trace h σ hi = τ ↔ ∃ σ', (σ, τ, σ') ∈ p.runs := by
  have chosen : ∃ s, (σ, p.trace h σ hi, s) ∈ p.runs := (h σ hi).choose_spec
  constructor
  · rintro rfl
    exact chosen
  · obtain ⟨s, _, hs, as, ha, ea⟩ := chosen
    rintro ⟨t, _, ht, bs, hb, eb⟩
    exact ea.symm.trans ((congrArg (List.filterMap id) (final_labels_unique ha hs hb ht)).trans eb)

end Program

end Cslib.Security.MuASM
