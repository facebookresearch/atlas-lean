/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Soundness

@[expose] public section

/-!
# Client tests for closure-analysis constraints and their soundness

On the higher-order example of *Static Program Analysis* §9.1, the constraints are the 49 that
the book lists once its conjunctions are split, the book's table is a solution, and the least
solution predicts `λn` for `s` and `λt` for the whole program. Soundness is checked on states of
the machine's run of that program. Three controls follow: a program whose least solution predicts
an abstraction that its run never returns (the analysis is an over-approximation), a program with
a repeated label for which the conclusion at an application site fails (well-labelledness cannot
be dropped there), and a program with a repeated binder for which soundness still holds (unique
binders are not needed). The type of every public declaration is pinned.
-/

namespace Cslib.Languages.LambdaCalculus.ZeroCFA.ConstraintsTests

open Cslib.Languages.LambdaCalculus.ZeroCFA

universe u v

/-! ### Signatures -/

example {T : Type u} {X : Type v} (σ : X → Set T) (t : T) (x : X) :
    (Constraint.mem t x).Holds σ = (t ∈ σ x) :=
  rfl

example {T : Type u} {X : Type v} (σ : X → Set T) (t : T) (x y z : X) :
    (Constraint.cond t x y z).Holds σ = (t ∈ σ x → σ y ⊆ σ z) :=
  rfl

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) (σ : X → Set T) :
    IsSolution cs σ = ∀ c ∈ cs, c.Holds σ :=
  rfl

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) (σ : X → Set T) (x : X) :
    forced cs σ x = {t | Constraint.mem t x ∈ cs} ∪
      {t | ∃ t' x' y, Constraint.cond t' x' y x ∈ cs ∧ t' ∈ σ x' ∧ t ∈ σ y} :=
  rfl

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) : Monotone (forced cs) :=
  monotone_forced cs

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) (σ : X → Set T) :
    consequence cs σ = forced cs σ :=
  rfl

example {T : Type u} {X : Type v} {cs : List (Constraint T X)} {σ : X → Set T} :
    IsSolution cs σ ↔ consequence cs σ ≤ σ :=
  isSolution_iff_consequence_le

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) :
    leastSolution cs = (consequence cs).lfp :=
  rfl

example {T : Type u} {X : Type v} (cs : List (Constraint T X)) :
    IsSolution cs (leastSolution cs) :=
  isSolution_leastSolution cs

example {T : Type u} {X : Type v} {cs : List (Constraint T X)} {σ : X → Set T}
    (h : IsSolution cs σ) : leastSolution cs ≤ σ :=
  leastSolution_le h

example {Var : Type u} {Lab : Type v} (x : Var) (b : Tm Var Lab) (l : Lab) (e₁ e₂ : Tm Var Lab) :
    (Tm.var x l).tok = .var x ∧ (Tm.lam x b l).tok = .node l ∧ (Tm.app e₁ e₂ l).tok = .node l :=
  ⟨rfl, rfl, rfl⟩

example {Var : Type u} {Lab : Type v} {P : Tm Var Lab} {c : Constraint Lab (Tok Var Lab)} :
    c ∈ constraints P ↔
      (∃ x b l, Tm.lam x b l ∈ P.subterms ∧ c = .mem l (.node l)) ∨
        ∃ e₁ e₂ l x b l', Tm.app e₁ e₂ l ∈ P.subterms ∧ Tm.lam x b l' ∈ P.subterms ∧
          (c = .cond l' e₁.tok e₂.tok (.var x) ∨ c = .cond l' e₁.tok b.tok (.node l)) :=
  mem_constraints_iff

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} (hP : P.WellLabelled) (hσ : IsSolution (constraints P) σ)
    {c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab} {env : Env Var Lab} {k : Kont Var Lab}
    (h : Reachable P (.ret c (.ar l arg env k))) (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ σ fn.tok :=
  h.operator_label_mem hP hσ happ

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} (hP : P.WellLabelled) (hσ : IsSolution (constraints P) σ)
    {v c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab} {k : Kont Var Lab}
    (h : Reachable P (.ret v (.fn l c k))) (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ σ fn.tok ∧ v.term.label ∈ σ arg.tok :=
  h.call_label_mem hP hσ happ

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ) {v : Clos Var Lab}
    (h : Reachable P (.ret v .mt)) : v.term.label ∈ σ P.tok :=
  h.result_label_mem hσ

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab}
    {σ : Tok Var Lab → Set Lab} (hσ : IsSolution (constraints P) σ) {e : Tm Var Lab}
    {env : Env Var Lab} {k : Kont Var Lab} {x : Var} {c : Clos Var Lab}
    (h : Reachable P (.ev e env k)) (hx : Env.lookup env x = some c) :
    c.term.label ∈ σ (.var x) :=
  h.lookup_label_mem hσ hx

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab} (hP : P.WellLabelled)
    {c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab} {env : Env Var Lab} {k : Kont Var Lab}
    (h : Reachable P (.ret c (.ar l arg env k))) (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ leastSolution (constraints P) fn.tok :=
  h.operator_label_mem_leastSolution hP happ

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab} (hP : P.WellLabelled)
    {v c : Clos Var Lab} {l : Lab} {fn arg : Tm Var Lab} {k : Kont Var Lab}
    (h : Reachable P (.ret v (.fn l c k))) (happ : Tm.app fn arg l ∈ P.subterms) :
    c.term.label ∈ leastSolution (constraints P) fn.tok ∧
      v.term.label ∈ leastSolution (constraints P) arg.tok :=
  h.call_label_mem_leastSolution hP happ

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab} {v : Clos Var Lab}
    (h : Reachable P (.ret v .mt)) : v.term.label ∈ leastSolution (constraints P) P.tok :=
  h.result_label_mem_leastSolution

example {Var : Type u} {Lab : Type v} [DecidableEq Var] {P : Tm Var Lab} {e : Tm Var Lab}
    {env : Env Var Lab} {k : Kont Var Lab} {x : Var} {c : Clos Var Lab}
    (h : Reachable P (.ev e env k)) (hx : Env.lookup env x = some c) :
    c.term.label ∈ leastSolution (constraints P) (.var x) :=
  h.lookup_label_mem_leastSolution hx

/-! ### Helpers -/

/-- Names used by the examples. -/
inductive Nm where
  | s | z | n | t | e | r | p | x | i | u | q | w | a | b | c
  deriving DecidableEq

/-- `run n s` takes `n` transitions from `s`, or is `none` when the machine stops earlier. -/
def run {Var : Type u} {Lab : Type v} [DecidableEq Var] :
    ℕ → State Var Lab → Option (State Var Lab)
  | 0, s => some s
  | n + 1, s => (step s).bind (run n)

/-- A run computed by `run` is a run of the machine. -/
theorem steps_of_run {Var : Type u} {Lab : Type v} [DecidableEq Var] :
    ∀ (n : ℕ) {s s' : State Var Lab}, run n s = some s' → Steps s s'
  | 0, s, s', h => by
    simp only [run, Option.some.injEq] at h
    exact h ▸ Relation.ReflTransGen.refl
  | n + 1, s, s', h => by
    cases hs : step s with
    | none => simp [run, hs] at h
    | some t =>
      simp [run, hs] at h
      exact Relation.ReflTransGen.head (step_eq_some_iff.1 hs) (steps_of_run n h)

/-- A list-valued assignment, read as an assignment of sets. -/
def asSets (τ : Tok Nm ℕ → List ℕ) : Tok Nm ℕ → Set ℕ :=
  fun w => {l | l ∈ τ w}

/-- Whether the list-valued assignment `τ` satisfies a constraint. -/
def holdsB (τ : Tok Nm ℕ → List ℕ) : Constraint ℕ (Tok Nm ℕ) → Bool
  | .mem t x => decide (t ∈ τ x)
  | .cond t x y z => decide (t ∈ τ x → ∀ l ∈ τ y, l ∈ τ z)

/-- A list-valued assignment that satisfies every constraint of `cs` solves `cs`. -/
theorem isSolution_of_check (τ : Tok Nm ℕ → List ℕ) (cs : List (Constraint ℕ (Tok Nm ℕ)))
    (h : ∀ c ∈ cs, holdsB τ c = true) : IsSolution cs (asSets τ) := by
  intro c hc
  have hb := h c hc
  cases c with
  | mem t x => exact of_decide_eq_true (p := t ∈ τ x) hb
  | cond t x y z =>
    exact fun htx l hl => of_decide_eq_true (p := t ∈ τ x → ∀ l ∈ τ y, l ∈ τ z) hb htx l hl

/-! ### The higher-order example -/

/-- `λs.λz.s z`, with labels `3` to `7`. -/
def lamS : Tm Nm ℕ := .lam .s (.lam .z (.app (.var .s 6) (.var .z 7) 5) 4) 3

/-- `λn.λt.λe.e`, with labels `8` to `11`. -/
def lamN : Tm Nm ℕ := .lam .n (.lam .t (.lam .e (.var .e 11) 10) 9) 8

/-- `λr.λp.r`, with labels `12` to `14`. -/
def lamR : Tm Nm ℕ := .lam .r (.lam .p (.var .r 14) 13) 12

/-- The program `(λs.λz.s z) (λn.λt.λe.e) (λr.λp.r)` of *Static Program Analysis* §9.1, labelled
`1` to `14` in preorder. -/
def spa : Tm Nm ℕ := .app (.app lamS lamN 2) lamR 1

/-- The closure of `λn.λt.λe.e` in the empty environment. -/
def closN : Clos Nm ℕ := .mk .n (.lam .t (.lam .e (.var .e 11) 10) 9) 8 []

/-- The closure of `λr.λp.r` in the empty environment. -/
def closR : Clos Nm ℕ := .mk .r (.lam .p (.var .r 14) 13) 12 []

/-- The environment in which the body `s z` runs. -/
def envSZ : Env Nm ℕ := [(.z, closR), (.s, closN)]

/-- The value of the program: the closure of `λt.λe.e` with `n` bound to `closR`. -/
def spaValue : Clos Nm ℕ := .mk .t (.lam .e (.var .e 11) 10) 9 [(.n, closR)]

/-- The least solution of *Static Program Analysis* §9.1, with abstractions named by their labels:
`[[s]] = {λn}`, `[[z]] = [[n]] = {λr}`, `[[s z]] = {λt}`, the application of `λs` to `λn` is
`{λz}`, the program is `{λt}`, every abstraction is itself, and every other variable is empty. -/
def spaTable : Tok Nm ℕ → List ℕ
  | .var .s => [8]
  | .var .z => [12]
  | .var .n => [12]
  | .node 1 => [9]
  | .node 2 => [4]
  | .node 3 => [3]
  | .node 4 => [4]
  | .node 5 => [9]
  | .node 8 => [8]
  | .node 9 => [9]
  | .node 10 => [10]
  | .node 12 => [12]
  | .node 13 => [13]
  | _ => []

/-! ### T1: the constraints of the example -/

/-- Seven memberships and, for each of the three applications and seven abstractions, two
conditional inclusions. -/
example : (constraints spa).length = 49 := by
  decide

/-- The constraints that the book lists for `λs` at the application of `λs` to `λn`, and the
membership of `λt`; an application contributes no membership. -/
example : Constraint.cond 3 (.node 3) (.node 8) (.var .s) ∈ constraints spa ∧
    Constraint.cond 3 (.node 3) (.node 4) (.node 2) ∈ constraints spa ∧
    Constraint.mem 9 (.node 9) ∈ constraints spa ∧
    Constraint.mem 2 (.node 2) ∉ constraints spa := by
  decide

/-! ### T2: the least solution of the example -/

/-- The book's table solves the constraints. -/
theorem spaTable_isSolution : IsSolution (constraints spa) (asSets spaTable) :=
  isSolution_of_check spaTable _ (by decide)

/-- The least solution predicts exactly `λn` for `s` and exactly `λt` for the whole program: the
upper bounds come from the book's table, and the lower bounds from the constraints. -/
example : leastSolution (constraints spa) (.var .s) = {8} ∧
    leastSolution (constraints spa) (.node 1) = {9} := by
  have hsol := isSolution_leastSolution (constraints spa)
  have hle := leastSolution_le spaTable_isSolution
  have h3 : 3 ∈ leastSolution (constraints spa) (.node 3) := hsol (.mem 3 (.node 3)) (by decide)
  have h4 : 4 ∈ leastSolution (constraints spa) (.node 4) := hsol (.mem 4 (.node 4)) (by decide)
  have h8 : 8 ∈ leastSolution (constraints spa) (.node 8) := hsol (.mem 8 (.node 8)) (by decide)
  have h9 : 9 ∈ leastSolution (constraints spa) (.node 9) := hsol (.mem 9 (.node 9)) (by decide)
  have hs : 8 ∈ leastSolution (constraints spa) (.var .s) :=
    hsol (.cond 3 (.node 3) (.node 8) (.var .s)) (by decide) h3 h8
  have h2 : 4 ∈ leastSolution (constraints spa) (.node 2) :=
    hsol (.cond 3 (.node 3) (.node 4) (.node 2)) (by decide) h3 h4
  have h5 : 9 ∈ leastSolution (constraints spa) (.node 5) :=
    hsol (.cond 8 (.var .s) (.node 9) (.node 5)) (by decide) hs h9
  have h1 : 9 ∈ leastSolution (constraints spa) (.node 1) :=
    hsol (.cond 4 (.node 2) (.node 5) (.node 1)) (by decide) h2 h5
  refine ⟨Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun l hl => ?_⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨h1, fun l hl => ?_⟩⟩
  · simpa [spaTable, asSets] using hle (.var .s) hl
  · simpa [spaTable, asSets] using hle (.node 1) hl

/-! ### T3: soundness on the run of the example -/

/-- The run returns the value of the program after 16 transitions. -/
theorem reachable_spaValue : Reachable spa (.ret spaValue .mt) :=
  steps_of_run 16 rfl

/-- The program is well labelled, and `s z` is one of its applications. -/
theorem spa_wellLabelled : spa.WellLabelled := by
  unfold Tm.WellLabelled
  decide

/-- The value of the program is predicted for the whole program. -/
example : 9 ∈ leastSolution (constraints spa) (.node 1) :=
  reachable_spaValue.result_label_mem_leastSolution

/-- After 12 transitions the operator of `s z`, labelled `5`, returns `closN`. -/
theorem reachable_operator : Reachable spa (.ret closN (.ar 5 (.var .z 7) envSZ .mt)) :=
  steps_of_run 12 rfl

/-- After 14 transitions the argument `closR` of `s z` is returned to the call of `closN`. -/
theorem reachable_call : Reachable spa (.ret closR (.fn 5 closN .mt)) :=
  steps_of_run 14 rfl

/-- At the application `s z`, labelled `5`, the operator returns `closN`, which is predicted
for `s`. -/
example : 8 ∈ leastSolution (constraints spa) (.var .s) :=
  reachable_operator.operator_label_mem_leastSolution spa_wellLabelled (fn := .var .s 6)
    (by decide)

/-- At the call `s z`, the called closure `closN` is predicted for `s` and the argument `closR`
for `z`. -/
example : 8 ∈ leastSolution (constraints spa) (.var .s) ∧
    12 ∈ leastSolution (constraints spa) (.var .z) :=
  reachable_call.call_label_mem_leastSolution spa_wellLabelled (fn := .var .s 6)
    (arg := .var .z 7) (by decide)

/-- In the state that evaluates `s z`, the bindings of `s` and `z` are predicted. -/
example : 8 ∈ leastSolution (constraints spa) (.var .s) ∧
    12 ∈ leastSolution (constraints spa) (.var .z) :=
  have h : Reachable spa (.ev (.app (.var .s 6) (.var .z 7) 5) envSZ .mt) := steps_of_run 10 rfl
  ⟨h.lookup_label_mem_leastSolution (x := .s) rfl, h.lookup_label_mem_leastSolution (x := .z) rfl⟩

/-! ### T4: the analysis over-approximates -/

/-- `λx.x`, labelled `13` and `14`. -/
def idT : Tm Nm ℕ := .lam .x (.var .x 14) 13

/-- `λq.q`, standing for `b`, labelled `7` and `8`. -/
def bT : Tm Nm ℕ := .lam .q (.var .q 8) 7

/-- `λw.w`, standing for `a`, labelled `11` and `12`. -/
def aT : Tm Nm ℕ := .lam .w (.var .w 12) 11

/-- `(λi. (λu. i b) (i a)) (λx. x)`, labelled `1` to `14` in preorder. -/
def p4 : Tm Nm ℕ :=
  .app (.lam .i (.app (.lam .u (.app (.var .i 6) bT 5) 4) (.app (.var .i 10) aT 9) 3) 2) idT 1

/-- The closure of `λx.x` in the empty environment. -/
def closId : Clos Nm ℕ := .mk .x (.var .x 14) 13 []

/-- The closure of `a`, built while `i` is bound to `closId`. -/
def closA : Clos Nm ℕ := .mk .w (.var .w 12) 11 [(.i, closId)]

/-- The closure of `b`, built in the body of `λu`. -/
def closB : Clos Nm ℕ := .mk .q (.var .q 8) 7 [(.u, closA), (.i, closId)]

/-- The run returns `b`'s closure, labelled `7`, and stops there. -/
example : Reachable p4 (.ret closB .mt) ∧ step (.ret closB .mt) = none ∧ closB.term.label = 7 :=
  ⟨steps_of_run 21 rfl, rfl, rfl⟩

/-- The least solution also predicts `a`, labelled `11`, for the whole program: `λx.x` is called
on both `a` and `b`, so both flow to `x` and back out of both calls. -/
example : 11 ∈ leastSolution (constraints p4) p4.tok := by
  have hsol := isSolution_leastSolution (constraints p4)
  have h2 : 2 ∈ leastSolution (constraints p4) (.node 2) := hsol (.mem 2 (.node 2)) (by decide)
  have h4 : 4 ∈ leastSolution (constraints p4) (.node 4) := hsol (.mem 4 (.node 4)) (by decide)
  have h11 : 11 ∈ leastSolution (constraints p4) (.node 11) :=
    hsol (.mem 11 (.node 11)) (by decide)
  have h13 : 13 ∈ leastSolution (constraints p4) (.node 13) :=
    hsol (.mem 13 (.node 13)) (by decide)
  have hi : 13 ∈ leastSolution (constraints p4) (.var .i) :=
    hsol (.cond 2 (.node 2) (.node 13) (.var .i)) (by decide) h2 h13
  have hx : 11 ∈ leastSolution (constraints p4) (.var .x) :=
    hsol (.cond 13 (.var .i) (.node 11) (.var .x)) (by decide) hi h11
  have h5 : 11 ∈ leastSolution (constraints p4) (.node 5) :=
    hsol (.cond 13 (.var .i) (.var .x) (.node 5)) (by decide) hi hx
  have h3 : 11 ∈ leastSolution (constraints p4) (.node 3) :=
    hsol (.cond 4 (.node 4) (.node 5) (.node 3)) (by decide) h4 h5
  exact hsol (.cond 2 (.node 2) (.node 3) (.node 1)) (by decide) h2 h3

/-! ### T5: well-labelledness cannot be dropped at application sites -/

/-- `λa.a`, labelled `30` and `31`. -/
def lamA : Tm Nm ℕ := .lam .a (.var .a 31) 30

/-- `λc.c`, labelled `50` and `51`. -/
def lamA' : Tm Nm ℕ := .lam .c (.var .c 51) 50

/-- `λb.b`, labelled `40` and `41`. -/
def lamB : Tm Nm ℕ := .lam .b (.var .b 41) 40

/-- `(λa.a) (λb.b)` applied to `(λc.c) (λb.b)`, where both inner applications carry the label
`10`. -/
def p5 : Tm Nm ℕ := .app (.app lamA lamB 10) (.app lamA' lamB 10) 20

/-- The closure of `λa.a` in the empty environment. -/
def closA5 : Clos Nm ℕ := .mk .a (.var .a 31) 30 []

/-- A solution of the constraints of `p5` that predicts only `λc` for `λc`. -/
def tau5 : Tok Nm ℕ → List ℕ
  | .node 50 => [50]
  | _ => [30, 40, 50]

/-- After three transitions the machine returns `closA5` to the argument frame labelled `10`, and
`(λc.c) (λb.b)` is an application of `p5` with that label and that argument, but the least
solution does not predict `λa` for its operator `λc.c`; `p5` is not well labelled. -/
example : Reachable p5 (.ret closA5 (.ar 10 lamB [] (.ar 20 (.app lamA' lamB 10) [] .mt))) ∧
    Tm.app lamA' lamB 10 ∈ p5.subterms ∧
    closA5.term.label ∉ leastSolution (constraints p5) lamA'.tok ∧ ¬ p5.WellLabelled := by
  refine ⟨steps_of_run 3 rfl, by decide, fun h => ?_, by unfold Tm.WellLabelled; decide⟩
  have hle := leastSolution_le (isSolution_of_check tau5 (constraints p5) (by decide))
  exact absurd (show (30 : ℕ) ∈ tau5 (.node 50) from hle (.node 50) h) (by decide)

/-! ### T6: unique binders are not needed -/

/-- `(λx.λx.x) (λp.p) (λq.q)`, labelled `1` to `9` in preorder; both abstractions of the operator
bind `x`. -/
def p6 : Tm Nm ℕ :=
  .app (.app (.lam .x (.lam .x (.var .x 5) 4) 3) (.lam .p (.var .p 7) 6) 2)
    (.lam .q (.var .q 9) 8) 1

/-- The closure of `λq.q` in the empty environment. -/
def closQ : Clos Nm ℕ := .mk .q (.var .q 9) 8 []

/-- The newest binding of `x` wins, so the run returns `λq.q`, which the least solution predicts
for the whole program; the program is well labelled but its binders are not unique. -/
example : 8 ∈ leastSolution (constraints p6) p6.tok ∧ p6.WellLabelled ∧ ¬ p6.UniqueBinders :=
  have h : Reachable p6 (.ret closQ .mt) := steps_of_run 11 rfl
  ⟨h.result_label_mem_leastSolution, by unfold Tm.WellLabelled; decide,
    by unfold Tm.UniqueBinders; decide⟩

/-- The variable of `x` is shared by both binders, so it holds both `λp` and `λq`. -/
example : 6 ∈ leastSolution (constraints p6) (.var .x) ∧
    8 ∈ leastSolution (constraints p6) (.var .x) := by
  have hsol := isSolution_leastSolution (constraints p6)
  have h3 : 3 ∈ leastSolution (constraints p6) (.node 3) := hsol (.mem 3 (.node 3)) (by decide)
  have h4 : 4 ∈ leastSolution (constraints p6) (.node 4) := hsol (.mem 4 (.node 4)) (by decide)
  have h6 : 6 ∈ leastSolution (constraints p6) (.node 6) := hsol (.mem 6 (.node 6)) (by decide)
  have h8 : 8 ∈ leastSolution (constraints p6) (.node 8) := hsol (.mem 8 (.node 8)) (by decide)
  have h2 : 4 ∈ leastSolution (constraints p6) (.node 2) :=
    hsol (.cond 3 (.node 3) (.node 4) (.node 2)) (by decide) h3 h4
  exact ⟨hsol (.cond 3 (.node 3) (.node 6) (.var .x)) (by decide) h3 h6,
    hsol (.cond 4 (.node 2) (.node 8) (.var .x)) (by decide) h2 h8⟩

end Cslib.Languages.LambdaCalculus.ZeroCFA.ConstraintsTests
