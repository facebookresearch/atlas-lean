/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Dynamic information-flow monitoring with no sensitive upgrades

Universal labelling for the reference lambda calculus of Austin and Flanagan,
*Efficient purely-dynamic information flow analysis*, PLAS 2009, pp. 113–124:
Section 2, Figure 1; Section 3, Figure 2; and Section 3.1.

Variables and addresses are natural numbers; constants are parametrized by `C`.
Partial maps retain domains, and closures retain their captured environments.
The error outcome records a failed no-sensitive-upgrade check; ill-formed operations
without an applicable rule are stuck. No termination or noninterference claim is made.
The recursive value relation `ValueEquiv` is H-equivalence of values, distinct from the
fixed-policy low equivalence of stores, `Cslib.Security.InformationFlow.LowEquiv`.

## Implementation notes

The evaluation relation of `universalLabellingSemantics` is the least fixed point
(`OrderHom.lfp`, Knaster–Tarski) of the operator `R ↦ EvaluationStep R` on the complete lattice
of relations `Evaluation L C`. The operator is monotone because `R` occurs only in the premises
of the rules (`EvaluationStep.monotone`). The least fixed point satisfies the rules as an
equivalence and lies below every relation closed under the rules (`OrderHom.lfp_le`). Its
successful results are labelled above their program counters because the relation of
judgements with that property is closed under the rules (`EvaluationStep.le_label`).
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.UniversalLabelling

/-- Expressions of the reference lambda calculus: variables, constants, abstractions `λx.e`,
application, reference allocation `ref e`, dereference `!e`, assignment `e₁ := e₂` and labelling
`⟨k⟩e`. -/
inductive Expr (L C : Type*) where
  | var (x : Nat)
  | const (c : C)
  | lam (x : Nat) (body : Expr L C)
  | app (fn arg : Expr L C)
  | ref (init : Expr L C)
  | deref (ref : Expr L C)
  | assign (lhs rhs : Expr L C)
  | label (k : L) (body : Expr L C)

/-- Every value carries a label, including addresses and captured closures. -/
inductive Value (L C : Type*) where
  | const (c : C) (label : L)
  | address (a : Nat) (label : L)
  | closure (x : Nat) (body : Expr L C) (env : Nat → Option (Value L C)) (label : L)

/-- The outer security label of a value. -/
def Value.label {L C : Type*} : Value L C → L
  | .const _ k | .address _ k | .closure _ _ _ k => k

/-- Join information into the outer label without changing the value's payload. -/
def Value.joinLabel {L C : Type*} [SemilatticeSup L] (v : Value L C) (k : L) : Value L C :=
  match v with
  | .const c j => .const c (j ⊔ k)
  | .address a j => .address a (j ⊔ k)
  | .closure x e θ j => .closure x e θ (j ⊔ k)

/-- Environments are partial maps from variables to values. -/
abbrev Env (L C : Type*) := Nat → Option (Value L C)

/-- Stores are partial maps from addresses to values. -/
abbrev Store (L C : Type*) := Nat → Option (Value L C)

/-- Value H-equivalence: two values are H-equivalent if they are equal, if both labels are at least
`H`, or if they are closures with the same variable, body and label whose environments have the same
domain and are pointwise H-equivalent. -/
inductive ValueEquiv {L C : Type*} [LE L] (H : L) : Value L C → Value L C → Prop where
  | equal (v : Value L C) : ValueEquiv H v v
  | high (v₁ v₂ : Value L C) (h₁ : H ≤ v₁.label) (h₂ : H ≤ v₂.label) :
      ValueEquiv H v₁ v₂
  | closure (x : Nat) (e : Expr L C) (θ₁ θ₂ : Env L C) (k : L)
      (hθ : ∀ x, Option.Rel (ValueEquiv H) (θ₁ x) (θ₂ x)) :
      ValueEquiv H (.closure x e θ₁ k) (.closure x e θ₂ k)

/-- Option lifting requires the same domain and equivalence at each bound variable. -/
def EnvEquiv {L C : Type*} [LE L] (H : L) (θ₁ θ₂ : Env L C) : Prop :=
  ∀ x, Option.Rel (ValueEquiv H) (θ₁ x) (θ₂ x)

/-- Two stores are H-compatible if the values they hold at every common address are H-equivalent. -/
def StoreCompatible {L C : Type*} [LE L] (H : L) (σ₁ σ₂ : Store L C) : Prop :=
  ∀ a v₁ v₂, σ₁ a = some v₁ → σ₂ a = some v₂ → ValueEquiv H v₁ v₂

/-- A successful final store and value, or a stopped no-sensitive-upgrade error. -/
inductive Outcome (L C : Type*) where
  | success (store : Store L C) (value : Value L C)
  | error

/-- Big-step evaluation, with the program counter before the outcome. -/
abbrev Evaluation (L C : Type*) := Store L C → Env L C → Expr L C → L → Outcome L C → Prop

/-- One application of a universal-labelling rule, using `R` for its subevaluations. -/
inductive EvaluationStep {L C : Type*} [Lattice L] [OrderBot L] (R : Evaluation L C) :
    Store L C → Env L C → Expr L C → L → Outcome L C → Prop where
  | var (σ : Store L C) (θ : Env L C) (pc : L) (x : Nat) (v : Value L C)
      (hx : θ x = some v) :
      EvaluationStep R σ θ (.var x) pc (.success σ (v.joinLabel pc))
  | const (σ : Store L C) (θ : Env L C) (pc : L) (c : C) :
      EvaluationStep R σ θ (.const c) pc (.success σ (.const c pc))
  | lam (σ : Store L C) (θ : Env L C) (pc : L) (x : Nat) (e : Expr L C) :
      EvaluationStep R σ θ (.lam x e) pc (.success σ (.closure x e θ pc))
  | app (σ σ₁ σ₂ : Store L C) (θ θ' : Env L C) (pc k : L)
      (e₁ e₂ body : Expr L C) (x : Nat) (v : Value L C) (o : Outcome L C)
      (h₁ : R σ θ e₁ pc (.success σ₁ (.closure x body θ' k)))
      (h₂ : R σ₁ θ e₂ pc (.success σ₂ v))
      (hbody : R σ₂ (Function.update θ' x (some v)) body (pc ⊔ k) o) :
      EvaluationStep R σ θ (.app e₁ e₂) pc o
  | ref (σ σ' : Store L C) (θ : Env L C) (pc : L) (e : Expr L C)
      (v : Value L C) (a : Nat) (he : R σ θ e pc (.success σ' v))
      (hfresh : σ' a = none) :
      EvaluationStep R σ θ (.ref e) pc
        (.success (Function.update σ' a (some v)) (.address a pc))
  | deref (σ σ' : Store L C) (θ : Env L C) (pc k : L) (e : Expr L C)
      (a : Nat) (v : Value L C) (he : R σ θ e pc (.success σ' (.address a k)))
      (hcell : σ' a = some v) :
      EvaluationStep R σ θ (.deref e) pc (.success σ' (v.joinLabel k))
  | assign (σ σ₁ σ₂ : Store L C) (θ : Env L C) (pc k : L) (e₁ e₂ : Expr L C)
      (a : Nat) (v old : Value L C)
      (h₁ : R σ θ e₁ pc (.success σ₁ (.address a k))) (hpc : pc ≤ k)
      (h₂ : R σ₁ θ e₂ pc (.success σ₂ v)) (hcell : σ₂ a = some old)
      (hnsu : k ≤ old.label) :
      EvaluationStep R σ θ (.assign e₁ e₂) pc
        (.success (Function.update σ₂ a (some (v.joinLabel k))) v)
  | label (σ σ' : Store L C) (θ : Env L C) (pc k : L) (e : Expr L C)
      (v : Value L C) (he : R σ θ e pc (.success σ' v)) :
      EvaluationStep R σ θ (.label k e) pc (.success σ' (v.joinLabel k))
  | sensitiveUpgrade (σ σ₁ σ₂ : Store L C) (θ : Env L C) (pc k : L)
      (e₁ e₂ : Expr L C) (a : Nat) (v old : Value L C)
      (h₁ : R σ θ e₁ pc (.success σ₁ (.address a k))) (hpc : pc ≤ k)
      (h₂ : R σ₁ θ e₂ pc (.success σ₂ v)) (hcell : σ₂ a = some old)
      (hnsu : ¬ k ≤ old.label) :
      EvaluationStep R σ θ (.assign e₁ e₂) pc .error
  | appFnError (σ : Store L C) (θ : Env L C) (pc : L) (e₁ e₂ : Expr L C)
      (he : R σ θ e₁ pc .error) :
      EvaluationStep R σ θ (.app e₁ e₂) pc .error
  | appArgError (σ σ₁ : Store L C) (θ θ' : Env L C) (pc k : L)
      (e₁ e₂ body : Expr L C) (x : Nat)
      (h₁ : R σ θ e₁ pc (.success σ₁ (.closure x body θ' k)))
      (h₂ : R σ₁ θ e₂ pc .error) :
      EvaluationStep R σ θ (.app e₁ e₂) pc .error
  | refError (σ : Store L C) (θ : Env L C) (pc : L) (e : Expr L C)
      (he : R σ θ e pc .error) :
      EvaluationStep R σ θ (.ref e) pc .error
  | derefError (σ : Store L C) (θ : Env L C) (pc : L) (e : Expr L C)
      (he : R σ θ e pc .error) :
      EvaluationStep R σ θ (.deref e) pc .error
  | assignLhsError (σ : Store L C) (θ : Env L C) (pc : L) (e₁ e₂ : Expr L C)
      (he : R σ θ e₁ pc .error) :
      EvaluationStep R σ θ (.assign e₁ e₂) pc .error
  | assignRhsError (σ σ₁ : Store L C) (θ : Env L C) (pc k : L)
      (e₁ e₂ : Expr L C) (a : Nat)
      (h₁ : R σ θ e₁ pc (.success σ₁ (.address a k)))
      (h₂ : R σ₁ θ e₂ pc .error) :
      EvaluationStep R σ θ (.assign e₁ e₂) pc .error
  | labelError (σ : Store L C) (θ : Env L C) (pc k : L) (e : Expr L C)
      (he : R σ θ e pc .error) :
      EvaluationStep R σ θ (.label k e) pc .error

/-- A least big-step relation satisfying the rules and the program-counter label bound. -/
structure Semantics (L C : Type*) [Lattice L] [OrderBot L] where
  /-- The big-step evaluation relation. -/
  eval : Evaluation L C
  rules : ∀ σ θ e pc o, eval σ θ e pc o ↔ EvaluationStep eval σ θ e pc o
  least : ∀ R : Evaluation L C,
    (∀ σ θ e pc o, EvaluationStep R σ θ e pc o → R σ θ e pc o) →
    ∀ σ θ e pc o, eval σ θ e pc o → R σ θ e pc o
  resultLabel : ∀ σ θ e pc σ' v, eval σ θ e pc (.success σ' v) → pc ≤ v.label

/-! ### The least evaluation relation -/

@[simp]
theorem Value.label_joinLabel {L C : Type*} [SemilatticeSup L] (v : Value L C) (k : L) :
    (v.joinLabel k).label = v.label ⊔ k := by
  cases v <;> rfl

theorem EvaluationStep.monotone {L C : Type*} [Lattice L] [OrderBot L] :
    Monotone (EvaluationStep : Evaluation L C → Evaluation L C) := by
  intro R R' hR σ θ e pc o h
  cases h with
  | var θ pc x v hx => exact .var σ θ pc x v hx
  | const θ pc c => exact .const σ θ pc c
  | lam θ pc x e => exact .lam σ θ pc x e
  | app σ₁ σ₂ θ θ' pc k e₁ e₂ body x v o h₁ h₂ hbody =>
    exact .app σ σ₁ σ₂ θ θ' pc k e₁ e₂ body x v o (hR _ _ _ _ _ h₁) (hR _ _ _ _ _ h₂)
      (hR _ _ _ _ _ hbody)
  | ref σ' θ pc e v a he hfresh => exact .ref σ σ' θ pc e v a (hR _ _ _ _ _ he) hfresh
  | deref σ' θ pc k e a v he hcell => exact .deref σ σ' θ pc k e a v (hR _ _ _ _ _ he) hcell
  | assign σ₁ σ₂ θ pc k e₁ e₂ a v old h₁ hpc h₂ hcell hnsu =>
    exact .assign σ σ₁ σ₂ θ pc k e₁ e₂ a v old (hR _ _ _ _ _ h₁) hpc (hR _ _ _ _ _ h₂) hcell hnsu
  | label σ' θ pc k e v he => exact .label σ σ' θ pc k e v (hR _ _ _ _ _ he)
  | sensitiveUpgrade σ₁ σ₂ θ pc k e₁ e₂ a v old h₁ hpc h₂ hcell hnsu =>
    exact .sensitiveUpgrade σ σ₁ σ₂ θ pc k e₁ e₂ a v old (hR _ _ _ _ _ h₁) hpc
      (hR _ _ _ _ _ h₂) hcell hnsu
  | appFnError θ pc e₁ e₂ he => exact .appFnError σ θ pc e₁ e₂ (hR _ _ _ _ _ he)
  | appArgError σ₁ θ θ' pc k e₁ e₂ body x h₁ h₂ =>
    exact .appArgError σ σ₁ θ θ' pc k e₁ e₂ body x (hR _ _ _ _ _ h₁) (hR _ _ _ _ _ h₂)
  | refError θ pc e he => exact .refError σ θ pc e (hR _ _ _ _ _ he)
  | derefError θ pc e he => exact .derefError σ θ pc e (hR _ _ _ _ _ he)
  | assignLhsError θ pc e₁ e₂ he => exact .assignLhsError σ θ pc e₁ e₂ (hR _ _ _ _ _ he)
  | assignRhsError σ₁ θ pc k e₁ e₂ a h₁ h₂ =>
    exact .assignRhsError σ σ₁ θ pc k e₁ e₂ a (hR _ _ _ _ _ h₁) (hR _ _ _ _ _ h₂)
  | labelError θ pc k e he => exact .labelError σ θ pc k e (hR _ _ _ _ _ he)

/- If every successful judgement of `R` is labelled above its program counter, then so is every
successful result of one rule whose premises are judgements of `R`. -/
theorem EvaluationStep.le_label {L C : Type*} [Lattice L] [OrderBot L] {R : Evaluation L C}
    (hR : ∀ σ θ e pc σ' v, R σ θ e pc (.success σ' v) → pc ≤ v.label)
    {σ σ' : Store L C} {θ : Env L C} {e : Expr L C} {pc : L} {v : Value L C}
    (h : EvaluationStep R σ θ e pc (.success σ' v)) : pc ≤ v.label := by
  cases h with
  | var =>
    rw [Value.label_joinLabel]
    exact le_sup_right
  | const => exact le_rfl
  | lam => exact le_rfl
  | app _ _ _ _ _ k _ _ _ _ _ _ _ _ hbody => exact le_sup_left.trans (hR _ _ _ _ _ _ hbody)
  | ref => exact le_rfl
  | deref _ _ _ k _ _ _ he _ =>
    rw [Value.label_joinLabel]
    exact le_sup_of_le_right (hR _ _ _ _ _ _ he)
  | assign _ _ _ _ _ _ _ _ _ _ _ _ h₂ _ _ => exact hR _ _ _ _ _ _ h₂
  | label _ _ _ _ _ _ he =>
    rw [Value.label_joinLabel]
    exact le_sup_of_le_left (hR _ _ _ _ _ _ he)

/-- **Universal labelling with no sensitive upgrades.** Construct the least evaluation
relation for `Expr L C`, with every successful result labelled above its program counter.
The rules include closure application under `pc ⊔ k`, allocation fresh after the initializer
with address label `pc`, dereference label joining, and assignment checked against the cell
in `σ₂`, after both operands. Successful assignment stores `v.joinLabel k` and returns `v`;
a failed check stops with an error, which propagates through enclosing evaluations.
The associated value H-equivalence is `ValueEquiv`, environment equivalence is `EnvEquiv`,
and common-address store compatibility is `StoreCompatible`.

Source: T. H. Austin and C. Flanagan, *Efficient purely-dynamic information flow analysis*,
PLAS 2009, pp. 113–124, Sections 2–3.1, Figures 1–2. -/
def universalLabellingSemantics (L C : Type*) [Lattice L] [OrderBot L] : Semantics L C where
  eval := OrderHom.lfp ⟨EvaluationStep, EvaluationStep.monotone⟩
  rules σ θ e pc o :=
    ⟨fun h => OrderHom.lfp_le_map (f := ⟨EvaluationStep, EvaluationStep.monotone⟩) le_rfl
        σ θ e pc o h,
      fun h => OrderHom.map_le_lfp (f := ⟨EvaluationStep, EvaluationStep.monotone⟩) le_rfl
        σ θ e pc o h⟩
  least R hR := OrderHom.lfp_le (f := ⟨EvaluationStep, EvaluationStep.monotone⟩) (a := R) hR
  resultLabel σ θ e pc σ' v h :=
    OrderHom.lfp_le (f := ⟨EvaluationStep, EvaluationStep.monotone⟩)
      (a := fun _ _ _ pc o => ∀ σ' v, o = .success σ' v → pc ≤ v.label)
      (fun _ _ _ _ _ hstep _ _ ho => EvaluationStep.le_label (fun _ _ _ _ _ _ h => h _ _ rfl)
        (ho ▸ hstep))
      σ θ e pc _ h σ' v rfl

end Cslib.Security.InformationFlow.UniversalLabelling
