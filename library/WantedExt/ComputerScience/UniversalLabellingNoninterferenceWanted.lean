/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.UniversalLabelling

/-!
# Noninterference for the no-sensitive-upgrade monitor

Allocation records carry the path to the allocating rule in a successful evaluation, its
program counter and its chosen address. A path distinguishes ordered subevaluations and
includes the invoked code when it enters a closure body. In particular, repeated calls of the
same closure at distinct paths need not make the same allocation choice.
-/

@[expose] public section

namespace WantedExt.ComputerScience.UniversalLabellingNoninterferenceWanted

open Cslib.Security.InformationFlow.UniversalLabelling

inductive EvaluationBranch (L C : Type*) where
  | first
  | second
  | body (binder : Nat) (code : Expr L C)

abbrev AllocationTrace (L C : Type*) := List (List (EvaluationBranch L C) × L × Nat)

def prefixTrace {L C : Type*} (branch : EvaluationBranch L C) (trace : AllocationTrace L C) :
    AllocationTrace L C :=
  trace.map fun (path, pc, address) => (branch :: path, pc, address)

inductive TracedEvaluation {L C : Type*} [Lattice L] [OrderBot L] :
    Store L C → Env L C → Expr L C → L → Store L C → Value L C → AllocationTrace L C → Prop where
  | leaf {σ σ' θ e pc v}
      (hleaf : match e with
        | .var _ | .const _ | .lam _ _ => True
        | _ => False)
      (he : (universalLabellingSemantics L C).eval σ θ e pc (.success σ' v)) :
      TracedEvaluation σ θ e pc σ' v []
  | app {σ σ₁ σ₂ σ' θ θ' pc k e₁ e₂ body x v result t₁ t₂ tBody}
      (h₁ : TracedEvaluation σ θ e₁ pc σ₁ (.closure x body θ' k) t₁)
      (h₂ : TracedEvaluation σ₁ θ e₂ pc σ₂ v t₂)
      (hbody : TracedEvaluation σ₂ (Function.update θ' x (some v)) body (pc ⊔ k)
        σ' result tBody) :
      TracedEvaluation σ θ (.app e₁ e₂) pc σ' result
        (prefixTrace .first t₁ ++ prefixTrace .second t₂ ++ prefixTrace (.body x body) tBody)
  | ref {σ σ' θ pc e v a t}
      (he : TracedEvaluation σ θ e pc σ' v t) (hfresh : σ' a = none) :
      TracedEvaluation σ θ (.ref e) pc (Function.update σ' a (some v)) (.address a pc)
        (prefixTrace .first t ++ [([], pc, a)])
  | deref {σ σ' θ pc k e a v t}
      (he : TracedEvaluation σ θ e pc σ' (.address a k) t) (hcell : σ' a = some v) :
      TracedEvaluation σ θ (.deref e) pc σ' (v.joinLabel k) (prefixTrace .first t)
  | assign {σ σ₁ σ₂ θ pc k e₁ e₂ a v old t₁ t₂}
      (h₁ : TracedEvaluation σ θ e₁ pc σ₁ (.address a k) t₁) (hpc : pc ≤ k)
      (h₂ : TracedEvaluation σ₁ θ e₂ pc σ₂ v t₂) (hcell : σ₂ a = some old)
      (hnsu : k ≤ old.label) :
      TracedEvaluation σ θ (.assign e₁ e₂) pc (Function.update σ₂ a (some (v.joinLabel k))) v
        (prefixTrace .first t₁ ++ prefixTrace .second t₂)
  | label {σ σ' θ pc k e v t} (he : TracedEvaluation σ θ e pc σ' v t) :
      TracedEvaluation σ θ (.label k e) pc σ' (v.joinLabel k) (prefixTrace .first t)

variable {L C : Type*} [Lattice L] [OrderBot L]

theorem TracedEvaluation.eval {σ σ' : Store L C} {θ : Env L C} {e : Expr L C} {pc : L}
    {v : Value L C} {trace : AllocationTrace L C} (h : TracedEvaluation σ θ e pc σ' v trace) :
    (universalLabellingSemantics L C).eval σ θ e pc (.success σ' v) := by
  induction h with
  | leaf _ he => exact he
  | app _ _ _ ih₁ ih₂ ihBody =>
    exact ((universalLabellingSemantics L C).rules _ _ _ _ _).2 <|
      .app _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ ihBody
  | ref _ hfresh ih =>
    exact ((universalLabellingSemantics L C).rules _ _ _ _ _).2 <|
      .ref _ _ _ _ _ _ _ ih hfresh
  | deref _ hcell ih =>
    exact ((universalLabellingSemantics L C).rules _ _ _ _ _).2 <|
      .deref _ _ _ _ _ _ _ _ ih hcell
  | assign _ hpc _ hcell hnsu ih₁ ih₂ =>
    exact ((universalLabellingSemantics L C).rules _ _ _ _ _).2 <|
      .assign _ _ _ _ _ _ _ _ _ _ _ ih₁ hpc ih₂ hcell hnsu
  | label _ ih =>
    exact ((universalLabellingSemantics L C).rules _ _ _ _ _).2 <|
      .label _ _ _ _ _ _ _ ih

theorem exists_tracedEvaluation {σ σ' : Store L C} {θ : Env L C} {e : Expr L C} {pc : L}
    {v : Value L C} (h : (universalLabellingSemantics L C).eval σ θ e pc (.success σ' v)) :
    ∃ trace, TracedEvaluation σ θ e pc σ' v trace := by
  let sem := universalLabellingSemantics L C
  let R : Evaluation L C := fun σ θ e pc o => match o with
    | .success σ' v => ∃ trace, TracedEvaluation σ θ e pc σ' v trace
    | .error => True
  have closed (σ : Store L C) (θ : Env L C) (e : Expr L C) (pc : L) (o : Outcome L C)
      (step : EvaluationStep R σ θ e pc o) : R σ θ e pc o := by
    cases step with
    | var θ pc x v hx => exact ⟨[], .leaf trivial ((sem.rules _ _ _ _ _).2 (.var _ _ _ _ _ hx))⟩
    | const => exact ⟨[], .leaf trivial ((sem.rules _ _ _ _ _).2 (.const _ _ _ _))⟩
    | lam => exact ⟨[], .leaf trivial ((sem.rules _ _ _ _ _).2 (.lam _ _ _ _ _))⟩
    | app _ _ _ _ _ _ _ _ _ _ _ o h₁ h₂ hbody =>
      cases o with
      | error => exact trivial
      | success =>
        obtain ⟨_, d₁⟩ := h₁
        obtain ⟨_, d₂⟩ := h₂
        obtain ⟨_, dBody⟩ := hbody
        exact ⟨_, .app d₁ d₂ dBody⟩
    | ref _ _ _ _ _ _ he hfresh =>
      obtain ⟨_, d⟩ := he
      exact ⟨_, .ref d hfresh⟩
    | deref _ _ _ _ _ _ _ he hcell =>
      obtain ⟨_, d⟩ := he
      exact ⟨_, .deref d hcell⟩
    | assign _ _ _ _ _ _ _ _ _ _ h₁ hpc h₂ hcell hnsu =>
      obtain ⟨_, d₁⟩ := h₁
      obtain ⟨_, d₂⟩ := h₂
      exact ⟨_, .assign d₁ hpc d₂ hcell hnsu⟩
    | label _ _ _ _ _ _ he =>
      obtain ⟨_, d⟩ := he
      exact ⟨_, .label d⟩
    | sensitiveUpgrade | appFnError | appArgError | refError | derefError | assignLhsError
    | assignRhsError | labelError => exact trivial
  exact sem.least R closed _ _ _ _ _ h

def AllocationsMatch (H : L) (trace other : AllocationTrace L C) (otherFinal : Store L C) : Prop :=
  ∀ path pc a, (path, pc, a) ∈ trace →
    (∃ otherPc, (path, otherPc, a) ∈ other) ∨
      ((∀ otherPc b, (path, otherPc, b) ∉ other) ∧ H ≤ pc ∧ otherFinal a = none)

/-- **The no-sensitive-upgrade monitor enforces noninterference.** Austin and Flanagan's
termination-insensitive claim compares two successful evaluations of the same expression at the
same program counter in the universal-labelling monitor. The initial environments must bind
the same variables to H-equivalent values, and their stores must hold H-equivalent values at
common addresses. Here values are H-equivalent if equal, if both labelled at least `H`, or if
closures with the same code and label capture H-equivalent environments.

The two evaluations must have coupled allocation choices. Allocations at corresponding paths
through the evaluation rules, with the same invoked code on each body edge, choose the same
address. Any allocation without a counterpart has a program counter at least `H` and an
address absent from the other run's store throughout that run. Each run uses the monitor's
ordinary rule requiring the address to be fresh after evaluating the initializer. Under these
conditions the final stores hold H-equivalent values at every common address, and the returned
values are H-equivalent. Error runs and independently chosen allocations are not covered.

Source: [T. H. Austin and C. Flanagan, *Efficient purely-dynamic information flow analysis*,
PLAS 2009, pp. 113–124 (Section 3.1, Theorem 1, and the coupled allocations in the appendix)]
[austinflanagan2009dynamicflow] (not read; unverified). -/
theorem_wanted no_sensitive_upgrade_noninterference (H : L) {σ₁ σ₂ σ₁' σ₂' : Store L C}
    {θ₁ θ₂ : Env L C} {e : Expr L C} {pc : L} {v₁ v₂ : Value L C}
    {trace₁ trace₂ : AllocationTrace L C}
    (hstore : StoreCompatible H σ₁ σ₂) (henv : EnvEquiv H θ₁ θ₂)
    (he₁ : TracedEvaluation σ₁ θ₁ e pc σ₁' v₁ trace₁)
    (he₂ : TracedEvaluation σ₂ θ₂ e pc σ₂' v₂ trace₂)
    (halloc₁ : AllocationsMatch H trace₁ trace₂ σ₂')
    (halloc₂ : AllocationsMatch H trace₂ trace₁ σ₁') :
    StoreCompatible H σ₁' σ₂' ∧ ValueEquiv H v₁ v₂

end WantedExt.ComputerScience.UniversalLabellingNoninterferenceWanted
