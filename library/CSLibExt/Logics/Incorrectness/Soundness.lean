/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Piecewise

/-!
# Soundness of incorrectness logic

Assertions are arbitrary sets of states. Validity is under-approximate reachability,
and each derivable triple is valid for the indicated normal or error outcome.

## References

* [P. W. O'Hearn, *Incorrectness Logic* (Theorem 5)][ohearn2020incorrectness]
-/

namespace IncorrectnessLogic

@[expose] public section

/-- States assign a value to each variable. -/
abbrev State (Var Val : Type*) := Var → Val

/-- An assertion is an arbitrary set of states; assertions need not have finite support
or be syntactically expressible. -/
abbrev Assertion (Var Val : Type*) := Set (State Var Val)

/-- Updating one component of a state. -/
noncomputable def update {Var Val : Type*} (σ : State Var Val) (x : Var) (v : Val) :
    State Var Val := by
  classical
  exact Function.update σ x v

/-- Pure expressions with arbitrary finite-arity value operations, including constants
as operations of arity zero. -/
inductive Expr (Var Val : Type*) where
  | var (x : Var)
  | app (n : ℕ) (f : (Fin n → Val) → Val) (args : Fin n → Expr Var Val)

/-- Evaluation of a pure expression. -/
def Expr.eval {Var Val : Type*} : Expr Var Val → State Var Val → Val
  | .var x, σ => σ x
  | .app _ f args, σ => f (fun i => (args i).eval σ)

/-- The variables occurring in an expression. -/
def Expr.freeVars {Var Val : Type*} : Expr Var Val → Set Var
  | .var x => {x}
  | .app _ _ args => {x | ∃ i, x ∈ (args i).freeVars}

/-- Renaming all variables occurring in an expression. -/
def Expr.rename {Var Val : Type*} (ρ : Var → Var) : Expr Var Val → Expr Var Val
  | .var x => .var (ρ x)
  | .app n f args => .app n f (fun i => (args i).rename ρ)

/-- A pure Boolean test on a finite tuple of expressions. -/
structure Test (Var Val : Type*) where
  arity : ℕ
  args : Fin arity → Expr Var Val
  predicate : (Fin arity → Val) → Bool

/-- Evaluation of a Boolean test. -/
def Test.eval {Var Val : Type*} (B : Test Var Val) (σ : State Var Val) : Bool :=
  B.predicate (fun i => (B.args i).eval σ)

/-- The variables occurring in a test. -/
def Test.freeVars {Var Val : Type*} (B : Test Var Val) : Set Var :=
  {x | ∃ i, x ∈ (B.args i).freeVars}

/-- Renaming the variables occurring in a test. -/
def Test.rename {Var Val : Type*} (ρ : Var → Var) (B : Test Var Val) : Test Var Val :=
  { B with args := fun i => (B.args i).rename ρ }

/-- Commands of incorrectness logic: `skip`, `error`, `assume B` for a test `B`,
assignment `assign x e`, nondeterministic assignment `nondet x`, local blocks `localVar x C`,
sequencing `seq C D`, choice `choice C D` and iteration `star C`; `localVar` binds its variable
in its body. -/
inductive Command (Var Val : Type*) where
  | skip
  | error
  | assume (B : Test Var Val)
  | assign (x : Var) (e : Expr Var Val)
  | nondet (x : Var)
  | localVar (x : Var) (body : Command Var Val)
  | seq (first second : Command Var Val)
  | choice (left right : Command Var Val)
  | star (body : Command Var Val)

/-- Free command variables include assignment targets and exclude locally bound names. -/
def Command.freeVars {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error => ∅
  | .assume B => B.freeVars
  | .assign x e => {x} ∪ e.freeVars
  | .nondet x => {x}
  | .localVar x C => C.freeVars \ {x}
  | .seq C D | .choice C D => C.freeVars ∪ D.freeVars
  | .star C => C.freeVars

/-- Variables a command can modify outside its local blocks. -/
def Command.assigned {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error | .assume _ => ∅
  | .assign x _ | .nondet x => {x}
  | .localVar x C => C.assigned \ {x}
  | .seq C D | .choice C D => C.assigned ∪ D.assigned
  | .star C => C.assigned

/-- Uniform renaming, including bound names. -/
def Command.rename {Var Val : Type*} (ρ : Var → Var) : Command Var Val → Command Var Val
  | .skip => .skip
  | .error => .error
  | .assume B => .assume (B.rename ρ)
  | .assign x e => .assign (ρ x) (e.rename ρ)
  | .nondet x => .nondet (ρ x)
  | .localVar x C => .localVar (ρ x) (C.rename ρ)
  | .seq C D => .seq (C.rename ρ) (D.rename ρ)
  | .choice C D => .choice (C.rename ρ) (D.rename ρ)
  | .star C => .star (C.rename ρ)

/-- The transposition exchanging two variable names. -/
noncomputable def swap {Var : Type*} (x y : Var) : Var → Var := by
  classical
  exact (Equiv.swap x y).toFun

/-- Normal and error termination. -/
inductive Outcome where
  | ok
  | er

/-- A pair of state relations, indexed by termination outcome. -/
abbrev Semantics (Var Val : Type*) := Outcome → State Var Val → State Var Val → Prop

/-- The semantics of `skip`, also the zeroth power of a command. -/
def unitSemantics {Var Val : Type*} : Semantics Var Val :=
  fun ε σ τ => ε = .ok ∧ τ = σ

/-- Relational sequencing, with immediate errors of the first command propagated. -/
def sequence {Var Val : Type*} (R S : Semantics Var Val) : Semantics Var Val :=
  fun ε σ τ => (∃ μ, R .ok σ μ ∧ S ε μ τ) ∨ (ε = .er ∧ R .er σ τ)

/-- Finite powers: power zero is `skip`, and power `n + 1` is `C; C^n`. -/
def power {Var Val : Type*} (R : Semantics Var Val) : ℕ → Semantics Var Val
  | 0 => unitSemantics
  | n + 1 => sequence R (power R n)

/-- Normal/error relational denotation. A local block restores the same value at
both endpoints of an underlying execution; iteration is the union of finite powers. -/
noncomputable def Command.denote {Var Val : Type*} : Command Var Val → Semantics Var Val
  | .skip => unitSemantics
  | .error => fun ε σ τ => ε = .er ∧ τ = σ
  | .assume B => fun ε σ τ => ε = .ok ∧ τ = σ ∧ B.eval σ = true
  | .assign x e => fun ε σ τ => ε = .ok ∧ τ = update σ x (e.eval σ)
  | .nondet x => fun ε σ τ => ε = .ok ∧ ∃ v, τ = update σ x v
  | .localVar x C => fun ε σ τ =>
      ∃ σ₀ τ₀ v, C.denote ε σ₀ τ₀ ∧ σ = update σ₀ x v ∧ τ = update τ₀ x v
  | .seq C D => sequence C.denote D.denote
  | .choice C D => fun ε σ τ => C.denote ε σ τ ∨ D.denote ε σ τ
  | .star C => fun ε σ τ => ∃ n, power C.denote n ε σ τ

/-- Semantic freshness: changing the variable leaves assertion membership invariant.
A variable is free in an assertion exactly when this predicate fails. -/
def Fresh {Var Val : Type*} (p : Assertion Var Val) (x : Var) : Prop :=
  ∀ (σ : State Var Val) (v : Val), update σ x v ∈ p ↔ σ ∈ p

/-- Assertion substitution is the preimage under evaluation followed by state update. -/
noncomputable def substitute {Var Val : Type*} (p : Assertion Var Val) (x : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  (fun σ => update σ x (e.eval σ)) ⁻¹' p

/-- Existential assertion quantification over one state component. -/
def existsVar {Var Val : Type*} (x : Var) (p : Assertion Var Val) : Assertion Var Val :=
  {σ | ∃ v, update σ x v ∈ p}

/-- The deterministic assignment postcondition `∃ y, p[y/x] ∧ x = e[y/x]`.
Its axiom requires the old-value name `y` to be distinct from `x` and fresh in `p` and `e`. -/
noncomputable def assignmentPost {Var Val : Type*} (p : Assertion Var Val) (x y : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  existsVar y (substitute p x (.var y) ∩ {σ | σ x = e.eval (update σ x (σ y))})

/-- A true incorrectness triple: every post-state has a pre-state execution witness. -/
def Valid {Var Val : Type*} (p : Assertion Var Val) (C : Command Var Val)
    (ε : Outcome) (q : Assertion Var Val) : Prop :=
  ∀ τ ∈ q, ∃ σ ∈ p, C.denote ε σ τ

/-- Derivability of incorrectness triples `[p] C [ε: q]`: the least relation closed under
the axioms and inference rules of incorrectness logic listed below (empty postcondition,
consequence, disjunction, the axioms for `skip`, `error`, `assume`, assignment and
nondeterministic assignment, both sequencing rules, both choice rules, the three iteration
rules, constancy, local variables and the two substitution rules), defined without reference
to semantic validity. -/
inductive Derivable {Var Val : Type*} :
    Assertion Var Val → Command Var Val → Outcome → Assertion Var Val → Prop where
  | empty (p : Assertion Var Val) (C : Command Var Val) (ε : Outcome) :
      Derivable p C ε ∅
  | consequence {p p' q q' : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → p ⊆ p' → q' ⊆ q → Derivable p' C ε q'
  | disjunction {p₁ p₂ q₁ q₂ : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p₁ C ε q₁ → Derivable p₂ C ε q₂ →
        Derivable (p₁ ∪ p₂) C ε (q₁ ∪ q₂)
  | skipOk (p : Assertion Var Val) : Derivable p .skip .ok p
  | skipEr (p : Assertion Var Val) : Derivable p .skip .er ∅
  | errorOk (p : Assertion Var Val) : Derivable p .error .ok ∅
  | errorEr (p : Assertion Var Val) : Derivable p .error .er p
  | assumeOk (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .ok (p ∩ {σ | B.eval σ = true})
  | assumeEr (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .er ∅
  | seqEr {p r : Assertion Var Val} {C D : Command Var Val} :
      Derivable p C .er r → Derivable p (.seq C D) .er r
  | seq {p q r : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C .ok q → Derivable q D ε r → Derivable p (.seq C D) ε r
  | choiceLeft {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → Derivable p (.choice C D) ε q
  | choiceRight {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p D ε q → Derivable p (.choice C D) ε q
  | starZero (p : Assertion Var Val) (C : Command Var Val) :
      Derivable p (.star C) .ok p
  | starStep {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p (.seq (.star C) C) ε q → Derivable p (.star C) ε q
  | starFamily (p : ℕ → Assertion Var Val) (C : Command Var Val) :
      (∀ n, Derivable (p n) C .ok (p (n + 1))) →
        Derivable (p 0) (.star C) .ok {σ | ∃ n, σ ∈ p n}
  | assignOk (p : Assertion Var Val) (x y : Var) (e : Expr Var Val) :
      y ≠ x → Fresh p y → y ∉ e.freeVars →
        Derivable p (.assign x e) .ok (assignmentPost p x y e)
  | assignEr (p : Assertion Var Val) (x : Var) (e : Expr Var Val) :
      Derivable p (.assign x e) .er ∅
  | nondetOk (p : Assertion Var Val) (x : Var) :
      Derivable p (.nondet x) .ok (existsVar x p)
  | nondetEr (p : Assertion Var Val) (x : Var) : Derivable p (.nondet x) .er ∅
  | constancy {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (f : Assertion Var Val) :
      Derivable p C ε q → (∀ x ∈ C.assigned, Fresh f x) →
        Derivable (p ∩ f) C ε (q ∩ f)
  | localVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Fresh p y → y ∉ C.freeVars → Derivable p (C.rename (swap x y)) ε q →
        Derivable p (.localVar x C) ε (existsVar y q)
  | substituteExpr {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x : Var) (e : Expr Var Val) :
      Derivable p C ε q → x ∉ C.freeVars →
      (∀ y ∈ e.freeVars, y ∉ C.freeVars) →
        Derivable (substitute p x e) C ε (substitute q x e)
  | substituteVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Derivable p C ε q → Fresh p y → y ∉ C.freeVars → Fresh q y →
        Derivable (substitute p x (.var y)) (C.rename (swap x y)) ε
          (substitute q x (.var y))

end

variable {Var Val : Type*}

private theorem eval_congr (e : Expr Var Val) {σ τ : State Var Val}
    (h : ∀ x ∈ e.freeVars, σ x = τ x) : e.eval σ = e.eval τ := by
  induction e with
  | var x => exact h x rfl
  | app n f args ih => exact congrArg f (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

private theorem eval_rename (e : Expr Var Val) (ρ : Var → Var) (σ : State Var Val) :
    (e.rename ρ).eval σ = e.eval (σ ∘ ρ) := by
  induction e with
  | var => rfl
  | app n f args ih => exact congrArg f (funext ih)

-- Transport an execution, including its intermediate states, through a state map.
private abbrev MapsRuns (g : State Var Val → State Var Val) (R S : Semantics Var Val) :=
  ∀ ⦃ε σ τ⦄, R ε σ τ → S ε (g σ) (g τ)

private theorem maps_sequence {g : State Var Val → State Var Val} {R R' S S' : Semantics Var Val}
    (hR : MapsRuns g R R') (hS : MapsRuns g S S') :
    MapsRuns g (sequence R S) (sequence R' S') := by
  rintro ε σ τ (⟨μ, h, h'⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨g μ, hR h, hS h'⟩
  · exact Or.inr ⟨rfl, hR h⟩

private theorem maps_power {g : State Var Val → State Var Val} {R S : Semantics Var Val}
    (h : MapsRuns g R S) (n : ℕ) : MapsRuns g (power R n) (power S n) := by
  induction n with
  | zero => rintro ε σ τ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | succ n ih => exact maps_sequence h ih

-- Append a final execution to a normally terminating finite power.
private theorem power_snoc {R : Semantics Var Val} {ε σ μ τ} (n : ℕ)
    (h : power R n .ok σ μ) (last : R ε μ τ) : power R (n + 1) ε σ τ := by
  induction n generalizing σ with
  | zero =>
    obtain ⟨_, rfl⟩ := h
    cases ε with
    | ok => exact Or.inl ⟨τ, last, rfl, rfl⟩
    | er => exact Or.inr ⟨rfl, last⟩
  | succ n ih =>
    obtain ⟨ν, hν, hμ⟩ | ⟨he, _⟩ := h
    · exact Or.inl ⟨ν, hν, ih hμ⟩
    · contradiction

private abbrev Preserves {α : Type*} (R : Semantics Var Val) (F : State Var Val → α) :=
  ∀ ⦃ε σ τ⦄, R ε σ τ → F σ = F τ

private theorem preserves_sequence {α : Type*} {F : State Var Val → α} {R S : Semantics Var Val}
    (hR : Preserves R F) (hS : Preserves S F) : Preserves (sequence R S) F := by
  rintro ε σ τ (⟨μ, h, h'⟩ | ⟨rfl, h⟩)
  · exact (hR h).trans (hS h')
  · exact hR h

private theorem preserves_power {α : Type*} {F : State Var Val → α} {R : Semantics Var Val}
    (h : Preserves R F) (n : ℕ) : Preserves (power R n) F := by
  induction n with
  | zero => rintro ε σ τ ⟨_, rfl⟩; rfl
  | succ n ih => exact preserves_sequence h ih

-- In a local block the observable sees the restored value, not the value used by the body.
private theorem denote_preserves {α : Type*} (C : Command Var Val) (F : State Var Val → α)
    (hF : ∀ x ∈ C.assigned, ∀ σ v, F (update σ x v) = F σ) : Preserves C.denote F := by
  classical
  induction C generalizing F with
  | skip | error => rintro ε σ τ ⟨_, rfl⟩; rfl
  | assume => rintro ε σ τ ⟨_, rfl, _⟩; rfl
  | assign x e => rintro ε σ τ ⟨_, rfl⟩; exact (hF x rfl σ _).symm
  | nondet x => rintro ε σ τ ⟨_, v, rfl⟩; exact (hF x rfl σ v).symm
  | seq C D ihC ihD =>
    exact preserves_sequence (ihC F fun x hx => hF x (Or.inl hx))
      (ihD F fun x hx => hF x (Or.inr hx))
  | choice C D ihC ihD =>
    rintro ε σ τ (h | h)
    · exact ihC F (fun x hx => hF x (Or.inl hx)) h
    · exact ihD F (fun x hx => hF x (Or.inr hx)) h
  | star C ih =>
    rintro ε σ τ ⟨n, hn⟩
    exact preserves_power (ih F hF) n hn
  | localVar x C ih =>
    rintro ε σ τ ⟨σ₀, τ₀, v, h, rfl, rfl⟩
    apply ih (fun s => F (update s x v)) _ h
    intro y hy s w
    by_cases he : y = x
    · subst y
      simp [update]
    · simpa only [update, Function.update_comm he] using
        hF y ⟨hy, he⟩ (update s x v) w

private theorem assigned_subset_free (C : Command Var Val) : C.assigned ⊆ C.freeVars := by
  induction C with
  | skip | error | nondet => exact fun _ h => h
  | assume => exact Set.empty_subset _
  | assign => exact Set.subset_union_left
  | localVar x C ih => exact fun _ h => ⟨ih h.1, h.2⟩
  | seq C D ihC ihD | choice C D ihC ihD => exact Set.union_subset_union ihC ihD
  | star C ih => exact ih

private theorem unchanged_coordinate {C : Command Var Val} {x : Var} (hx : x ∉ C.freeVars)
    {ε σ τ} (h : C.denote ε σ τ) : σ x = τ x := by
  classical
  apply denote_preserves C (fun s => s x) _ h
  intro y hy s v
  have hxy : x ≠ y := fun he => hx (he ▸ assigned_subset_free C hy)
  exact Function.update_of_ne hxy v s

private theorem eval_update (e : Expr Var Val) {x : Var} (hx : x ∉ e.freeVars)
    (σ : State Var Val) (v : Val) : e.eval (update σ x v) = e.eval σ := by
  classical
  apply eval_congr
  intro y hy
  have hyx : y ≠ x := fun he => hx (he ▸ hy)
  simp [update, hyx]

private theorem piecewise_update {T : Set Var} [∀ x, Decidable (x ∈ T)] {x : Var} (hx : x ∈ T)
    (σ ρ : State Var Val) (v : Val) :
    T.piecewise (update σ x v) ρ = update (T.piecewise σ ρ) x v := by
  funext z
  by_cases hz : z = x
  · subst z
    simp [update, hx]
  · by_cases hzT : z ∈ T <;> simp [update, hz, hzT]

/-- **Overwriting variables that a command does not mention.** Let `T` be a set of variables
containing every free variable of the command `C`, and let `ρ` be any state. If `C` has an
execution with outcome `ε` from `σ` to `τ`, then it also has one between the two states obtained
from `σ` and `τ` by giving every variable outside `T` its value in `ρ`. -/
public theorem denote_piecewise (C : Command Var Val) {T : Set Var} [∀ x, Decidable (x ∈ T)]
    (hT : C.freeVars ⊆ T) (ρ : State Var Val) {ε : Outcome} {σ τ : State Var Val}
    (h : C.denote ε σ τ) : C.denote ε (T.piecewise σ ρ) (T.piecewise τ ρ) := by
  classical
  suffices key : ∀ (T : Set Var) [∀ x, Decidable (x ∈ T)], C.freeVars ⊆ T →
      MapsRuns (fun s => T.piecewise s ρ) C.denote C.denote from key T hT h
  clear h hT
  have heval (e : Expr Var Val) (T : Set Var) [∀ x, Decidable (x ∈ T)] (he : e.freeVars ⊆ T)
      (s : State Var Val) : e.eval (T.piecewise s ρ) = e.eval s :=
    eval_congr e fun x hx => Set.piecewise_eq_of_mem _ _ _ (he hx)
  induction C with
  | skip | error => rintro T _ - ε σ τ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | assume B =>
    rintro T _ hT ε σ τ ⟨rfl, rfl, ht⟩
    refine ⟨rfl, rfl, ?_⟩
    unfold Test.eval at ht ⊢
    simpa only [fun i => heval (B.args i) T (fun x hx => hT ⟨i, hx⟩) τ] using ht
  | assign x e =>
    rintro T _ hT ε σ τ ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [heval e T fun x hx => hT (Or.inr hx)]
    exact piecewise_update (hT (Or.inl rfl)) ..
  | nondet x =>
    rintro T _ hT ε σ τ ⟨rfl, v, rfl⟩
    exact ⟨rfl, v, piecewise_update (hT rfl) ..⟩
  | seq C D ihC ihD =>
    exact fun T _ hT => maps_sequence (ihC T fun x hx => hT (Or.inl hx))
      (ihD T fun x hx => hT (Or.inr hx))
  | choice C D ihC ihD =>
    rintro T _ hT ε σ τ (h | h)
    · exact Or.inl (ihC T (fun x hx => hT (Or.inl hx)) h)
    · exact Or.inr (ihD T (fun x hx => hT (Or.inr hx)) h)
  | star C ih =>
    rintro T _ hT ε σ τ ⟨n, h⟩
    exact ⟨n, maps_power (ih T hT) n h⟩
  | localVar x C ih =>
    -- The body may also mention the local variable, whose restored value is itself overwritten.
    rintro T _ hT ε σ τ ⟨σ₀, τ₀, v, h, rfl, rfl⟩
    have hup (s : State Var Val) : T.piecewise (update s x v) ρ =
        update ((insert x T).piecewise s ρ) x (T.piecewise (fun _ => v) ρ x) := by
      funext z
      by_cases hz : z = x
      · subst z
        by_cases hx : x ∈ T <;> simp [update, hx]
      · by_cases hzT : z ∈ T <;> simp [update, hz, hzT]
    have hbody : C.freeVars ⊆ insert x T :=
      fun z hz => or_iff_not_imp_left.mpr fun hne => hT ⟨hz, hne⟩
    exact ⟨_, _, _, ih _ hbody h, hup σ₀, hup τ₀⟩

-- A free-variable side condition permits the same update at both ends of an execution.
private theorem denote_update (C : Command Var Val) {x : Var} (hx : x ∉ C.freeVars) (v : Val) :
    MapsRuns (fun s => update s x v) C.denote C.denote := by
  classical
  have hup (s : State Var Val) : update s x v = Set.piecewise {x}ᶜ s fun _ => v := by
    rw [Set.piecewise_compl, Set.piecewise_singleton]
    rfl
  intro ε σ τ h
  simp only [hup]
  have hT : C.freeVars ⊆ {x}ᶜ := fun y hy he => hx (Set.mem_singleton_iff.mp he ▸ hy)
  exact denote_piecewise C hT _ h

-- A bijective change of coordinates preserves and reflects intermediate-state witnesses.
private abbrev Reindexes (g : State Var Val ≃ State Var Val) (R' R : Semantics Var Val) :=
  ∀ ε σ τ, R' ε σ τ ↔ R ε (g σ) (g τ)

private theorem reindex_sequence {g : State Var Val ≃ State Var Val} {R' R S' S : Semantics Var Val}
    (hR : Reindexes g R' R) (hS : Reindexes g S' S) :
    Reindexes g (sequence R' S') (sequence R S) := by
  intro ε σ τ
  unfold sequence
  rw [g.surjective.exists (p := fun μ => R .ok (g σ) μ ∧ S ε μ (g τ))]
  simp only [hR, hS]

private theorem reindex_power {g : State Var Val ≃ State Var Val} {R' R : Semantics Var Val}
    (h : Reindexes g R' R) (n : ℕ) : Reindexes g (power R' n) (power R n) := by
  induction n with
  | zero => simp [Reindexes, power, unitSemantics]
  | succ n ih => exact reindex_sequence h ih

/-- **Renaming by a permutation of the variables.** Let `π` be a permutation of the variables.
The command obtained from `C` by renaming every variable `x`, bound ones included, to `π x` has an
execution with outcome `ε` from `σ` to `τ` exactly when `C` has one from `σ ∘ π` to `τ ∘ π`. -/
public theorem denote_rename (C : Command Var Val) (π : Var ≃ Var) (ε : Outcome)
    (σ τ : State Var Val) :
    (C.rename π).denote ε σ τ ↔ C.denote ε (σ ∘ π) (τ ∘ π) := by
  classical
  let g : State Var Val ≃ State Var Val := π.symm.arrowCongr (Equiv.refl Val)
  have hup (s : State Var Val) (x : Var) (v : Val) : g (update s (π x) v) = update (g s) x v := by
    change Function.update s (π x) v ∘ π = Function.update (s ∘ π) x v
    rw [Function.update_comp_equiv, π.symm_apply_apply]
  change (C.rename π).denote ε σ τ ↔ C.denote ε (g σ) (g τ)
  induction C generalizing ε σ τ with
  | skip | error => simp [Command.rename, Command.denote, unitSemantics]
  | assume B =>
    simp only [Command.rename, Command.denote, Test.rename, Test.eval, eval_rename,
      g.injective.eq_iff]
    rfl
  | assign x e =>
    change (_ ∧ τ = update σ (π x) ((e.rename π).eval σ)) ↔
      (_ ∧ g τ = update (g σ) x (e.eval (g σ)))
    rw [← hup, g.injective.eq_iff, eval_rename]
    rfl
  | nondet x =>
    change (_ ∧ ∃ v, τ = update σ (π x) v) ↔ (_ ∧ ∃ v, g τ = update (g σ) x v)
    simp only [← hup, g.injective.eq_iff]
  | seq C D ihC ihD => exact reindex_sequence ihC ihD ε σ τ
  | choice C D ihC ihD => exact or_congr (ihC ..) (ihD ..)
  | star C ih => exact exists_congr fun n => reindex_power ih n ε σ τ
  | localVar x C ih =>
    simp only [Command.rename, Command.denote]
    rw [g.surjective.exists₂ (p := fun a b => ∃ v, C.denote ε a b ∧
      g σ = update a x v ∧ g τ = update b x v)]
    simp only [ih, ← hup, g.injective.eq_iff]

private theorem valid_assign (p : Assertion Var Val) (x y : Var) (e : Expr Var Val)
    (hyx : y ≠ x) (hp : Fresh p y) (he : y ∉ e.freeVars) :
    Valid p (.assign x e) .ok (assignmentPost p x y e) := by
  classical
  rintro τ ⟨v, hpre, hval⟩
  change update (update τ y v) x ((update τ y v) y) ∈ p at hpre
  change (update τ y v) x = e.eval (update (update τ y v) x ((update τ y v) y)) at hval
  have hstate : update (update τ y v) x ((update τ y v) y) = update (update τ x v) y v := by
    simp only [update, Function.update_self, Function.update_comm hyx]
  rw [hstate] at hpre hval
  rw [eval_update e he] at hval
  have hv : τ x = e.eval (update τ x v) := by simpa [update, hyx.symm] using hval
  refine ⟨update τ x v, (hp _ _).mp hpre, rfl, ?_⟩
  rw [← hv]
  simp [update]

private theorem valid_substitute_expr {p q : Assertion Var Val} {C : Command Var Val} {ε}
    (x : Var) (e : Expr Var Val) (h : Valid p C ε q) (hx : x ∉ C.freeVars)
    (he : ∀ y ∈ e.freeVars, y ∉ C.freeVars) :
    Valid (substitute p x e) C ε (substitute q x e) := by
  classical
  intro τ hτ
  obtain ⟨σ, hp, hr⟩ := h (update τ x (e.eval τ)) hτ
  have hval : σ x = e.eval τ := by simpa [update] using unchanged_coordinate hx hr
  have run : C.denote ε (update σ x (τ x)) τ := by
    simpa only [update, Function.update_idem, Function.update_eq_self] using
      denote_update C hx (τ x) hr
  have hev := eval_congr e fun y hy => unchanged_coordinate (he y hy) run
  refine ⟨_, ?_, run⟩
  change update (update σ x (τ x)) x (e.eval (update σ x (τ x))) ∈ p
  rw [hev, ← hval]
  simpa only [update, Function.update_idem, Function.update_eq_self] using hp

private theorem comp_swap_updates (s : State Var Val) (x y : Var) :
    s ∘ swap x y = update (update s x (s y)) y (s x) := by
  classical
  unfold swap update
  rw [Equiv.swap_comm x y]
  exact Equiv.comp_swap_eq_update y x s

private theorem fresh_swap {p : Assertion Var Val} {x y : Var} (hy : Fresh p y)
    (s : State Var Val) : s ∘ swap x y ∈ p ↔ s ∈ substitute p x (.var y) := by
  rw [comp_swap_updates]
  exact hy _ _

private theorem valid_substitute_var {p q : Assertion Var Val} {C : Command Var Val} {ε}
    (x y : Var) (h : Valid p C ε q) (hp : Fresh p y) (hq : Fresh q y) :
    Valid (substitute p x (.var y)) (C.rename (swap x y)) ε (substitute q x (.var y)) := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, hr⟩ := h _ ((fresh_swap hq τ).mpr hτ)
  have hback : (σ ∘ swap x y) ∘ swap x y = σ := by
    funext z
    simp [Function.comp_apply, swap]
  refine ⟨σ ∘ swap x y, (fresh_swap hp _).mp (by rwa [hback]), ?_⟩
  apply (denote_rename C (Equiv.swap x y) ..).mpr
  change C.denote ε ((σ ∘ swap x y) ∘ swap x y) (τ ∘ swap x y)
  rwa [hback]

private theorem restore_swap (s : State Var Val) {x y : Var} (hxy : x ≠ y) (v : Val) :
    update (update (s ∘ swap x y) y v) x (s x) = update s y v := by
  classical
  rw [comp_swap_updates]
  simp only [update, Function.update_idem]
  rw [Function.update_comm hxy.symm, Function.update_idem, Function.update_eq_self]

private theorem valid_local {p q : Assertion Var Val} {C : Command Var Val} {ε} (x y : Var)
    (hp : Fresh p y) (hy : y ∉ C.freeVars) (h : Valid p (C.rename (swap x y)) ε q) :
    Valid p (.localVar x C) ε (existsVar y q) := by
  classical
  rintro τ ⟨w, hτ⟩
  let t := update τ y w
  obtain ⟨σ, hσ, hrs⟩ := h t hτ
  have hr : C.denote ε (σ ∘ swap x y) (t ∘ swap x y) :=
    (denote_rename C (Equiv.swap x y) ..).mp hrs
  by_cases he : x = y
  · subst y
    have run : C.denote ε σ t := by simpa [swap] using hr
    exact ⟨update σ x (τ x), (hp _ _).mpr hσ, σ, t, τ x, run, rfl, by simp [t, update]⟩
  · have hval : σ x = t x := by simpa [swap] using unchanged_coordinate hy hr
    have ht : t x = τ x := by simp [t, update, he]
    refine ⟨update σ y (τ y), (hp _ _).mpr hσ, _, _, τ x, denote_update C hy (τ y) hr, ?_, ?_⟩
    · rw [← ht, ← hval, restore_swap σ he]
    · rw [← ht, restore_swap t he]
      simp [t, update]

private theorem valid_star_family (p : ℕ → Assertion Var Val) (C : Command Var Val)
    (step : ∀ n, Valid (p n) C .ok (p (n + 1))) :
    Valid (p 0) (.star C) .ok {σ | ∃ n, σ ∈ p n} := by
  rintro τ ⟨n, hn⟩
  suffices ∃ σ ∈ p 0, power C.denote n .ok σ τ by
    obtain ⟨σ, hp, h⟩ := this
    exact ⟨σ, hp, n, h⟩
  induction n generalizing τ with
  | zero => exact ⟨τ, hn, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨μ, hμ, last⟩ := step n τ hn
    obtain ⟨σ, hp, hr⟩ := ih μ hμ
    exact ⟨σ, hp, power_snoc n hr last⟩

public section

/-- **Soundness of incorrectness logic.** Every triple derivable using all the axioms
and rules in `Derivable` is true for the independent normal/error relations `Command.denote`:
every state in its postcondition is reachable, with the indicated outcome, from some state
in its precondition. Assertions are arbitrary subsets of `Var → Val`; both outcomes and all
command constructs, including local blocks and finite iteration, are covered.

The fresh old-value variable in deterministic assignment is distinct from the assigned
variable. Free-variable renaming uses a transposition of names, including local binders.
Expression substitution uses the side condition that its variables and the substituted
variable are absent from the command's free variables.

P. W. O'Hearn, "Incorrectness logic", *Proceedings of the ACM on Programming Languages*
4(POPL), Article 10 (2020), Figures 2–4, Definitions 1 and 4, Lemma 3 and Theorem 5.
DOI: 10.1145/3371078. -/
theorem derivable_sound {Var Val : Type*} (p : Assertion Var Val)
    (C : Command Var Val) (ε : Outcome) (q : Assertion Var Val)
    (h : Derivable p C ε q) : Valid p C ε q := by
  induction h with
  | empty | skipEr | errorOk | assumeEr | assignEr | nondetEr => exact fun _ ht => False.elim ht
  | consequence _ hpre hpost ih =>
    intro τ ht
    obtain ⟨σ, hp, hr⟩ := ih τ (hpost ht)
    exact ⟨σ, hpre hp, hr⟩
  | disjunction _ _ ih₁ ih₂ =>
    rintro τ (hτ | hτ)
    · obtain ⟨σ, hp, hr⟩ := ih₁ τ hτ
      exact ⟨σ, Or.inl hp, hr⟩
    · obtain ⟨σ, hp, hr⟩ := ih₂ τ hτ
      exact ⟨σ, Or.inr hp, hr⟩
  | skipOk | errorEr => exact fun τ ht => ⟨τ, ht, rfl, rfl⟩
  | assumeOk => exact fun τ ht => ⟨τ, ht.1, rfl, rfl, ht.2⟩
  | seqEr _ ih =>
    intro τ ht
    obtain ⟨σ, hp, hr⟩ := ih τ ht
    exact ⟨σ, hp, Or.inr ⟨rfl, hr⟩⟩
  | seq _ _ ihC ihD =>
    intro τ ht
    obtain ⟨μ, hμ, hD⟩ := ihD τ ht
    obtain ⟨σ, hp, hC⟩ := ihC μ hμ
    exact ⟨σ, hp, Or.inl ⟨μ, hC, hD⟩⟩
  | choiceLeft _ ih =>
    intro τ ht
    obtain ⟨σ, hp, hr⟩ := ih τ ht
    exact ⟨σ, hp, Or.inl hr⟩
  | choiceRight _ ih =>
    intro τ ht
    obtain ⟨σ, hp, hr⟩ := ih τ ht
    exact ⟨σ, hp, Or.inr hr⟩
  | starZero => exact fun τ ht => ⟨τ, ht, 0, rfl, rfl⟩
  | starStep _ ih =>
    intro τ ht
    obtain ⟨σ, hp, (⟨μ, ⟨n, hn⟩, last⟩ | ⟨rfl, hr⟩)⟩ := ih τ ht
    · exact ⟨σ, hp, n + 1, power_snoc n hn last⟩
    · exact ⟨σ, hp, hr⟩
  | starFamily p C _ ih => exact valid_star_family p C ih
  | assignOk p x y e hyx hp he => exact valid_assign p x y e hyx hp he
  | nondetOk p x =>
    rintro τ ⟨v, hp⟩
    exact ⟨update τ x v, hp, rfl, τ x, by simp [update]⟩
  | constancy f _ hf ih =>
    intro τ ht
    obtain ⟨σ, hp, hr⟩ := ih τ ht.1
    have hmem := denote_preserves _ (fun s => s ∈ f) (fun x hx s v => propext (hf x hx s v)) hr
    exact ⟨σ, ⟨hp, hmem.mpr ht.2⟩, hr⟩
  | localVar x y hp hy _ ih => exact valid_local x y hp hy ih
  | substituteExpr x e _ hx he ih => exact valid_substitute_expr x e ih hx he
  | substituteVar x y _ hp _ hq ih => exact valid_substitute_var x y ih hp hq

end

end IncorrectnessLogic
