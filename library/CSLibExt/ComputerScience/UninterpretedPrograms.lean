/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.UninterpretedPrograms

/-!
# Verification of uninterpreted programs

`UninterpretedPrograms.Feasible` records the interpreted constraints of an execution.
`UninterpretedPrograms.Correct` quantifies feasible complete executions in nonempty models,
and `UninterpretedPrograms.NoFeasibleExecution` excludes all such executions.

The private `UninterpretedPrograms.conditionHolds` interprets a single guard.
`UninterpretedPrograms.feasible_prefix` restricts feasibility to a prefix,
`UninterpretedPrograms.feasible_assume` characterizes an appended assume, and
`UninterpretedPrograms.computed_assume` preserves its symbolic state.
`UninterpretedPrograms.Guards` checks a trace in a fixed state;
`UninterpretedPrograms.guards_append` splits these checks and
`UninterpretedPrograms.feasible_guards` relates them to feasibility for traces of assumes.
`UninterpretedPrograms.test_only_assumes` preserves this restriction through compiled tests,
and `UninterpretedPrograms.test_guards` characterizes their selected continuation.
`UninterpretedPrograms.violation_test_guards` identifies failing postconditions and
`UninterpretedPrograms.violation_test_feasible` characterizes their feasible test extensions.

## Main results

`UninterpretedPrograms.verificationProblem_falsePostcondition` reduces correctness to the
absence of feasible complete executions of the violation program.

The definitions follow Mathur, Madhusudan and Viswanathan, arXiv:1811.00192v4, §§2–3.
-/

@[expose] public section

universe u v w

namespace UninterpretedPrograms

def Feasible {V : Type v} (S : Signature.{u, v} V) (M : Type w)
    [S.language.Structure M] (ρ : List (Letter S)) : Prop :=
  (∀ p ∈ equalityAssumptions S ρ, evaluate S (M := M) p.1 = evaluate S (M := M) p.2) ∧
    (∀ p ∈ disequalityAssumptions S ρ,
      evaluate S (M := M) p.1 ≠ evaluate S (M := M) p.2)

def Correct {V : Type v} (S : Signature.{u, v} V) (s : Program S)
    (φ : Postcondition V) : Prop :=
  ∀ (M : Type w) [Nonempty M] [S.language.Structure M],
    ∀ ρ ∈ executions S s, Feasible S M ρ →
      φ.Holds (fun x => evaluate S (M := M) (computed S ρ x))

def NoFeasibleExecution {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ (M : Type w) [Nonempty M] [S.language.Structure M],
    ∀ ρ ∈ executions S s, ¬ Feasible S M ρ

private def conditionHolds {V : Type v} {M : Type w} (state : V → M) :
    Condition V → Prop
  | .equal x y => state x = state y
  | .different x y => state x ≠ state y

private theorem feasible_prefix {V : Type v} (S : Signature.{u, v} V) (M : Type w)
    [S.language.Structure M] {ρ τ : List (Letter S)} (h : ρ.IsPrefix τ)
    (hf : Feasible S M τ) : Feasible S M ρ := by
  constructor
  · rintro p ⟨σ, x, y, hp, rfl⟩
    exact hf.1 _ ⟨σ, x, y, hp.trans h, rfl⟩
  · rintro p ⟨σ, x, y, hp, rfl⟩
    exact hf.2 _ ⟨σ, x, y, hp.trans h, rfl⟩

private theorem feasible_assume {V : Type v} (S : Signature.{u, v} V) (M : Type w)
    [S.language.Structure M] (ρ : List (Letter S)) (c : Condition V) :
    Feasible S M (ρ ++ [.assume c]) ↔ Feasible S M ρ ∧
      conditionHolds (fun x => evaluate S (M := M) (computed S ρ x)) c := by
  constructor
  · intro h
    refine ⟨feasible_prefix S M (List.prefix_append _ _) h, ?_⟩
    cases c with
    | equal x y => exact h.1 _ ⟨ρ, x, y, List.prefix_rfl, rfl⟩
    | different x y => exact h.2 _ ⟨ρ, x, y, List.prefix_rfl, rfl⟩
  · rintro ⟨hf, hc⟩
    constructor
    · rintro p ⟨σ, x, y, hp, rfl⟩
      rcases List.prefix_concat_iff.mp hp with he | hp
      · obtain ⟨rfl, hs⟩ := List.append_inj' he rfl
        cases c with
        | equal a b =>
          simp only [List.singleton_inj, Letter.assume.injEq, Condition.equal.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact hc
        | different a b => cases hs
      · exact hf.1 _ ⟨σ, x, y, hp, rfl⟩
    · rintro p ⟨σ, x, y, hp, rfl⟩
      rcases List.prefix_concat_iff.mp hp with he | hp
      · obtain ⟨rfl, hs⟩ := List.append_inj' he rfl
        cases c with
        | equal a b => cases hs
        | different a b =>
          simp only [List.singleton_inj, Letter.assume.injEq, Condition.different.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact hc
      · exact hf.2 _ ⟨σ, x, y, hp, rfl⟩

private theorem computed_assume {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) (c : Condition V) :
    computed S (ρ ++ [.assume c]) = computed S ρ := by
  simp [computed, List.foldl_append, step]

private def Guards {V : Type v} {M : Type w} {S : Signature.{u, v} V}
    (state : V → M) (τ : List (Letter S)) : Prop :=
  ∀ l ∈ τ, match l with
    | .assume c => conditionHolds state c
    | _ => False

private theorem guards_append {V : Type v} {M : Type w} {S : Signature.{u, v} V}
    (state : V → M) (ρ τ : List (Letter S)) :
    Guards state (ρ ++ τ) ↔ Guards state ρ ∧ Guards state τ := by
  simp only [Guards, List.forall_mem_append]

private theorem feasible_guards {V : Type v} (S : Signature.{u, v} V) (M : Type w)
    [S.language.Structure M] (ρ τ : List (Letter S))
    (hp : ∀ l ∈ τ, ∃ c, l = Letter.assume c) :
    Feasible S M (ρ ++ τ) ↔ Feasible S M ρ ∧
      Guards (fun x => evaluate S (M := M) (computed S ρ x)) τ := by
  induction τ generalizing ρ with
  | nil => simp [Guards]
  | cons l τ ih =>
    obtain ⟨c, rfl⟩ := hp l (by simp)
    have ht : ∀ l ∈ τ, ∃ c, l = Letter.assume c := fun l hl => hp l (by simp [hl])
    rw [← List.singleton_append, ← List.append_assoc, ih _ ht, feasible_assume,
      computed_assume]
    simp [Guards, and_assoc]

private theorem test_only_assumes {V : Type v} (S : Signature.{u, v} V)
    (φ : Postcondition V) (yes no : Program S)
    (hy : ∀ τ ∈ executions S yes, ∀ l ∈ τ, ∃ c, l = Letter.assume c)
    (hn : ∀ τ ∈ executions S no, ∀ l ∈ τ, ∃ c, l = Letter.assume c) :
    ∀ τ ∈ executions S (testPostcondition S φ yes no),
      ∀ l ∈ τ, ∃ c, l = Letter.assume c := by
  induction φ generalizing yes no with
  | equal x y =>
    intro τ hτ l hl
    rcases (Language.mem_add _ _ _).mp hτ with hτ | hτ
    · obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hτ
      have ha : a = [.assume (.equal x y)] := ha
      subst a
      rcases List.mem_append.mp hl with hl | hl
      · exact ⟨.equal x y, by simpa using hl⟩
      · exact hy b hb l hl
    · obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hτ
      have ha : a = [.assume (.different x y)] := ha
      subst a
      rcases List.mem_append.mp hl with hl | hl
      · exact ⟨.different x y, by simpa [Condition.negate] using hl⟩
      · exact hn b hb l hl
  | disj φ ψ ihφ ihψ => exact ihφ yes _ hy (ihψ yes no hy hn)
  | neg φ ih => exact ih no yes hn hy

private theorem test_guards {V : Type v} {M : Type w} (S : Signature.{u, v} V)
    (state : V → M) (φ : Postcondition V) (yes no : Program S) :
    (∃ τ ∈ executions S (testPostcondition S φ yes no), Guards state τ) ↔
      (φ.Holds state ∧ ∃ τ ∈ executions S yes, Guards state τ) ∨
      (¬ φ.Holds state ∧ ∃ τ ∈ executions S no, Guards state τ) := by
  classical
  induction φ generalizing yes no with
  | equal x y =>
    constructor
    · rintro ⟨τ, hτ, hg⟩
      rcases (Language.mem_add _ _ _).mp hτ with hτ | hτ
      · obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hτ
        have ha : a = [.assume (.equal x y)] := ha
        subst a
        obtain ⟨hc, hg⟩ := (guards_append state _ _).mp hg
        exact Or.inl ⟨by simpa [Guards, conditionHolds, Postcondition.Holds] using hc,
          b, hb, hg⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hτ
        have ha : a = [.assume (.different x y)] := ha
        subst a
        obtain ⟨hc, hg⟩ := (guards_append state _ _).mp hg
        exact Or.inr ⟨by simpa [Guards, conditionHolds, Condition.negate,
          Postcondition.Holds] using hc, b, hb, hg⟩
    · rintro (⟨hc, b, hb, hg⟩ | ⟨hc, b, hb, hg⟩)
      · refine ⟨[.assume (.equal x y)] ++ b, ?_, ?_⟩
        · apply (Language.mem_add _ _ _).mpr
          exact Or.inl (Language.append_mem_mul rfl hb)
        · exact (guards_append state _ _).mpr
            ⟨by simpa [Guards, conditionHolds, Postcondition.Holds] using hc, hg⟩
      · refine ⟨[.assume (.different x y)] ++ b, ?_, ?_⟩
        · apply (Language.mem_add _ _ _).mpr
          exact Or.inr (Language.append_mem_mul rfl hb)
        · exact (guards_append state _ _).mpr
            ⟨by simpa [Guards, conditionHolds, Postcondition.Holds] using hc, hg⟩
  | disj φ ψ ihφ ihψ =>
    rw [testPostcondition, ihφ, ihψ]
    simp only [Postcondition.Holds]
    by_cases hφ : φ.Holds state <;> simp [hφ]
  | neg φ ih =>
    rw [testPostcondition, ih]
    simp only [Postcondition.Holds]
    simp only [not_not, or_comm]

private theorem violation_test_guards {V : Type v} {M : Type w}
    (S : Signature.{u, v} V) (state : V → M) (φ : Postcondition V) :
    (∃ τ ∈ executions S (testPostcondition S (.neg φ) .skip
      (.assume (.different φ.firstVariable φ.firstVariable))), Guards state τ) ↔
      ¬ φ.Holds state := by
  rw [test_guards]
  have hy : (∃ τ ∈ executions S (.skip : Program S), Guards state τ) :=
    ⟨[], rfl, by simp [Guards]⟩
  have hn : ¬ ∃ τ ∈ executions S
      (.assume (.different φ.firstVariable φ.firstVariable)), Guards state τ := by
    rintro ⟨τ, hτ, hg⟩
    have hτ : τ = [.assume (.different φ.firstVariable φ.firstVariable)] := hτ
    subst τ
    simp [Guards, conditionHolds] at hg
  simp only [Postcondition.Holds, hn, hy, and_true, and_false, or_false]

private theorem violation_test_feasible {V : Type v} (S : Signature.{u, v} V)
    (M : Type w) [S.language.Structure M] (ρ : List (Letter S)) (φ : Postcondition V) :
    (∃ τ ∈ executions S (testPostcondition S (.neg φ) .skip
      (.assume (.different φ.firstVariable φ.firstVariable))), Feasible S M (ρ ++ τ)) ↔
      Feasible S M ρ ∧ ¬ φ.Holds (fun x => evaluate S (M := M) (computed S ρ x)) := by
  have hy : ∀ τ ∈ executions S (.skip : Program S),
      ∀ l ∈ τ, ∃ c, l = Letter.assume c := by
    intro τ hτ
    have hτ : τ = [] := hτ
    subst τ
    simp
  have hn : ∀ τ ∈ executions S
      (.assume (.different φ.firstVariable φ.firstVariable)),
      ∀ l ∈ τ, ∃ c, l = Letter.assume c := by
    intro τ hτ l hl
    have hτ : τ = [.assume (.different φ.firstVariable φ.firstVariable)] := hτ
    subst τ
    exact ⟨.different φ.firstVariable φ.firstVariable, by simpa using hl⟩
  have hp := test_only_assumes S (.neg φ) _ _ hy hn
  constructor
  · rintro ⟨τ, hτ, hf⟩
    obtain ⟨hf, hg⟩ := (feasible_guards S M ρ τ (hp τ hτ)).mp hf
    exact ⟨hf, (violation_test_guards S _ φ).mp ⟨τ, hτ, hg⟩⟩
  · rintro ⟨hf, hφ⟩
    obtain ⟨τ, hτ, hg⟩ := (violation_test_guards S _ φ).mpr hφ
    exact ⟨τ, hτ, (feasible_guards S M ρ τ (hp τ hτ)).mpr ⟨hf, hg⟩⟩

/-- **Uninterpreted programs and their verification problem.** Over an arbitrary ambient variable
type `V`, an algebraic signature supplies distinct initial-value constants; each concrete program
and postcondition uses finitely many variables, and `φ.firstVariable` supplies a variable for the
impossible branch. Assignments use positive-arity functions, with direct constant assignments
eliminated. The while syntax, complete execution languages and their prefixes, symbolic terms and
historical terms, pre-assume equality and disequality pairs and equality Boolean postconditions
come from `CSLibExt.Computability.UninterpretedPrograms`; this module defines feasibility in
nonempty data models (`Feasible`), correctness (`Correct`) and the absence of feasible complete
executions (`NoFeasibleExecution`). Correctness quantifies all feasible complete executions,
without a coherence restriction.

Verification reduces to the false postcondition: append a test for the negated postcondition;
the original program is correct exactly when the resulting program has no complete execution
feasible in any data model. Nonempty universes are the standard first-order model convention;
no nonemptiness or finiteness assumption on `V` is needed, since a postcondition itself contains
a variable. All definitions and the statement are universe-polymorphic.

Source: Umang Mathur, P. Madhusudan and Mahesh Viswanathan, *Decidable verification of
uninterpreted programs*, Proc. ACM Program. Lang. 3 (POPL), 2019,
https://doi.org/10.1145/3290359; arXiv:1811.00192v4, §§2–3.
The source fixes a finite ambient variable set $V$ (§§2.2–2.3, Definitions 1 and 4); the
extension of this reduction to an arbitrary ambient variable type `V` is derived here. -/
public theorem verificationProblem_falsePostcondition {V : Type v}
    (S : Signature.{u, v} V) (s : Program S) (φ : Postcondition V) :
    Correct.{u, v, w} S s φ ↔ NoFeasibleExecution.{u, v, w} S (violationProgram S s φ)
    := by
  classical
  constructor
  · intro h M _ _ σ hσ hf
    obtain ⟨ρ, hρ, τ, hτ, rfl⟩ := Language.mem_mul.mp hσ
    have ht := (violation_test_feasible S M ρ φ).mp ⟨τ, hτ, hf⟩
    exact ht.2 (h M ρ hρ ht.1)
  · intro h M _ _ ρ hρ hf
    by_contra hφ
    obtain ⟨τ, hτ, hf⟩ := (violation_test_feasible S M ρ φ).mpr ⟨hf, hφ⟩
    exact h M (ρ ++ τ) (Language.append_mem_mul hρ hτ) hf

/-- **Congruence closure of the equality assumes.** The least equivalence compatible with
every function symbol and containing prior equalities. -/
def Congruent {V : Type v} (S : Signature.{u, v} V) (σ : List (Letter S))
    (t t' : GroundTerm S) : Prop :=
  ∀ R : Setoid (GroundTerm S),
    (∀ (n : Nat) (f : S.language.Functions n) (a b : Fin n → GroundTerm S),
      (∀ i, R (a i) (b i)) → R (.func f a) (.func f b)) →
    (∀ p ∈ equalityAssumptions S σ, R p.1 p.2) → R t t'

inductive Subterm {V : Type v} (S : Signature.{u, v} V) :
    GroundTerm S → GroundTerm S → Prop where
  | refl (t : GroundTerm S) : Subterm S t t
  | argument {n : Nat} (f : S.language.Functions n) (args : Fin n → GroundTerm S)
      (i : Fin n) (t : GroundTerm S) : Subterm S t (args i) → Subterm S t (.func f args)

def SupertermModulo {V : Type v} (S : Signature.{u, v} V) (σ : List (Letter S))
    (t super : GroundTerm S) : Prop :=
  ∃ a b, Congruent S σ t a ∧ Congruent S σ super b ∧ Subterm S a b

def Memoizing {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  ∀ (σ : List (Letter S)) (x : V) (n : Nat)
    (f : S.language.Functions (n + 1)) (args : Fin (n + 1) → V),
    (σ ++ [Letter.apply (S := S) x f args]).IsPrefix ρ →
    let t : GroundTerm S := .func f (fun i => computed S σ (args i))
    (∃ t' ∈ terms S σ, Congruent S σ t t') →
      ∃ y, Congruent S σ (computed S σ y) t

def EarlyAssumes {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  ∀ (σ : List (Letter S)) (x y : V),
    (σ ++ [Letter.assume (S := S) (.equal x y)]).IsPrefix ρ →
    ∀ t' ∈ terms S σ,
      (SupertermModulo S σ (computed S σ x) t' ∨
        SupertermModulo S σ (computed S σ y) t') →
      ∃ z, Congruent S σ (computed S σ z) t'

def Coherent {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  Memoizing S ρ ∧ EarlyAssumes S ρ

def ProgramMemoizing {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, Memoizing S ρ

def ProgramEarlyAssumes {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, EarlyAssumes S ρ

def ProgramCoherent {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, Coherent S ρ

end UninterpretedPrograms
