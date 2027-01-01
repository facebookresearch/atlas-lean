/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Databases.ConjunctiveQueryCores
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
Signed Datalog syntax: rules with negation and equality

A body literal is a positive relational atom, a negative relational atom, or an
equality between terms (`CSLibExt.Databases.ConjunctiveQueriesConstants`). A rule has a
head relation, a head tuple and a list of body literals; a program is a list of rules.

## Main definitions

- `Polarity`: the sign of a relational literal.
- `Lit`: a body literal (`pos`, `neg`, `eq`) with `Lit.vars` and `Lit.consts`.
- `SRule` / `SProgram`: a signed rule and a signed program.
- `SRule.Safe` / `SProgram.Safe`: exact safety, decidable by `decide`.
- `SProgram.IsHead` / `SProgram.heads`: head relations read off the rule list.
- `SRule.NegFree` / `SRule.EqFree` and program versions.
- `SProgram.edges`: the signed dependency graph, with `mem_edges`.
- `SRule.WellFormed` / `SProgram.WellFormed` / `FactsWellFormed`: schema checks.
- `ofRule` / `ofProgram`: embedding of `Cslib.Databases.Datalog.Rule`.
- `Schema`: the relational schema of `CSLibExt.Databases.ConjunctiveQueryCores`, with
  `SRule.OverSchema`, `SProgram.OverSchema` and `FactsOverSchema`.

## Main results

- `ofRule_safe_iff`, `ofProgram_safe_iff`: the embedding preserves safety.
- `isHead_ofProgram_iff`: the embedding preserves head classification.
- `ofProgram_negFree`, `ofProgram_eqFree`, `ofRule_consts_mem`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 14.3 for the signed syntax (Datalog with negation); Section 15.1 for the reading
  of a negative literal as absence in the immediate consequence operator; Sections 12.2
  and 12.3 only for the positive library that `ofRule` / `ofProgram` embed. The signed
  dependency graph (`SProgram.edges`) is this library's syntactic construction. The safety
  condition is this library's stricter assumption, not one imposed by Section 14.3.
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The sign of a relational body literal: positive or negative. -/
inductive Polarity where
  /-- Positive literal sign. -/
  | pos : Polarity
  /-- Negative literal sign. -/
  | neg : Polarity
  deriving DecidableEq

/-- A signed body literal: a positive or negative relational atom, or an equality. -/
inductive Lit where
  /-- Positive relational atom over relation `r` with argument tuple `ts`. -/
  | pos (r : ℕ) (ts : List Term) : Lit
  /-- Negative relational atom over relation `r` with argument tuple `ts`. -/
  | neg (r : ℕ) (ts : List Term) : Lit
  /-- Equality literal between two terms. -/
  | eq (s t : Term) : Lit
  deriving DecidableEq

/-- The variables occurring in a list of terms. -/
def varsOfTerms (ts : List Term) : List ℕ :=
  ts.flatMap fun t => match t with | .var v => [v] | .const _ => []

/-- The variables of a literal. -/
def Lit.vars : Lit → List ℕ
  | .pos _ ts => varsOfTerms ts
  | .neg _ ts => varsOfTerms ts
  | .eq s t => varsOfTerms [s, t]

/-- The constants of a literal, using `Term.consts`. -/
def Lit.consts : Lit → List ℕ
  | .pos _ ts => ts.flatMap Term.consts
  | .neg _ ts => ts.flatMap Term.consts
  | .eq s t => [s, t].flatMap Term.consts

/-- The variables of a literal when it is positive, else `[]`. -/
def Lit.posVars : Lit → List ℕ
  | .pos _ ts => varsOfTerms ts
  | _ => []

/-- The variables of a literal when it is negative, else `[]`. -/
def Lit.negVars : Lit → List ℕ
  | .neg _ ts => varsOfTerms ts
  | _ => []

/-- Whether a literal is negative. -/
def Lit.isNeg : Lit → Bool
  | .neg _ _ => true
  | _ => false

/-- Whether a literal is an equality. -/
def Lit.isEq : Lit → Bool
  | .eq _ _ => true
  | _ => false

/-- Schema check for one literal: relational tuples must have the declared length. -/
def Lit.arOk (ar : ℕ → ℕ) : Lit → Bool
  | .pos r ts => ts.length == ar r
  | .neg r ts => ts.length == ar r
  | .eq _ _ => true

/-- A signed Datalog rule: head relation, head tuple and body literals. -/
structure SRule where
  /-- The relation name of the head atom. -/
  rel : ℕ
  /-- The head tuple. -/
  head : List Term
  /-- The body literals. -/
  body : List Lit
  deriving DecidableEq

/-- A signed Datalog program: a list of signed rules. -/
abbrev SProgram := List SRule

/-- Occurring variables of a rule: head variables then every body literal's variables. -/
def SRule.vars (R : SRule) : List ℕ :=
  varsOfTerms R.head ++ R.body.flatMap Lit.vars

/-- Positive variables of a rule: variables of positive relational literals only. -/
def SRule.posVars (R : SRule) : List ℕ :=
  R.body.flatMap Lit.posVars

/-- Constants of a rule: head constants and every literal's constants. -/
def SRule.consts (R : SRule) : List ℕ :=
  R.head.flatMap Term.consts ++ R.body.flatMap Lit.consts

/-- Constants of a program. -/
def SProgram.consts (P : SProgram) : List ℕ :=
  P.flatMap SRule.consts

/-- A rule is safe when every head variable and every variable of a negative literal
occurs in a positive body atom. This safety condition is the stricter requirement of
this library, not one imposed by Abiteboul, Hull and Vianu Section 14.3, which
introduces the signed syntax without requiring range restriction there. -/
def SRule.Safe (R : SRule) : Prop :=
  (∀ v ∈ varsOfTerms R.head, v ∈ R.posVars) ∧
    ∀ l ∈ R.body, ∀ v ∈ Lit.negVars l, v ∈ R.posVars

instance (R : SRule) : Decidable R.Safe :=
  inferInstanceAs (Decidable ((∀ v ∈ varsOfTerms R.head, v ∈ R.posVars) ∧
    ∀ l ∈ R.body, ∀ v ∈ Lit.negVars l, v ∈ R.posVars))

/-- A program is safe when each of its rules is safe. -/
def SProgram.Safe (P : SProgram) : Prop :=
  ∀ R ∈ P, R.Safe

instance (P : SProgram) : Decidable P.Safe :=
  inferInstanceAs (Decidable (∀ R ∈ P, R.Safe))

/-- A relation is a head relation when some rule has it as head relation. -/
def SProgram.IsHead (P : SProgram) (r : ℕ) : Prop :=
  ∃ R ∈ P, R.rel = r

instance (P : SProgram) (r : ℕ) : Decidable (P.IsHead r) :=
  inferInstanceAs (Decidable (∃ R ∈ P, R.rel = r))

/-- The head relations of a program, as a list. -/
def SProgram.heads (P : SProgram) : List ℕ :=
  P.map SRule.rel

/-- Membership in `heads` is `IsHead`. -/
theorem mem_heads (P : SProgram) (r : ℕ) : r ∈ P.heads ↔ P.IsHead r := by
  simp [SProgram.heads, SProgram.IsHead, List.mem_map]

/-- A rule has no negative literal. -/
def SRule.NegFree (R : SRule) : Prop :=
  ∀ l ∈ R.body, l.isNeg = false

instance (R : SRule) : Decidable R.NegFree :=
  inferInstanceAs (Decidable (∀ l ∈ R.body, l.isNeg = false))

/-- A program has no negative literal. -/
def SProgram.NegFree (P : SProgram) : Prop :=
  ∀ R ∈ P, R.NegFree

instance (P : SProgram) : Decidable P.NegFree :=
  inferInstanceAs (Decidable (∀ R ∈ P, R.NegFree))

/-- A rule has no equality literal. -/
def SRule.EqFree (R : SRule) : Prop :=
  ∀ l ∈ R.body, l.isEq = false

instance (R : SRule) : Decidable R.EqFree :=
  inferInstanceAs (Decidable (∀ l ∈ R.body, l.isEq = false))

/-- A program has no equality literal. -/
def SProgram.EqFree (P : SProgram) : Prop :=
  ∀ R ∈ P, R.EqFree

instance (P : SProgram) : Decidable P.EqFree :=
  inferInstanceAs (Decidable (∀ R ∈ P, R.EqFree))

/-- Signed dependency edges: `(r, R.rel, sign)` per relational literal. -/
def SProgram.edges (P : SProgram) : List (ℕ × ℕ × Polarity) :=
  P.flatMap fun R => R.body.flatMap fun l => match l with
    | .pos r _ => [(r, R.rel, .pos)]
    | .neg r _ => [(r, R.rel, .neg)]
    | .eq _ _ => []

/-- Membership in `edges`: some rule with head `b` has the matching literal over `a`. -/
theorem mem_edges (P : SProgram) (a b : ℕ) (p : Polarity) :
    (a, b, p) ∈ P.edges ↔ ∃ R ∈ P, R.rel = b ∧
      ((p = .pos ∧ ∃ ts, Lit.pos a ts ∈ R.body) ∨
        (p = .neg ∧ ∃ ts, Lit.neg a ts ∈ R.body)) := by
  simp only [SProgram.edges, List.mem_flatMap]
  constructor
  · rintro ⟨R, hR, l, hl, hmem⟩
    cases l with
    | pos r ts =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      exact ⟨R, hR, rfl, Or.inl ⟨rfl, ts, hl⟩⟩
    | neg r ts =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      exact ⟨R, hR, rfl, Or.inr ⟨rfl, ts, hl⟩⟩
    | eq s t => exact (List.not_mem_nil hmem).elim
  · rintro ⟨R, hR, hrel, hor⟩
    cases hor with
    | inl h =>
      obtain ⟨rfl, ts, hlit⟩ := h
      exact ⟨R, hR, Lit.pos a ts, hlit, by simp [hrel]⟩
    | inr h =>
      obtain ⟨rfl, ts, hlit⟩ := h
      exact ⟨R, hR, Lit.neg a ts, hlit, by simp [hrel]⟩

/-- A rule is well formed for `ar` when head and relational tuples have declared length. -/
def SRule.WellFormed (ar : ℕ → ℕ) (R : SRule) : Prop :=
  R.head.length = ar R.rel ∧ ∀ l ∈ R.body, Lit.arOk ar l = true

instance (R : SRule) (ar : ℕ → ℕ) : Decidable (SRule.WellFormed ar R) :=
  inferInstanceAs (Decidable (R.head.length = ar R.rel ∧
    ∀ l ∈ R.body, Lit.arOk ar l = true))

/-- A program is well formed when each of its rules is. -/
def SProgram.WellFormed (ar : ℕ → ℕ) (P : SProgram) : Prop :=
  ∀ R ∈ P, SRule.WellFormed ar R

instance (P : SProgram) (ar : ℕ → ℕ) : Decidable (SProgram.WellFormed ar P) :=
  inferInstanceAs (Decidable (∀ R ∈ P, SRule.WellFormed ar R))

/-- A fact set is well formed when each fact's tuple has its relation's declared length.
This only checks tuple lengths against a total arity function; it does not say that a
relation name belongs to a declared schema, so an arity-correct fact over an undeclared
name passes it. -/
def FactsWellFormed (ar : ℕ → ℕ) (S : Set Fact) : Prop :=
  ∀ f ∈ S, f.2.length = ar f.1

/-- A finite declared schema: a finite set of relation names with a declared arity. -/
abbrev Schema := Cslib.Databases.ConjunctiveQueries.WithConstants.Schema

/-- A literal is over a declared schema when its relation name is declared with the
right tuple length; equalities impose no schema condition. -/
def Lit.OverSchema (S : Schema) : Lit → Prop
  | .pos r ts => r ∈ S.rels ∧ ts.length = S.arity r
  | .neg r ts => r ∈ S.rels ∧ ts.length = S.arity r
  | .eq _ _ => True

instance (S : Schema) (l : Lit) : Decidable (Lit.OverSchema S l) := by
  cases l with
  | pos r ts => exact inferInstanceAs (Decidable (r ∈ S.rels ∧ ts.length = S.arity r))
  | neg r ts => exact inferInstanceAs (Decidable (r ∈ S.rels ∧ ts.length = S.arity r))
  | eq _ _ => exact inferInstanceAs (Decidable True)

/-- A rule is over a declared schema when its head relation is declared with the right
head length and every body literal is over the schema. -/
def SRule.OverSchema (S : Schema) (R : SRule) : Prop :=
  R.rel ∈ S.rels ∧ R.head.length = S.arity R.rel ∧ ∀ l ∈ R.body, Lit.OverSchema S l

instance (S : Schema) (R : SRule) : Decidable (SRule.OverSchema S R) :=
  inferInstanceAs (Decidable (R.rel ∈ S.rels ∧ R.head.length = S.arity R.rel ∧
    ∀ l ∈ R.body, Lit.OverSchema S l))

/-- A program is over a declared schema when each of its rules is. -/
def SProgram.OverSchema (S : Schema) (P : SProgram) : Prop :=
  ∀ R ∈ P, SRule.OverSchema S R

instance (S : Schema) (P : SProgram) : Decidable (SProgram.OverSchema S P) :=
  inferInstanceAs (Decidable (∀ R ∈ P, SRule.OverSchema S R))

/-- A fact set is over a declared schema when every fact's relation name is declared and
its tuple has the declared length. The textbook EDB reading of the facts over non-head
relations applies to fact sets over a declared schema, not to arbitrary raw facts. -/
def FactsOverSchema (S : Schema) (F : Set Fact) : Prop :=
  ∀ f ∈ F, f.1 ∈ S.rels ∧ f.2.length = S.arity f.1

/-- Embedding of a positive rule: body atoms become positive literals. -/
def ofRule (R : Rule) : SRule where
  rel := R.rel
  head := R.query.head
  body := R.query.body.map fun a => Lit.pos a.1 a.2

/-- Embedding of a positive program. -/
def ofProgram (P : Program) : SProgram :=
  P.map ofRule

/-- Membership in `varsOfTerms` is membership of the variable term. -/
private theorem mem_varsOfTerms (ts : List Term) (v : ℕ) :
    v ∈ varsOfTerms ts ↔ Term.var v ∈ ts := by
  simp only [varsOfTerms, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hmem⟩
    cases t with
    | var w =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact ht
    | const c => exact (List.not_mem_nil hmem).elim
  · intro h
    exact ⟨Term.var v, h, by simp⟩

/-- The embedding preserves and reflects rule safety. -/
theorem ofRule_safe_iff (R : Rule) : (ofRule R).Safe ↔ R.Safe := by
  constructor
  · intro h v hv
    have hv2 : v ∈ varsOfTerms R.query.head := (mem_varsOfTerms _ _).mpr hv
    have hm : v ∈ (ofRule R).posVars := h.1 v hv2
    simp only [ofRule, SRule.posVars, List.mem_flatMap] at hm
    obtain ⟨l, hl, hmem⟩ := hm
    simp only [List.mem_map] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    simp only [Lit.posVars] at hmem
    exact ⟨a, ha, (mem_varsOfTerms _ _).mp hmem⟩
  · intro h
    constructor
    · intro v hv
      have hv2 : Term.var v ∈ R.query.head := (mem_varsOfTerms _ _).mp hv
      obtain ⟨a, ha, hmem⟩ := h v hv2
      simp only [ofRule, SRule.posVars, List.mem_flatMap]
      exact ⟨Lit.pos a.1 a.2, List.mem_map.mpr ⟨a, ha, rfl⟩,
        by simpa only [Lit.posVars] using (mem_varsOfTerms _ _).mpr hmem⟩
    · intro l hl v hv
      simp only [ofRule, List.mem_map] at hl
      obtain ⟨a, _, rfl⟩ := hl
      simp only [Lit.negVars] at hv
      exact (List.not_mem_nil hv).elim

/-- The embedding preserves and reflects program safety. -/
theorem ofProgram_safe_iff (P : Program) : (ofProgram P).Safe ↔ P.Safe := by
  constructor
  · intro h R hR
    have hm : ofRule R ∈ ofProgram P := List.mem_map.mpr ⟨R, hR, rfl⟩
    exact (ofRule_safe_iff R).mp (h _ hm)
  · intro h S hS
    simp only [ofProgram, List.mem_map] at hS
    obtain ⟨R, hR, rfl⟩ := hS
    exact (ofRule_safe_iff R).mpr (h R hR)

/-- The embedding preserves head classification. -/
theorem isHead_ofProgram_iff (P : Program) (r : ℕ) :
    (ofProgram P).IsHead r ↔ P.IsIDB r := by
  simp only [SProgram.IsHead, Program.IsIDB, ofProgram, List.mem_map]
  constructor
  · rintro ⟨S, ⟨R, hR, rfl⟩, hrel⟩
    exact ⟨R, hR, hrel⟩
  · rintro ⟨R, hR, hrel⟩
    exact ⟨ofRule R, ⟨R, hR, rfl⟩, hrel⟩

/-- The embedded program has no negative literal. -/
theorem ofProgram_negFree (P : Program) : (ofProgram P).NegFree := by
  intro S hS
  simp only [ofProgram, List.mem_map] at hS
  obtain ⟨R, _, rfl⟩ := hS
  intro l hl
  simp only [ofRule, List.mem_map] at hl
  obtain ⟨a, _, rfl⟩ := hl
  rfl

/-- The embedded program has no equality literal. -/
theorem ofProgram_eqFree (P : Program) : (ofProgram P).EqFree := by
  intro S hS
  simp only [ofProgram, List.mem_map] at hS
  obtain ⟨R, _, rfl⟩ := hS
  intro l hl
  simp only [ofRule, List.mem_map] at hl
  obtain ⟨a, _, rfl⟩ := hl
  rfl

/-- Constants of an embedded rule are the constants of its query. -/
theorem ofRule_consts_mem (R : Rule) (c : ℕ) :
    c ∈ (ofRule R).consts ↔ c ∈ R.query.consts := by
  simp [ofRule, SRule.consts, Lit.consts, Query.consts]

end Cslib.Databases.Datalog.Negation
