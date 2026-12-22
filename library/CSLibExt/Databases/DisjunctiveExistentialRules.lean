/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TgdEgdChase
public import CSLibExt.Databases.ConjunctiveQueryCores

/-!
# Disjunctive existential dependencies

Each alternative shares the rule body and forms a tuple-generating dependency with it.
A model may choose a different alternative for each assignment satisfying the body.
We use the chase's atom syntax, not its restricted chase steps: the conclusion here is a
classical consequence over arbitrary nonempty domains, not just a test on one database.
-/

@[expose] public section

namespace Cslib.Databases

open TgdEgdChase ConjunctiveQueries.WithConstants

/-- Syntax of a disjunctive existential rule before schema checks. The body and every
alternative are nonempty finite conjunctions. The nonempty finite set of alternatives
binds disjoint sets of head-only variables. Body variables are universal; those occurring
in any alternative form the frontier. Each alternative uses just its own portion of that
frontier and its own existential variables. A singleton head is conjunctive, and a rule is
datalog when each alternative has empty `TGD.exVars`.

Source: [M. Leclère, M.-L. Mugnier and G. Pérution-Kihli, *Query Rewriting with Disjunctive
Existential Rules and Mappings* (arXiv:2306.05973v1, §2, p. 2)][leclere2023disjunctive]. -/
structure DisjunctiveExistentialRule where
  /-- Premise shared by all alternatives. -/
  body : List Atom
  /-- The disjuncts of the conclusion. -/
  heads : Finset (List Atom)
  /-- The premise contains an atom. -/
  body_ne : body ≠ []
  /-- There is at least one alternative. -/
  heads_ne : heads.Nonempty
  /-- Each alternative contains an atom. -/
  head_ne : ∀ H ∈ heads, H ≠ []
  /-- Different alternatives do not share existential variables. -/
  fresh : ∀ H ∈ heads, ∀ K ∈ heads, H ≠ K →
    ∀ z ∈ (TGD.mk body H).exVars, z ∉ (TGD.mk body K).exVars

namespace DisjunctiveExistentialRule

/-- Classical entailment of a disjunction of Boolean conjunctive queries `Q` by a finite
fact base `F` and a finite family `R` of disjunctive existential rules. Lists of atoms are
read conjunctively, ignoring order and repetition. Each model interprets constants and
relations on a common domain, which need not be finite. The fact base has its own existential
assignment. For each body match, some alternative must have a match preserving all body
variables. In each such model some member of `Q` must have empty head and an existential
match. `Q` may be infinite; the empty disjunction is false. Schema checks are separate.

Source: [M. Leclère, M.-L. Mugnier and G. Pérution-Kihli, *Query Rewriting with Disjunctive
Existential Rules and Mappings* (arXiv:2306.05973v1, §2, pp. 2–4)][leclere2023disjunctive]. -/
def Entails (F : List Atom) (R : Finset DisjunctiveExistentialRule) (Q : Set Query) : Prop :=
  ∀ (α : Type) (c : ℕ → α) (D : ℕ → Set (List α)),
    let holds := fun (σ : ℕ → α) (A : List Atom) =>
      ∀ a ∈ A, a.2.map (fun t => match t with
        | Term.var x => σ x
        | Term.const k => c k) ∈ D a.1
    (∃ σ, holds σ F) →
    (∀ r ∈ R, ∀ σ, holds σ r.body → ∃ H ∈ r.heads, ∃ τ,
      (∀ x ∈ (TGD.mk r.body H).univVars, τ x = σ x) ∧ holds τ H) →
    ∃ q ∈ Q, q.head = [] ∧ ∃ σ, holds σ q.body

end DisjunctiveExistentialRule

end Cslib.Databases
