/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.ConjunctiveQueryAnswers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic

@[expose] public section

namespace Cslib.Databases.ConstraintSatisfaction

open Cslib.Databases.ConjunctiveQueries

abbrev Constraint := List ℕ × Finset (List ℕ)

structure InstanceData where
  vars : Finset ℕ
  domain : Finset ℕ
  constraints : Finset Constraint

def WellFormed (I : InstanceData) : Prop :=
  (∀ c ∈ I.constraints,
    1 ≤ c.1.length ∧ (∀ v ∈ c.1, v ∈ I.vars) ∧
      ∀ row ∈ c.2, row.length = c.1.length ∧ ∀ d ∈ row, d ∈ I.domain) ∧
    ∀ v ∈ I.vars, ∃ c ∈ I.constraints, v ∈ c.1

def IsSolution (I : InstanceData) (α : Assign) : Prop :=
  (∀ v ∈ I.vars, α v ∈ I.domain) ∧
    ∀ c ∈ I.constraints, c.1.map α ∈ c.2

def constraintSize (c : Constraint) : ℕ :=
  c.1.length + c.1.length * c.2.card

def instanceSize (I : InstanceData) : ℕ :=
  I.vars.card + I.domain.card + ∑ c ∈ I.constraints, constraintSize c

def hyperedges (I : InstanceData) : Set (Set ℕ) :=
  {e | ∃ c ∈ I.constraints, e = {v | v ∈ c.1}}

theorem hyperedge_subset_variables (I : InstanceData) (hI : WellFormed I)
    {e : Set ℕ} (he : e ∈ hyperedges I) : e ⊆ (I.vars : Set ℕ) := by
  obtain ⟨c, hc, rfl⟩ := he
  intro v hv
  exact (hI.1 c hc).2.1 v hv

def hypergraph (I : InstanceData) (hI : WellFormed I) : Hypergraph ℕ where
  vertexSet := I.vars
  edgeSet := hyperedges I
  subset_vertexSet_of_mem_edgeSet' := @hyperedge_subset_variables I hI

abbrev RestrictedInstance (ℋ : Set (Hypergraph ℕ)) :=
  {I : {I : InstanceData // WellFormed I} // hypergraph I.val I.property ∈ ℋ}

def Csp (ℋ : Set (Hypergraph ℕ)) (I : RestrictedInstance ℋ) : Prop :=
  ∃ α : Assign, IsSolution I.val.val α

/-- **Constraint satisfaction instances and their hypergraphs.** This specification carries
the instance predicate together with the defining clauses for solutions, both sizes, the
associated hypergraph, and the restricted constraint satisfaction problem.

An instance is exactly a triple `I = (V, D, C)` of finite sets of variables, domain values,
and explicitly listed constraints. Variables and values are labeled by natural numbers.
Each constraint has an ordered scope of length `k ≥ 1` in `V` and a finite relation consisting
of lists of length `k` in `D`; scope variables may repeat. Every variable occurs in some
constraint scope.

`IsSolution I α` means that the assignment takes values in `D` on `V` and sends every
ordered scope to a listed relation tuple. For well-formed instances, total assignments `α` with
`α v ∈ D` for every `v ∈ V` restrict to maps `V → D`, and every such map extends by zero.
Values outside `V` do not affect satisfaction.
The size of a constraint is `k + k * |R|`, and the instance size is
`|V| + |D| + ∑ c ∈ C, constraintSize c`.
The associated Mathlib hypergraph has vertex set `V` and edge set
`{{v | v ∈ scope(c)} | c ∈ C}`, forgetting scope order and repetitions only here.
For a class `ℋ`, `Csp ℋ` asks whether an instance has a solution, with the restriction
`hypergraph I ∈ ℋ` carried by its input type; no decidability assumption on `ℋ` is made.

Source: M. Grohe and D. Marx, "Constraint solving via fractional edge covers",
ACM Transactions on Algorithms 11(1) (2014), Article 4,
<https://arxiv.org/abs/1711.04506>, Sections 2.1–2.2. -/
def_wanted constraintSatisfactionInstance :
    {IsInstance : InstanceData → Prop //
      (∀ I : InstanceData,
        IsInstance I ↔
          (∀ c ∈ I.constraints,
            1 ≤ c.1.length ∧ (∀ v ∈ c.1, v ∈ I.vars) ∧
              ∀ row ∈ c.2, row.length = c.1.length ∧ ∀ d ∈ row, d ∈ I.domain) ∧
            ∀ v ∈ I.vars, ∃ c ∈ I.constraints, v ∈ c.1) ∧
      (∀ (I : InstanceData) (α : Assign),
        IsSolution I α ↔
          (∀ v ∈ I.vars, α v ∈ I.domain) ∧
            ∀ c ∈ I.constraints, c.1.map α ∈ c.2) ∧
      (∀ c : Constraint,
        constraintSize c = c.1.length + c.1.length * c.2.card) ∧
      (∀ I : InstanceData,
        instanceSize I = I.vars.card + I.domain.card +
          ∑ c ∈ I.constraints, constraintSize c) ∧
      (∀ (I : InstanceData) (hI : WellFormed I),
        (hypergraph I hI).vertexSet = (I.vars : Set ℕ) ∧
          (hypergraph I hI).edgeSet =
            {e | ∃ c ∈ I.constraints, e = {v | v ∈ c.1}}) ∧
      (∀ (ℋ : Set (Hypergraph ℕ)) (I : RestrictedInstance ℋ),
        Csp ℋ I ↔ ∃ α : Assign, IsSolution I.val.val α)}

end Cslib.Databases.ConstraintSatisfaction
