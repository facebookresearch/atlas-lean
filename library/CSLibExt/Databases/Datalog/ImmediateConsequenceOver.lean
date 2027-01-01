/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint
public import Mathlib.Data.Finset.Union

/-!
# Datalog programs and the immediate consequence operator over the active domain

For a Datalog program `P` and a finite set of facts `I`, the active domain `adom(P, I)` is the
set of the constants of `P` and of the entries of the facts of `I`. The immediate consequence
operator `T_{P,I}` maps a set of facts `J` to the head facts of the instantiations of the rules
of `P` by valuations into `adom(P, I)` whose bodies hold in `I ∪ J`. It maps every set of facts,
and so every IDB instance over `adom(P, I)`, to an IDB instance over `adom(P, I)`.

## Main definitions

* `Cslib.Databases.Datalog.Program.constants`: the constants of a program.
* `Cslib.Databases.Datalog.Program.adom`: the active domain of a program and a finite instance.
* `Cslib.Databases.Datalog.Program.IsIDBInstanceOver`: IDB instances over a set of constants.
* `Cslib.Databases.Datalog.Program.immConseqOver`: the immediate consequence operator over the
  active domain.

## Main statements

* `Cslib.Databases.Datalog.Program.isIDBInstanceOver_immConseqOver`: the operator takes its
  values in the IDB instances over the active domain.

## Implementation notes

Programs, rules, safety, intensional relations and the evaluation of rule bodies are those of
`CSLibExt.Databases.Datalog.Fixpoint`: a program is a list of rules over relation names and
domain elements that are natural numbers, and safety is the separate hypothesis
`Program.Safe`. The operator is defined on all sets of facts and assumes neither safety nor that
`I` holds only facts over extensional relations. A valuation is restricted only on the variables
that occur in the rule, so a rule without variables has its single instantiation.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*][abiteboul1995foundations]
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries (Assign)
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Constants of a Datalog program.** The constants of a Datalog program $P$, written
$\mathrm{adom}(P)$: the constants that occur in the head or in the body atoms of the rules of
$P$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (Section 12.1, after
Definition 12.1.1, p. 276)][abiteboul1995foundations]. -/
def Program.constants (P : Program) : Finset ℕ :=
  (P.flatMap fun R => R.query.consts).toFinset

/-- **Active domain of a program and an instance.** For a Datalog program $P$ and a finite set
of facts $I$, the active domain $\mathrm{adom}(P, I)$ is the finite set of the constants of $P$
together with the entries of the tuples of the facts of $I$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (Section 12.1, after
Definition 12.1.1, p. 276)][abiteboul1995foundations]. -/
def Program.adom (P : Program) (I : Finset Fact) : Finset ℕ :=
  P.constants ∪ I.biUnion fun f => f.2.toFinset

/-- **IDB instances over a set of constants.** For a Datalog program $P$ and a finite set $U$, a
set of facts $J$ is an IDB instance over $U$ when each fact matches the relation name and
head length of a rule in $P$ and all its tuple entries belong to $U$.

Source: introduced here, for the instances over the intensional schema of
[S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (Section 12.1, after
Definition 12.1.2, p. 277)][abiteboul1995foundations]. -/
def Program.IsIDBInstanceOver (P : Program) (U : Finset ℕ) (J : Set Fact) : Prop :=
  ∀ f ∈ J, (∃ R ∈ P, R.rel = f.1 ∧ R.query.head.length = f.2.length) ∧ ∀ c ∈ f.2, c ∈ U

/-- **Immediate consequence operator over the active domain.** Let $P$ be a Datalog program, $I$
a finite set of facts and $U = \mathrm{adom}(P, I)$. For a set of facts $J$, $T_{P,I}(J)$ is the
set of the head facts $R(\nu(u_0))$ of the instantiations
$R(\nu(u_0)) \leftarrow R_1(\nu(u_1)), \dots, R_n(\nu(u_n))$ of the rules
$R(u_0) \leftarrow R_1(u_1), \dots, R_n(u_n)$ of $P$ by valuations $\nu$ that map every
variable occurring in the rule into $U$, such that every body fact $R_i(\nu(u_i))$ lies in
$I \cup J$. A rule without variables has its single instantiation. No safety condition is
imposed on $P$ and no condition on the relations of the facts of $I$ and $J$.

Source: introduced here; it restricts the valuations of the immediate consequence operator of
[S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (Section 12.3, p. 283;
Definition 12.1.2, p. 277)][abiteboul1995foundations] to the active domain, fixes the input $I$
and keeps only the consequences of the rules, which are over intensional relations. They define
that operator for a datalog program, whose rules are safe (Definition 12.1.1, p. 276), and an
instance over $\mathrm{sch}(P)$. -/
def Program.immConseqOver (P : Program) (I : Finset Fact) (J : Set Fact) : Set Fact :=
  {f | ∃ R ∈ P, ∃ σ : Assign,
    (∀ v : ℕ, (Term.var v ∈ R.query.head ∨ ∃ a ∈ R.query.body, Term.var v ∈ a.2) →
      σ v ∈ P.adom I) ∧
    BodyHolds (↑I ∪ J) R.query σ ∧ (R.rel, R.query.head.map (Term.eval σ)) = f}

/-- A constant of the head tuple of a rule of $P$ is a constant of $P$. -/
private theorem mem_constants_of_head {P : Program} {R : Rule} (hR : R ∈ P) {c : ℕ}
    (hc : Term.const c ∈ R.query.head) : c ∈ P.constants := by
  simp only [Program.constants, List.mem_toFinset, List.mem_flatMap]
  exact ⟨R, hR, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hc, List.mem_singleton_self c⟩)⟩

/-- **The operator takes its values in the IDB instances over the active domain.** For a Datalog
program $P$, a finite set of facts $I$ and any set of facts $J$, every fact of $T_{P,I}(J)$ is
over the relation of a rule in $P$ with matching head length, and all its tuple entries
belong to $\mathrm{adom}(P, I)$. -/
theorem Program.isIDBInstanceOver_immConseqOver (P : Program) (I : Finset Fact)
    (J : Set Fact) : P.IsIDBInstanceOver (P.adom I) (P.immConseqOver I J) := by
  rintro f ⟨R, hR, σ, hσ, -, rfl⟩
  refine ⟨⟨R, hR, rfl, (List.length_map ..).symm⟩, fun c hc => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  cases t with
  | var v => exact hσ v (Or.inl ht)
  | const c => exact Finset.mem_union_left _ (mem_constants_of_head hR ht)

end Cslib.Databases.Datalog
