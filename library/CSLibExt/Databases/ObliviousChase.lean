/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.TgdEgdChase
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel

/-!
# Oblivious and semi-oblivious chase termination

The oblivious and semi-oblivious chase of a set of tuple-generating dependencies on a database,
as least Herbrand models of Skolemized programs, and their termination: on one database instance,
on all database instances over a signature, and on the one-element instance whose element is a
well of positivity.

## Main definitions

* `Cslib.Databases.ObliviousChase.SkolemTerm`: the ground terms built from the elements of a
  database by the Skolem function symbols of the dependencies.
* `Cslib.Databases.ObliviousChase.chaseTermination`: single-head dependencies, ternary
  signatures, programs and database instances over a signature, the oblivious and
  semi-oblivious chase and their termination on one instance and on all instances, wells of
  positivity, and the one-element instance `D_Σ`.
-/

public section

namespace Cslib.Databases.ObliviousChase

open Cslib.Databases.ConjunctiveQueries.WithConstants (Schema Term)
open Cslib.Databases.TgdEgdChase (TGD ChaseDB atomVars occurs)
open Cslib.LogicProgramming (DefiniteClause leastModel)

/-- **Skolem terms.** The ground terms of the Skolemized programs of the oblivious and
semi-oblivious chase: an element $t$ of a database, a constant or a labelled null, taken as a
constant; and, for a tuple-generating dependency $T$ and a variable $z$, the Skolem function
symbol $f_{T, z}$ applied to a list $s_1, \dots, s_m$ of Skolem terms, written
$f_{T, z}(s_1, \dots, s_m)$. Labelling each Skolem function symbol by the pair of its dependency
and its variable is introduced here.

Source: as defined on the repository page [Oblivious and semi-oblivious chase
termination](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/databases/dependency-reasoning/chase-termination/oblivious-and-semi-oblivious-chase.md),
which credits [Tomasz Gogacz and Jerzy Marcinkowski, *All-Instances Termination of Chase is
Undecidable* (Sections 1 and 3.1)][gogacz2014allinstances] (not read; unverified). -/
inductive SkolemTerm where
  /-- An element `t` of a database, taken as a constant. -/
  | elem (t : Term)
  /-- The Skolem function symbol of the dependency `T` and the variable `z`, applied to the
  Skolem terms `args`. -/
  | skolem (T : TGD) (z : ℕ) (args : List SkolemTerm)

/-- **Bundles of chase-termination notions.** A bundle has one component for each notion of the
oblivious and semi-oblivious chase, for tuple-generating dependencies $T$, sets $\mathcal T$ of
them, signatures $\Sigma$ and databases $D$: the frontier of $T$; the instantiation of a term by a
map $\sigma$ from variables to Skolem terms, without and with Skolem terms for the existential
variables of $T$; the Skolemized program of $\mathcal T$ on $D$; the oblivious and the
semi-oblivious chase of $\mathcal T$ on $D$ and their termination on $D$; the single-head
dependencies; the ternary signatures; the programs and the database instances over $\Sigma$;
termination of each chase on all database instances over $\Sigma$; the wells of positivity of $D$
for $\Sigma$; and the critical instance $D_\Sigma$ of $\Sigma$. The components of a bundle are
arbitrary; the bundle of oblivious and semi-oblivious chase termination fixes each of them by its
defining equations or equivalences.

Packaging these notions as the components of one structure is introduced here.

Source: as defined on the repository page [Oblivious and semi-oblivious chase
termination](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/databases/dependency-reasoning/chase-termination/oblivious-and-semi-oblivious-chase.md),
which credits [Tomasz Gogacz and Jerzy Marcinkowski, *All-Instances Termination of Chase is
Undecidable* (Sections 1 and 3.1)][gogacz2014allinstances] (not read; unverified). -/
structure ChaseTerminationBundle where
  /-- The frontier of each tuple-generating dependency $T$, a list of variables. -/
  frontier : TGD → List ℕ
  /-- The instantiation of a term by a map $\sigma$ from variables to Skolem terms, as in the body
  of a dependency. -/
  groundTerm : (ℕ → SkolemTerm) → Term → SkolemTerm
  /-- The instantiation of a term of a dependency $T$ by a map $\sigma$ from variables to Skolem
  terms, with a Skolem term for each existential variable of $T$ whose arguments are the images
  under $\sigma$ of a given list of variables, as in the head of $T$. -/
  skolemTerm : TGD → List ℕ → (ℕ → SkolemTerm) → Term → SkolemTerm
  /-- The Skolemized program of a set $\mathcal T$ of dependencies on a database $D$, a set of
  ground definite clauses, given the list of variables that the Skolem terms of each dependency
  take as arguments. -/
  program : (TGD → List ℕ) → Set TGD → ChaseDB → Set (DefiniteClause (ℕ × List SkolemTerm))
  /-- The oblivious chase of a set $\mathcal T$ of dependencies on a database $D$, a set of ground
  atoms of Skolem terms. -/
  obliviousChase : Set TGD → ChaseDB → Set (ℕ × List SkolemTerm)
  /-- The semi-oblivious chase of a set $\mathcal T$ of dependencies on a database $D$, a set of
  ground atoms of Skolem terms. -/
  semiObliviousChase : Set TGD → ChaseDB → Set (ℕ × List SkolemTerm)
  /-- Termination of the oblivious chase of a set $\mathcal T$ of dependencies on a database
  $D$. -/
  obliviousTerminates : Set TGD → ChaseDB → Prop
  /-- Termination of the semi-oblivious chase of a set $\mathcal T$ of dependencies on a database
  $D$. -/
  semiObliviousTerminates : Set TGD → ChaseDB → Prop
  /-- The single-head tuple-generating dependencies. -/
  isSingleHead : TGD → Prop
  /-- The ternary signatures. -/
  isTernary : Schema → Prop
  /-- The programs over a signature $\Sigma$, among the sets of tuple-generating dependencies. -/
  isProgram : Schema → Set TGD → Prop
  /-- The database instances over a signature $\Sigma$. -/
  isInstance : Schema → ChaseDB → Prop
  /-- Termination of the oblivious chase of a set of dependencies on all database instances over a
  signature $\Sigma$. -/
  obliviousAllInstances : Schema → Set TGD → Prop
  /-- Termination of the semi-oblivious chase of a set of dependencies on all database instances
  over a signature $\Sigma$. -/
  semiObliviousAllInstances : Schema → Set TGD → Prop
  /-- The wells of positivity of a database $D$ for a signature $\Sigma$, among the terms. -/
  isWellOfPositivity : Schema → ChaseDB → Term → Prop
  /-- The critical instance $D_\Sigma$ of a signature $\Sigma$. -/
  criticalInstance : Schema → ChaseDB

/-- **Oblivious and semi-oblivious chase termination.** A tuple-generating dependency $T$, as in
the chase of tuple- and equality-generating dependencies, has a body $\Phi$ and a head $\Psi$
that are lists of atoms $r(t_1, \dots, t_k)$ over relation names $r \in \mathbb{N}$, and is read
as $\Phi(\bar x, \bar y) \Rightarrow \exists \bar z\, \Psi(\bar x, \bar z)$: $\bar x, \bar y$
are the variables of the body, its universally quantified variables, listed as they occur; the
frontier $\bar x$ lists those of them that also occur in the head; and $\bar z$ are the variables
of the head that do not occur in the body, its existential variables. $T$ is single-head if its
head is one atom. A signature $\Sigma$ is a relational schema: a finite set of relation names,
each relation name $r$ of $\Sigma$ with an arity $k_r$; it is ternary if $k_r \le 3$ for every
relation name $r$ of $\Sigma$. A program over $\Sigma$ is a finite set of dependencies whose atoms
$r(t_1, \dots, t_k)$ all have a relation name $r$ of $\Sigma$, $k = k_r$ and only variables
$t_1, \dots, t_k$. A database $D$ assigns to each relation name $r$ a finite set of rows, lists of
constants and labelled nulls; its elements are the terms occurring in its rows. It is a database
instance over $\Sigma$ if every row $(t_1, \dots, t_k)$ of every relation $r$ of $D$ has a relation
name $r$ of $\Sigma$ and $k = k_r$; such an instance is finite, as $\Sigma$ has finitely many
relation names.

For a set $\mathcal T$ of dependencies and a database $D$, a chase is the least Herbrand model,
the intersection of all Herbrand models, of a set of ground definite clauses over the ground
atoms $r(s_1, \dots, s_k)$ of Skolem terms $s_i$: the facts $r(t_1, \dots, t_k)$, one for each
row $(t_1, \dots, t_k)$ of a relation $r$ of $D$, each element of $D$ taken as a constant; and,
for each $T \in \mathcal T$, each map $\sigma$ from variables to Skolem terms and each head atom
of $T$, the clause whose body is the body of $T$ under $\sigma$ and whose head is the head atom
under $\sigma$, with each existential variable $z$ of $T$ replaced by the Skolem term
$f_{T, z}(\sigma(v_1), \dots, \sigma(v_m))$; under $\sigma$, a variable $x$ becomes $\sigma(x)$
and a constant $c$ the element $c$. In the oblivious chase $v_1, \dots, v_m$ are the universally
quantified variables of $T$, so that one tuple of witnesses is created for each match of the
body; in the semi-oblivious chase they are its frontier, so that one tuple of witnesses is created
for each match of the frontier. The Skolem terms play the role of the labelled nulls of the
restricted chase. A chase terminates on $D$ if it is a finite set of atoms, and the chase of
$\mathcal T$ terminates on all instances over $\Sigma$ if it terminates on every database instance
over $\Sigma$.

An element $a$ of a database $D$ is a well of positivity for $\Sigma$ if $D$ has the row
$(a, \dots, a)$ of length $k_r$ in the relation $r$ for every relation name $r$ of $\Sigma$. The
instance $D_\Sigma$ has, for each relation name $r$ of $\Sigma$, the row $(0, \dots, 0)$ of length
$k_r$ of the constant $0$ in the relation $r$, and no other rows; when some arity $k_r$ is
positive, $0$ is its only element, and a well of positivity. Taking the constant $0$ as the
element of $D_\Sigma$, the terms occurring in the rows of a database as its elements, and the pair
of a dependency and a variable as the label of a Skolem function symbol are introduced here.

Source: as defined on the repository page [Oblivious and semi-oblivious chase
termination](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/databases/dependency-reasoning/chase-termination/oblivious-and-semi-oblivious-chase.md),
which credits [Tomasz Gogacz and Jerzy Marcinkowski, *All-Instances Termination of Chase is
Undecidable* (Sections 1 and 3.1)][gogacz2014allinstances] (not read; unverified). -/
def chaseTermination :
    { C : ChaseTerminationBundle //
      (∀ T : TGD, C.frontier T = T.univVars.filter fun x => x ∈ atomVars T.head) ∧
      (∀ (σ : ℕ → SkolemTerm) (x : ℕ), C.groundTerm σ (.var x) = σ x) ∧
      (∀ (σ : ℕ → SkolemTerm) (c : ℕ), C.groundTerm σ (.const c) = .elem (.const c)) ∧
      (∀ (T : TGD) (vs : List ℕ) (σ : ℕ → SkolemTerm) (x : ℕ),
        C.skolemTerm T vs σ (.var x) = if x ∈ T.exVars then .skolem T x (vs.map σ) else σ x) ∧
      (∀ (T : TGD) (vs : List ℕ) (σ : ℕ → SkolemTerm) (c : ℕ),
        C.skolemTerm T vs σ (.const c) = .elem (.const c)) ∧
      (∀ (args : TGD → List ℕ) (𝒯 : Set TGD) (D : ChaseDB)
          (c : DefiniteClause (ℕ × List SkolemTerm)),
        c ∈ C.program args 𝒯 D ↔
          (∃ (r : ℕ) (row : List Term), row ∈ D r ∧
            c = ⟨(r, row.map .elem), []⟩) ∨
          (∃ T ∈ 𝒯, ∃ (σ : ℕ → SkolemTerm), ∃ b ∈ T.head,
            c = ⟨(b.1, b.2.map (C.skolemTerm T (args T) σ)),
              T.body.map fun a => (a.1, a.2.map (C.groundTerm σ))⟩)) ∧
      (∀ (𝒯 : Set TGD) (D : ChaseDB),
        C.obliviousChase 𝒯 D = leastModel (C.program TGD.univVars 𝒯 D)) ∧
      (∀ (𝒯 : Set TGD) (D : ChaseDB),
        C.semiObliviousChase 𝒯 D = leastModel (C.program C.frontier 𝒯 D)) ∧
      (∀ (𝒯 : Set TGD) (D : ChaseDB),
        C.obliviousTerminates 𝒯 D ↔ (C.obliviousChase 𝒯 D).Finite) ∧
      (∀ (𝒯 : Set TGD) (D : ChaseDB),
        C.semiObliviousTerminates 𝒯 D ↔ (C.semiObliviousChase 𝒯 D).Finite) ∧
      (∀ T : TGD, C.isSingleHead T ↔ T.head.length = 1) ∧
      (∀ S : Schema, C.isTernary S ↔ ∀ r ∈ S.rels, S.arity r ≤ 3) ∧
      (∀ (S : Schema) (𝒯 : Set TGD), C.isProgram S 𝒯 ↔
        𝒯.Finite ∧ ∀ T ∈ 𝒯, ∀ a ∈ T.body ++ T.head,
          a.1 ∈ S.rels ∧ a.2.length = S.arity a.1 ∧ ∀ t ∈ a.2, ∃ x : ℕ, t = .var x) ∧
      (∀ (S : Schema) (D : ChaseDB), C.isInstance S D ↔
        ∀ (r : ℕ) (row : List Term), row ∈ D r → r ∈ S.rels ∧ row.length = S.arity r) ∧
      (∀ (S : Schema) (𝒯 : Set TGD), C.obliviousAllInstances S 𝒯 ↔
        ∀ D : ChaseDB, C.isInstance S D → C.obliviousTerminates 𝒯 D) ∧
      (∀ (S : Schema) (𝒯 : Set TGD), C.semiObliviousAllInstances S 𝒯 ↔
        ∀ D : ChaseDB, C.isInstance S D → C.semiObliviousTerminates 𝒯 D) ∧
      (∀ (S : Schema) (D : ChaseDB) (a : Term), C.isWellOfPositivity S D a ↔
        occurs a D ∧ ∀ r ∈ S.rels, List.replicate (S.arity r) a ∈ D r) ∧
      (∀ (S : Schema) (r : ℕ), C.criticalInstance S r =
        if r ∈ S.rels then {List.replicate (S.arity r) (.const 0)} else ∅) } :=
  let frontier : TGD → List ℕ := fun T => T.univVars.filter fun x => x ∈ atomVars T.head
  let groundTerm : (ℕ → SkolemTerm) → Term → SkolemTerm := fun σ t =>
    match t with
    | .var x => σ x
    | .const c => .elem (.const c)
  let skolemTerm : TGD → List ℕ → (ℕ → SkolemTerm) → Term → SkolemTerm := fun T vs σ t =>
    match t with
    | .var x => if x ∈ T.exVars then .skolem T x (vs.map σ) else σ x
    | .const c => .elem (.const c)
  let program : (TGD → List ℕ) → Set TGD → ChaseDB →
      Set (DefiniteClause (ℕ × List SkolemTerm)) := fun args 𝒯 D =>
    {c | (∃ (r : ℕ) (row : List Term), row ∈ D r ∧ c = ⟨(r, row.map .elem), []⟩) ∨
      (∃ T ∈ 𝒯, ∃ (σ : ℕ → SkolemTerm), ∃ b ∈ T.head,
        c = ⟨(b.1, b.2.map (skolemTerm T (args T) σ)),
          T.body.map fun a => (a.1, a.2.map (groundTerm σ))⟩)}
  let obliviousChase : Set TGD → ChaseDB → Set (ℕ × List SkolemTerm) := fun 𝒯 D =>
    leastModel (program TGD.univVars 𝒯 D)
  let semiObliviousChase : Set TGD → ChaseDB → Set (ℕ × List SkolemTerm) := fun 𝒯 D =>
    leastModel (program frontier 𝒯 D)
  let obliviousTerminates : Set TGD → ChaseDB → Prop := fun 𝒯 D =>
    (obliviousChase 𝒯 D).Finite
  let semiObliviousTerminates : Set TGD → ChaseDB → Prop := fun 𝒯 D =>
    (semiObliviousChase 𝒯 D).Finite
  let isInstance : Schema → ChaseDB → Prop := fun S D =>
    ∀ (r : ℕ) (row : List Term), row ∈ D r → r ∈ S.rels ∧ row.length = S.arity r
  ⟨{ frontier := frontier
     groundTerm := groundTerm
     skolemTerm := skolemTerm
     program := program
     obliviousChase := obliviousChase
     semiObliviousChase := semiObliviousChase
     obliviousTerminates := obliviousTerminates
     semiObliviousTerminates := semiObliviousTerminates
     isSingleHead := fun T => T.head.length = 1
     isTernary := fun S => ∀ r ∈ S.rels, S.arity r ≤ 3
     isProgram := fun S 𝒯 => 𝒯.Finite ∧ ∀ T ∈ 𝒯, ∀ a ∈ T.body ++ T.head,
       a.1 ∈ S.rels ∧ a.2.length = S.arity a.1 ∧ ∀ t ∈ a.2, ∃ x : ℕ, t = .var x
     isInstance := isInstance
     obliviousAllInstances := fun S 𝒯 => ∀ D : ChaseDB, isInstance S D → obliviousTerminates 𝒯 D
     semiObliviousAllInstances := fun S 𝒯 =>
       ∀ D : ChaseDB, isInstance S D → semiObliviousTerminates 𝒯 D
     isWellOfPositivity := fun S D a =>
       occurs a D ∧ ∀ r ∈ S.rels, List.replicate (S.arity r) a ∈ D r
     criticalInstance := fun S r =>
       if r ∈ S.rels then {List.replicate (S.arity r) (.const 0)} else ∅ },
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ => rfl⟩

end Cslib.Databases.ObliviousChase
