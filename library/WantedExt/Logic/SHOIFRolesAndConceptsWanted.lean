/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Defs

/-!
# SHOIF roles and concepts
-/

@[expose] public section

namespace WantedExt.Logic.SHOIFRolesAndConceptsWanted

open Cslib.Logic.Modal

universe u

/-- **SHOIF roles and concepts.** Let $N_C$, $N_R$ and $N_I$ be countably infinite,
pairwise disjoint sets of concept, role and individual names, and let
$N_R = \mathbf{R_s} \cup \mathbf{R_n}$ with
$\mathbf{R_s} \cap \mathbf{R_n} = \varnothing$.
The roles are the disjoint union of $N_R$ and a copy of $N_R$ consisting of formal inverses.
The data are an inverse function and a set of concepts, defined by
$\mathrm{Inv}(r) = r^-$ and $\mathrm{Inv}(r^-) = r$, and by taking the smallest collection
containing every concept name and closed under $\top$, $\bot$, $\neg C$, $C \sqcap D$,
$C \sqcup D$, $\forall r.C$, $\exists r.C$ and every finite nominal
$\{a_1,\ldots,a_n\}$, including $n=0$.
Here $\top$ stands for $\neg\bot$, $C\sqcap D$ for $\neg(\neg C\sqcup\neg D)$ and
$\forall r.C$ for $\neg\exists r.\neg C$, and a nominal $\{a_1,\dots,a_n\}$ is determined
by the finite set of its individual names.

Source: S. Rudolph, “Undecidability results for database-inspired reasoning problems in very
expressive description logics”, KR 2016, pp. 247–256, preliminaries, p. 248,
https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf. -/
public def_wanted shoifRolesAndConcepts (Name : Type u)
    (conceptNames roleNames individualNames : Set Name)
    (conceptNames_countable : conceptNames.Countable)
    (roleNames_countable : roleNames.Countable)
    (individualNames_countable : individualNames.Countable)
    (conceptNames_infinite : conceptNames.Infinite)
    (roleNames_infinite : roleNames.Infinite)
    (individualNames_infinite : individualNames.Infinite)
    (concept_role_disjoint : Disjoint conceptNames roleNames)
    (concept_individual_disjoint : Disjoint conceptNames individualNames)
    (role_individual_disjoint : Disjoint roleNames individualNames)
    (simpleRoleNames nonSimpleRoleNames : Set Name)
    (role_partition : simpleRoleNames ∪ nonSimpleRoleNames = roleNames)
    (role_partition_disjoint : Disjoint simpleRoleNames nonSimpleRoleNames) :
    let Role := roleNames ⊕ roleNames
    let Concept := ALC.Concept (conceptNames ⊕ Finset individualNames) Role
    let Closed := fun (S : Set Concept) =>
      (∀ A : conceptNames, Proposition.atom (Sum.inl A) ∈ S) ∧
      (Proposition.true ∈ S) ∧
      (Proposition.false ∈ S) ∧
      (∀ C ∈ S, Proposition.not C ∈ S) ∧
      (∀ C ∈ S, ∀ D ∈ S, Proposition.and C D ∈ S) ∧
      (∀ C ∈ S, ∀ D ∈ S, Proposition.or C D ∈ S) ∧
      (∀ (r : Role), ∀ C ∈ S, Proposition.nabla r (fun _ => C) ∈ S) ∧
      (∀ (r : Role), ∀ C ∈ S, Proposition.triangle r (fun _ => C) ∈ S) ∧
      (∀ a : Finset individualNames, Proposition.atom (Sum.inr a) ∈ S)
    { data : (Role → Role) × Set Concept //
      (∀ r : roleNames, data.1 (Sum.inl r) = Sum.inr r) ∧
      (∀ r : roleNames, data.1 (Sum.inr r) = Sum.inl r) ∧
      Closed data.2 ∧
      (∀ S : Set Concept, Closed S → data.2 ⊆ S) }

end WantedExt.Logic.SHOIFRolesAndConceptsWanted
