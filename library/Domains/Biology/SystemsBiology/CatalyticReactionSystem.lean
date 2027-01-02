/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ClosureCertificates

/-!
# Catalytic reaction systems and RAF sets

A catalytic reaction system $Q = (X, \mathcal R, C, F)$ has a type $X$ of molecule types, a type
$\mathcal R$ of reactions, each with a finite set of reactants and a finite set of products, a
catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. Sets of
reactions are `Finset`s of the reaction type. This module defines the closure of a set of molecule
types under a set of reactions, food-generated sets of reactions, RAF sets and the operator $f$ of
the basic RAF algorithm. The closure is the attribute closure of functional dependencies
(`Cslib.Databases.attrClosure`) under the rules "reactants give products".

## Main definitions

* `CatalyticReactionSystem`: the data $(X, \mathcal R, C, F)$.
* `CatalyticReactionSystem.productsOf`: the products $\pi(\mathcal R')$ of a set of reactions.
* `CatalyticReactionSystem.closure`: the closure $\mathrm{cl}_{\mathcal R'}(Y)$.
* `CatalyticReactionSystem.Supported`: all reactants and some catalyst of a reaction lie in a given
  set of molecule types.
* `CatalyticReactionSystem.IsFoodGenerated`, `CatalyticReactionSystem.IsRAF`,
  `CatalyticReactionSystem.rafFilter`: food-generated sets, RAF sets and the operator $f$.

## References

* [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
  sets* (Background; The basic RAF algorithm)][hordijk2015algorithms].
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

/-- **Catalytic reaction system.** A catalytic reaction system $Q = (X, \mathcal R, C, F)$ on a type
$X$ of molecule types and a type $\mathcal R$ of reactions consists of the finite set $\rho(r)$ of
reactants and the finite set $\pi(r)$ of products of each reaction $r$, a finite catalysis relation
$C \subseteq X \times \mathcal R$, where $(x, r) \in C$ means that $x$ catalyses $r$, and a finite
food set $F \subseteq X$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Background; Pseudo-RAFs)][hordijk2015algorithms]. -/
structure CatalyticReactionSystem (X R : Type*) where
  /-- The reactants $\rho(r)$ of each reaction $r$. -/
  reactants : R → Finset X
  /-- The products $\pi(r)$ of each reaction $r$. -/
  products : R → Finset X
  /-- The catalysis relation $C$: $(x, r) \in C$ when $x$ catalyses $r$. -/
  catalysis : Finset (X × R)
  /-- The food set $F$. -/
  food : Finset X

namespace CatalyticReactionSystem

open Cslib.Databases (FD attrClosure subset_attrClosure rhs_subset_attrClosure
  attrClosure_subset_of_closed mem_attrClosure_iff_forall_closed)

variable {X R : Type*} (Q : CatalyticReactionSystem X R)

/-- **Supported reaction.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of a catalytic
reaction system and $C$ its catalysis relation. The reaction $r$ is supported by a set $T$ of
molecule types when $\rho(r) \subseteq T$ and some $x \in T$ catalyses $r$, that is,
$(x, r) \in C$; equivalently, there is $(x, r) \in C$ with $\rho(r) \cup \{x\} \subseteq T$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (The basic RAF algorithm; A modified RAF algorithm, Lemma 2)][hordijk2015algorithms]. -/
def Supported (T : Finset X) (r : R) : Prop :=
  Q.reactants r ⊆ T ∧ ∃ x ∈ T, (x, r) ∈ Q.catalysis

instance instDecidablePredSupported [DecidableEq X] [DecidableEq R] (T : Finset X) :
    DecidablePred (Q.Supported T) :=
  fun _ ↦ by
    unfold Supported
    infer_instance

lemma Supported.mono {T T' : Finset X} {r : R} (h : Q.Supported T r) (hT : T ⊆ T') :
    Q.Supported T' r :=
  ⟨h.1.trans hT, let ⟨x, hx, hxr⟩ := h.2; ⟨x, hT hx, hxr⟩⟩

variable [DecidableEq X]

/-- **Products of a set of reactions.** Let $\pi(r)$ be the set of products of a reaction $r$ of a
catalytic reaction system. For a set $\mathcal R'$ of reactions,
$\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$ is the set of molecule types produced by
some reaction of $\mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs)][hordijk2015algorithms]. -/
def productsOf (S : Finset R) : Finset X :=
  S.biUnion Q.products

lemma products_subset_productsOf {S : Finset R} {r : R} (hr : r ∈ S) :
    Q.products r ⊆ Q.productsOf S :=
  Finset.subset_biUnion_of_mem _ hr

lemma productsOf_mono {S T : Finset R} (h : S ⊆ T) : Q.productsOf S ⊆ Q.productsOf T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

variable [Fintype X]

/-- **Closure under a set of reactions.** Let $\rho(r)$ and $\pi(r)$ be the reactants and products
of a reaction $r$ of a catalytic reaction system on a finite type $X$ of molecule types. For a set
$\mathcal R'$ of reactions and a set $Y$ of molecule types, the closure
$\mathrm{cl}_{\mathcal R'}(Y)$ is computed in rounds starting from $Y$: each round adds $\pi(r)$ for
every $r \in \mathcal R'$ whose reactants $\rho(r)$ are already included, and the rounds stop when
one changes nothing or after $|X|$ rounds. It is the attribute closure of $Y$ under the rules
$\rho(r) \to \pi(r)$ for $r \in \mathcal R'$ (`Cslib.Databases.attrClosure`). The closure of the
food set $F$ is $\mathrm{cl}_{\mathcal R'}(F)$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (The basic RAF algorithm)][hordijk2015algorithms]. -/
def closure (S : Finset R) (Y : Finset X) : Finset X :=
  attrClosure (S.image fun r ↦ (⟨Q.reactants r, Q.products r⟩ : FD X)) Y

lemma subset_closure (S : Finset R) (Y : Finset X) : Y ⊆ Q.closure S Y :=
  subset_attrClosure _ _

lemma products_subset_closure {S : Finset R} {Y : Finset X} {r : R} (hr : r ∈ S)
    (h : Q.reactants r ⊆ Q.closure S Y) : Q.products r ⊆ Q.closure S Y :=
  rhs_subset_attrClosure (g := ⟨Q.reactants r, Q.products r⟩)
    (Finset.mem_image_of_mem (fun r ↦ (⟨Q.reactants r, Q.products r⟩ : FD X)) hr) h

lemma closure_subset {S : Finset R} {Y Z : Finset X} (hY : Y ⊆ Z)
    (hZ : ∀ r ∈ S, Q.reactants r ⊆ Z → Q.products r ⊆ Z) : Q.closure S Y ⊆ Z :=
  attrClosure_subset_of_closed hY fun g hg hl ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hg
    exact hZ r hr hl

/-- **The closure is the smallest closed set.** For a set $\mathcal R'$ of reactions of a catalytic
reaction system on a finite type of molecule types and a set $Y$ of molecule types, a molecule type
lies in the closure $\mathrm{cl}_{\mathcal R'}(Y)$ exactly when it lies in every set $Z \supseteq Y$
that contains the products $\pi(r)$ of every $r \in \mathcal R'$ whose reactants $\rho(r)$ it
contains.

Source: derived here. -/
lemma mem_closure_iff {S : Finset R} {Y : Finset X} {x : X} :
    x ∈ Q.closure S Y ↔
      ∀ Z : Finset X, Y ⊆ Z → (∀ r ∈ S, Q.reactants r ⊆ Z → Q.products r ⊆ Z) → x ∈ Z :=
  ⟨fun hx _ hY hZ ↦ Q.closure_subset hY hZ hx,
    fun h ↦ h _ (Q.subset_closure S Y) fun _ hr hρ ↦ Q.products_subset_closure hr hρ⟩

lemma closure_mono {S T : Finset R} (h : S ⊆ T) (Y : Finset X) :
    Q.closure S Y ⊆ Q.closure T Y :=
  Q.closure_subset (Q.subset_closure T Y) fun _ hr hρ ↦ Q.products_subset_closure (h hr) hρ

lemma closure_subset_union_productsOf (S : Finset R) (Y : Finset X) :
    Q.closure S Y ⊆ Y ∪ Q.productsOf S :=
  Q.closure_subset Finset.subset_union_left fun _ hr _ ↦
    (Q.products_subset_productsOf hr).trans Finset.subset_union_right

/-- **Food-generated set of reactions.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of
a catalytic reaction system on a finite type of molecule types with food set $F$. A set
$\mathcal R'$ of reactions is food-generated when every reactant of every reaction of $\mathcal R'$
lies in the closure $\mathrm{cl}_{\mathcal R'}(F)$ of the food set under $\mathcal R'$: it is in $F$
or can be formed from $F$ by reactions of $\mathcal R'$ alone.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Background, food-generated (F))][hordijk2015algorithms]. -/
def IsFoodGenerated (S : Finset R) : Prop :=
  ∀ r ∈ S, Q.reactants r ⊆ Q.closure S Q.food

/-- **A food-generated set produces exactly its closure.** If a set $\mathcal R'$ of reactions of a
catalytic reaction system on a finite type of molecule types is food-generated, that is, every
reactant of every reaction of $\mathcal R'$ lies in the closure of the food set under $\mathcal R'$,
then $\mathrm{cl}_{\mathcal R'}(F) = F \cup \pi(\mathcal R')$, where $F$ is the food set,
$\mathrm{cl}_{\mathcal R'}(F)$ the closure of $F$ under $\mathcal R'$ and $\pi(\mathcal R')$ the set
of products of the reactions of $\mathcal R'$.

Source: derived here; [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing
autocatalytic sets* (Pseudo-RAFs, proof of Lemma 1)][hordijk2015algorithms] uses this equality,
citing Lemma 3.1 of its reference 29. -/
lemma closure_eq_of_isFoodGenerated {S : Finset R} (h : Q.IsFoodGenerated S) :
    Q.closure S Q.food = Q.food ∪ Q.productsOf S := by
  refine Finset.Subset.antisymm (Q.closure_subset_union_productsOf S Q.food) ?_
  refine Finset.union_subset (Q.subset_closure S Q.food) (Finset.biUnion_subset.mpr ?_)
  exact fun r hr ↦ Q.products_subset_closure hr (h r hr)

variable [DecidableEq R]

instance instDecidablePredIsFoodGenerated : DecidablePred Q.IsFoodGenerated := fun _ ↦ by
  unfold IsFoodGenerated
  infer_instance

/-- **RAF set.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of a catalytic reaction
system on a finite type of molecule types, $C$ its catalysis relation and $F$ its food set. A set
$\mathcal R'$ of reactions is an RAF (reflexively autocatalytic and food-generated set) when it is
nonempty and every reaction $r \in \mathcal R'$ has $\rho(r) \subseteq \mathrm{cl}_{\mathcal R'}(F)$
and some catalyst $x \in \mathrm{cl}_{\mathcal R'}(F)$, $(x, r) \in C$, where
$\mathrm{cl}_{\mathcal R'}(F)$ is the closure of $F$ under the reactions of $\mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Background; The basic RAF algorithm)][hordijk2015algorithms]. -/
def IsRAF (S : Finset R) : Prop :=
  S.Nonempty ∧ ∀ r ∈ S, Q.Supported (Q.closure S Q.food) r

instance instDecidablePredIsRAF : DecidablePred Q.IsRAF := fun _ ↦ by
  unfold IsRAF
  infer_instance

/-- **The RAF operator $f$.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of a catalytic
reaction system on a finite type of molecule types, $C$ its catalysis relation and $F$ its food set.
For a set $\mathcal R'$ of reactions,
$$f(\mathcal R') = \{ r \in \mathcal R' : \exists (x, r) \in C,\ \rho(r) \cup \{x\} \subseteq
\mathrm{cl}_{\mathcal R'}(F)\},$$
the reactions of $\mathcal R'$ whose reactants and some catalyst lie in the closure
$\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under the reactions of $\mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (The basic RAF algorithm; A modified RAF algorithm, Lemma 2)][hordijk2015algorithms]. -/
def rafFilter (S : Finset R) : Finset R :=
  S.filter (Q.Supported (Q.closure S Q.food))

lemma rafFilter_subset (S : Finset R) : Q.rafFilter S ⊆ S :=
  Finset.filter_subset _ _

/-- **The RAF operator is monotone.** For a catalytic reaction system on a finite type of molecule
types with food set $F$, let $f(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose
reactants and some catalyst lie in the closure $\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under
$\mathcal R'$. Then $\mathcal R_1 \subseteq \mathcal R_2$ implies
$f(\mathcal R_1) \subseteq f(\mathcal R_2)$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, Lemma 2)][hordijk2015algorithms]. -/
lemma rafFilter_mono {S T : Finset R} (h : S ⊆ T) : Q.rafFilter S ⊆ Q.rafFilter T := by
  intro r hr
  rw [rafFilter, Finset.mem_filter] at hr ⊢
  exact ⟨h hr.1, hr.2.mono _ (Q.closure_mono h Q.food)⟩

/-- **RAFs are the nonempty fixed points of $f$.** For a catalytic reaction system on a finite type
of molecule types with food set $F$, let $f(\mathcal R')$ be the set of reactions of $\mathcal R'$
whose reactants and some catalyst lie in the closure $\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under
$\mathcal R'$. A set $\mathcal R'$ of reactions is an RAF exactly when it is nonempty and
$f(\mathcal R') = \mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (The basic RAF algorithm)][hordijk2015algorithms], which states that a nonempty fixed point of
$f$ is an RAF; the other direction is derived here. -/
lemma isRAF_iff_rafFilter_eq (S : Finset R) : Q.IsRAF S ↔ S.Nonempty ∧ Q.rafFilter S = S := by
  rw [IsRAF, rafFilter, Finset.filter_eq_self]

end CatalyticReactionSystem

end Domains.Biology.SystemsBiology
