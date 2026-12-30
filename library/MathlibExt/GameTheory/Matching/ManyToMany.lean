/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Many-to-many matching: pairwise and setwise stability, and the fixed-point operator

Workers and firms each have a strict preference over the sets of agents of the other side. A
matching gives each worker a set of firms and each firm a set of workers, consistently. This file
defines the notions of stability of Echenique and Oviedo for these markets, their fixed-point
operator on pre-matchings, and proves that its fixed points are individually rational matchings.

Preferences are the strict total orders of `MathlibExt.Order.StrictTotalOrder` on finite sets of
partners:
`(m.prefW w).lt A B` says that worker `w` strictly prefers the set of firms `A` to `B`.

## Main definitions

* `choice P S`: the most preferred subset of `S`, `Ch(S, P)`.
* `Market`, `Matching`: the market and its matchings.
* `Matching.IsIndividuallyRational`, `Matching.IsPairwiseBlock`, `Matching.IsPairwiseStable`,
  `Matching.IsBlock`, `Matching.IsCore`, `Matching.IsSetwiseBlock`, `Matching.IsSetwiseStable`,
  `IsSubstitutable`: individual rationality, pairwise blocks and stability, blocks and the core,
  setwise blocks and stability, and substitutable preferences.
* `PreMatching`, `Market.willingWorkers`, `Market.willingFirms`, `Market.operator`,
  `Market.fixPointSet`, `Market.StopsAt`, `PreMatching.allFirms`, `PreMatching.allWorkers`: the
  operator `T` on pre-matchings, its fix-point set `E(P)`, and the `T`-algorithm.

## Main results

* `Market.exists_matching_of_mem_fixPointSet`: every fixed point of `T` is an individually
  rational matching.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

/-! ### Choice from a strict preference over sets -/

section Choice

variable {α : Type*}

-- Every nonempty finite family of sets has a most preferred member under a strict total order.
theorem exists_best (P : StrictTotalOrder (Finset α)) (s : Finset (Finset α))
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, x ≠ m → P.lt m x := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨⟨m, hm⟩, -, hmin⟩ := WellFounded.has_min
    (s.finite_toSet.wellFoundedOn (r := P.lt)) Set.univ ⟨⟨x, hx⟩, trivial⟩
  exact ⟨m, hm, fun y hy hne => (P.total hne).resolve_left fun h => hmin ⟨y, hy⟩ trivial h⟩

/-- **Choice from a strict preference over sets.** Let $P$ be a strict preference over the finite
subsets of a set $X$: a strict total order, irreflexive, transitive and relating any two distinct
sets one way or the other, where $A \mathrel{P} B$ says that $A$ is preferred to $B$. For a
finite set $S \subseteq X$, $\mathrm{Ch}(S, P)$ is the most preferred subset of $S$: the unique
$S' \subseteq S$ with $S' \mathrel{P} S''$ for every subset $S'' \ne S'$ of $S$.

Source: introduced here, for the most preferred subset $\mathrm{Ch}(S, P(a))$ of a set $S$ of
partners of an agent $a$ of F. Echenique and J. Oviedo, *A theory of stability in many-to-many
matching markets*, Theoretical Economics 1 (2006), 233–273, Section 3.1 (the published version,
open access, the version read), which is stated there for the subsets of a finite set of
partners. -/
noncomputable def choice (P : StrictTotalOrder (Finset α)) (S : Finset α) : Finset α :=
  Classical.choose (exists_best P S.powerset ⟨∅, empty_mem_powerset S⟩)

-- The choice from `S` is a subset of `S`, preferred to every other subset of `S`.
theorem choice_spec (P : StrictTotalOrder (Finset α)) (S : Finset α) :
    choice P S ⊆ S ∧ ∀ T ⊆ S, T ≠ choice P S → P.lt (choice P S) T := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_best P S.powerset ⟨∅, empty_mem_powerset S⟩)
  exact ⟨mem_powerset.mp h1, fun T hT hne => h2 T (mem_powerset.mpr hT) hne⟩

-- The choice from `S` is a subset of `S`.
theorem choice_subset (P : StrictTotalOrder (Finset α)) (S : Finset α) : choice P S ⊆ S :=
  (choice_spec P S).1

-- A subset of `S` preferred to every other subset of `S` is the choice from `S`.
theorem choice_eq_of_forall_lt (P : StrictTotalOrder (Finset α)) {S C : Finset α} (hC : C ⊆ S)
    (h : ∀ T ⊆ S, T ≠ C → P.lt C T) : choice P S = C := by
  by_contra hne
  have h1 := (choice_spec P S).2 C hC (Ne.symm hne)
  have h2 := h (choice P S) (choice_subset P S) hne
  exact P.irrefl _ (P.trans h1 h2)

-- If the choice from `S` lies in `S' ⊆ S`, it is also the choice from `S'`.
theorem choice_eq_of_subset (P : StrictTotalOrder (Finset α)) {S S' : Finset α}
    (h1 : choice P S ⊆ S') (h2 : S' ⊆ S) : choice P S' = choice P S :=
  choice_eq_of_forall_lt P h1 fun T hT hne => (choice_spec P S).2 T (hT.trans h2) hne

-- Choosing twice is choosing once.
theorem choice_choice (P : StrictTotalOrder (Finset α)) (S : Finset α) :
    choice P (choice P S) = choice P S :=
  choice_eq_of_subset P subset_rfl (choice_subset P S)

end Choice

/-! ### Markets, matchings and stability -/

/-- **Many-to-many matching market.** Let the workers form a set $W$ and the firms a set $F$,
disjoint from $W$. A market gives each worker $w$ a strict preference $P(w)$ over the finite
subsets of $F$, and each firm $f$ a strict preference $P(f)$ over the finite subsets of $W$: a
strict total order, irreflexive, transitive and relating any two distinct sets one way or the
other, where $A \mathrel{P(a)} B$ says that agent $a$ prefers the set of partners $A$ to $B$. The
weak version $R(a)$ has $A \mathrel{R(a)} B$ when $A = B$ or $A \mathrel{P(a)} B$. There are no
quotas besides those built into preferences.

Source: introduced here, for the model of F. Echenique and J. Oviedo, *A theory of stability in
many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 3.1 (the
published version, open access, the version read), which is stated there for finite sets of
workers and firms. -/
structure Market (W F : Type*) where
  /-- Each worker's strict preference $P(w)$ over the finite sets of firms. -/
  prefW : W → StrictTotalOrder (Finset F)
  /-- Each firm's strict preference $P(f)$ over the finite sets of workers. -/
  prefF : F → StrictTotalOrder (Finset W)

/-- **Many-to-many matching.** Let the workers form a set $W$ and the firms a set $F$. A matching
$\mu$ assigns to each worker $w$ a finite set $\mu(w) \subseteq F$ of firms and to each firm $f$ a
finite set $\mu(f) \subseteq W$ of workers, with $f \in \mu(w)$ if and only if $w \in \mu(f)$.

Source: introduced here, for the matchings of F. Echenique and J. Oviedo, *A theory of stability
in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 3.1 (the
published version, open access, the version read), which are stated there for finite sets of
workers and firms. -/
structure Matching (W F : Type*) where
  /-- The finite set $\mu(w)$ of firms of each worker $w$. -/
  firms : W → Finset F
  /-- The finite set $\mu(f)$ of workers of each firm $f$. -/
  workers : F → Finset W
  mem_firms_iff : ∀ w f, f ∈ firms w ↔ w ∈ workers f

namespace Matching

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

/-- **Individually rational matching.** In a many-to-many matching market with workers $W$, firms
$F$ and preferences $P$, a matching $\mu$ is individually rational if every agent $a$ keeps all
its partners: $\mu(a) = \mathrm{Ch}(\mu(a), P(a))$, the most preferred subset of $\mu(a)$.

Source: introduced here, for the individually rational matchings of F. Echenique and J. Oviedo,
*A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006),
233–273, Section 3.2 (the published version, open access, the version read), which are stated
there for finite sets of workers and firms. -/
def IsIndividuallyRational (μ : Matching W F) : Prop :=
  (∀ w, choice (m.prefW w) (μ.firms w) = μ.firms w) ∧
    ∀ f, choice (m.prefF f) (μ.workers f) = μ.workers f

/-- **Pairwise block.** In a many-to-many matching market with workers $W$, firms $F$ and
preferences $P$, a pair $(w, f)$ of a worker and a firm with $w \notin \mu(f)$ is a pairwise block
of a matching $\mu$ if $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$ and
$f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$: both would add the other, possibly dropping some of
their partners.

Source: introduced here, for the pairwise blocks of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Section 3.2 (the published version, open access, the version read), which are stated there for
finite sets of workers and firms. -/
def IsPairwiseBlock (μ : Matching W F) (w : W) (f : F) : Prop :=
  w ∉ μ.workers f ∧ w ∈ choice (m.prefF f) (insert w (μ.workers f)) ∧
    f ∈ choice (m.prefW w) (insert f (μ.firms w))

/-- **Pairwise stable matching.** In a many-to-many matching market with workers $W$, firms $F$
and preferences $P$, a matching $\mu$ is pairwise stable if it is individually rational,
$\mu(a) = \mathrm{Ch}(\mu(a), P(a))$ for every agent $a$, and no pair $(w, f)$ with
$w \notin \mu(f)$ has $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$ and
$f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$.

Source: introduced here, for the pairwise stable matchings of F. Echenique and J. Oviedo, *A
theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 3.1 (the published version, open access, the version read), which are stated there
for finite sets of workers and firms. -/
def IsPairwiseStable (μ : Matching W F) : Prop :=
  μ.IsIndividuallyRational m ∧ ∀ w f, ¬ μ.IsPairwiseBlock m w f

/-- **Block of a matching.** In a many-to-many matching market with workers $W$, firms $F$ and
preferences $P$, with weak versions $R$, a block of a matching $\mu$ is a triple
$\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$
and a matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that every agent of $W' \cup F'$ is
matched by $\mu'$ only within $W' \cup F'$, $\mu'(w) \subseteq F'$ for $w \in W'$ and
$\mu'(f) \subseteq W'$ for $f \in F'$, and weakly prefers its partners in $\mu'$,
$\mu'(s) \mathrel{R(s)} \mu(s)$ for every $s \in W' \cup F'$, with
$\mu'(s) \mathrel{P(s)} \mu(s)$ for some $s \in W' \cup F'$.

Source: introduced here, for the blocks of F. Echenique and J. Oviedo, *A theory of stability in
many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Definition 3.2 (the
published version, open access, the version read), which are stated there for finite sets of
workers and firms. -/
def IsBlock (μ : Matching W F) (W' : Finset W) (F' : Finset F) (μ' : Matching W F) : Prop :=
  (W'.Nonempty ∨ F'.Nonempty) ∧
    (∀ w ∈ W', μ'.firms w ⊆ F' ∧
      (μ'.firms w = μ.firms w ∨ (m.prefW w).lt (μ'.firms w) (μ.firms w))) ∧
    (∀ f ∈ F', μ'.workers f ⊆ W' ∧
      (μ'.workers f = μ.workers f ∨ (m.prefF f).lt (μ'.workers f) (μ.workers f))) ∧
    ((∃ w ∈ W', (m.prefW w).lt (μ'.firms w) (μ.firms w)) ∨
      ∃ f ∈ F', (m.prefF f).lt (μ'.workers f) (μ.workers f))

/-- **Core matching.** In a many-to-many matching market with workers $W$, firms $F$ and
preferences $P$, a matching $\mu$ is a core matching if it has no block: no triple
$\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$ and a
matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that
every $s \in W' \cup F'$ has $\mu'(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{R(s)} \mu(s)$,
and some $s \in W' \cup F'$ has $\mu'(s) \mathrel{P(s)} \mu(s)$.

Source: introduced here, for the core matchings of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 3.3 (the published version, open access, the version read), which are stated there
for finite sets of workers and firms. -/
def IsCore (μ : Matching W F) : Prop :=
  ∀ (W' : Finset W) (F' : Finset F) (μ' : Matching W F), ¬ μ.IsBlock m W' F' μ'

/-- **Setwise block of a matching.** In a many-to-many matching market with workers $W$, firms $F$
and preferences $P$, a setwise block of a matching $\mu$ is a triple
$\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$
and a matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that every agent $s$ of
$W' \cup F'$ forms its new matches within $W' \cup F'$, $\mu'(s) \setminus \mu(s) \subseteq
W' \cup F'$, strictly prefers its partners in $\mu'$, $\mu'(s) \mathrel{P(s)} \mu(s)$, and keeps
all of them, $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$.

Source: introduced here, for the setwise blocks of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 4.1 (the published version, open access, the version read), which are stated there
for finite sets of workers and firms. -/
def IsSetwiseBlock (μ : Matching W F) (W' : Finset W) (F' : Finset F) (μ' : Matching W F) :
    Prop :=
  (W'.Nonempty ∨ F'.Nonempty) ∧
    (∀ w ∈ W', μ'.firms w \ μ.firms w ⊆ F' ∧ (m.prefW w).lt (μ'.firms w) (μ.firms w) ∧
      choice (m.prefW w) (μ'.firms w) = μ'.firms w) ∧
    ∀ f ∈ F', μ'.workers f \ μ.workers f ⊆ W' ∧ (m.prefF f).lt (μ'.workers f) (μ.workers f) ∧
      choice (m.prefF f) (μ'.workers f) = μ'.workers f

/-- **Setwise stable matching.** In a many-to-many matching market with workers $W$, firms $F$
and preferences $P$, a matching $\mu$ is setwise stable if it is individually rational,
$\mu(a) = \mathrm{Ch}(\mu(a), P(a))$ for every agent $a$, and has no setwise block: no triple
$\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$ and a
matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that every
$s \in W' \cup F'$ has $\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$,
$\mu'(s) \mathrel{P(s)} \mu(s)$ and $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$.

Source: introduced here, for the setwise-stable matchings of F. Echenique and J. Oviedo, *A theory
of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 4.2 (the published version, open access, the version read), which are stated there
for finite sets of workers and firms. -/
def IsSetwiseStable (μ : Matching W F) : Prop :=
  μ.IsIndividuallyRational m ∧
    ∀ (W' : Finset W) (F' : Finset F) (μ' : Matching W F), ¬ μ.IsSetwiseBlock m W' F' μ'

end Matching

/-- **Substitutable preference.** Let $P$ be a strict preference over the finite subsets of a set
$X$ of possible partners of an agent. $P$ is substitutable if for all finite sets
$S \subseteq S' \subseteq X$ and every $b \in X$, $b \in \mathrm{Ch}(S' \cup \{b\}, P)$ implies
$b \in \mathrm{Ch}(S \cup \{b\}, P)$: a partner chosen from a larger set is chosen from a
smaller one.

Source: introduced here, for the substitutable preferences of F. Echenique and J. Oviedo, *A theory
of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Definition 3.4 (the published version, open access, the version read), which are stated there for
the subsets of a finite set of partners. -/
def IsSubstitutable {α : Type*} [DecidableEq α] (P : StrictTotalOrder (Finset α)) : Prop :=
  ∀ S S' : Finset α, S ⊆ S' → ∀ b, b ∈ choice P (insert b S') → b ∈ choice P (insert b S)

/-! ### Pre-matchings and the fixed-point operator -/

/-- **Pre-matching.** Let the workers form a set $W$ and the firms a set $F$. A pre-matching is a
pair $\nu = (\nu_F, \nu_W)$ of maps $\nu_F$, from $F$ to the finite subsets of $W$, and $\nu_W$,
from $W$ to the finite subsets of $F$, with no consistency required between them. Write
$\nu(f) = \nu_F(f)$ and $\nu(w) = \nu_W(w)$.

Source: introduced here, for the pre-matchings of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Section 5.1 (the published version, open access, the version read), which are stated there for
finite sets of workers and firms. -/
structure PreMatching (W F : Type*) where
  /-- The finite set $\nu_F(f)$ of workers of each firm $f$. -/
  workers : F → Finset W
  /-- The finite set $\nu_W(w)$ of firms of each worker $w$. -/
  firms : W → Finset F

-- A matching as a pre-matching.
def Matching.toPreMatching {W F : Type*} (μ : Matching W F) : PreMatching W F :=
  ⟨μ.workers, μ.firms⟩

-- A pre-matching is a matching exactly when `f ∈ ν(w)` if and only if `w ∈ ν(f)`.
theorem PreMatching.exists_toPreMatching_eq_iff {W F : Type*} (ν : PreMatching W F) :
    (∃ μ : Matching W F, μ.toPreMatching = ν) ↔ ∀ w f, f ∈ ν.firms w ↔ w ∈ ν.workers f := by
  constructor
  · rintro ⟨μ, rfl⟩
    exact μ.mem_firms_iff
  · intro h
    exact ⟨⟨ν.firms, ν.workers, h⟩, rfl⟩

namespace PreMatching

variable {W F : Type*} [Fintype W] [Fintype F]

/-- **The starting pre-matching with every firm offered to every worker.** Let the workers form a
finite set $W$ and the firms a finite set $F$. The pre-matching $\nu_0$ has $\nu_0(f) = \emptyset$
for every firm $f$ and $\nu_0(w) = F$ for every worker $w$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2, after Definition 5.1 (the published version,
open access, the version read). -/
def allFirms : PreMatching W F := ⟨fun _ => ∅, fun _ => univ⟩

/-- **The starting pre-matching with every worker offered to every firm.** Let the workers form a
finite set $W$ and the firms a finite set $F$. The pre-matching $\nu_1$ has $\nu_1(f) = W$ for
every firm $f$ and $\nu_1(w) = \emptyset$ for every worker $w$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2, after Definition 5.1 (the published version,
open access, the version read). -/
def allWorkers : PreMatching W F := ⟨fun _ => univ, fun _ => ∅⟩

end PreMatching

namespace Market

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F] (m : Market W F)

/-- **Workers willing to add a firm.** In a many-to-many matching market with a finite set $W$ of
workers, a finite set $F$ of firms and preferences $P$, for a pre-matching $\nu$ and a firm $f$,
$U(f, \nu)$ is the set of workers $w$ with $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$: those
who would add $f$ to their firms, possibly dropping others.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2 (the published version, open access, the
version read). -/
noncomputable def willingWorkers (ν : PreMatching W F) (f : F) : Finset W :=
  univ.filter fun w => f ∈ choice (m.prefW w) (insert f (ν.firms w))

/-- **Firms willing to hire a worker.** In a many-to-many matching market with a finite set $W$ of
workers, a finite set $F$ of firms and preferences $P$, for a pre-matching $\nu$ and a worker
$w$, $V(w, \nu)$ is the set of firms $f$ with $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$: those
that would hire $w$, possibly after firing some of their workers.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2 (the published version, open access, the
version read). -/
noncomputable def willingFirms (ν : PreMatching W F) (w : W) : Finset F :=
  univ.filter fun f => w ∈ choice (m.prefF f) (insert w (ν.workers f))

/-- **The fixed-point operator of many-to-many matching.** In a many-to-many matching market with a
finite set $W$ of workers, a finite set $F$ of firms and preferences $P$, the map $T$ on
pre-matchings is

$$(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f)), \qquad (T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w)),$$

where $U(f, \nu)$ is the set of workers $w$ with $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and
$V(w, \nu)$ the set of firms $f$ with $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2 (the published version, open access, the
version read). -/
noncomputable def operator (ν : PreMatching W F) : PreMatching W F where
  workers f := choice (m.prefF f) (m.willingWorkers ν f)
  firms w := choice (m.prefW w) (m.willingFirms ν w)

/-- **Fix-point set.** In a many-to-many matching market with a finite set $W$ of workers, a finite
set $F$ of firms and preferences $P$, the fix-point set $\mathcal E(P)$ is the set of
pre-matchings $\nu$ with $T\nu = \nu$, for the operator $T$ with
$(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and $(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2 (the published version, open access, the
version read). -/
def fixPointSet : Set (PreMatching W F) := {ν | m.operator ν = ν}

/-- **The `T`-algorithm stops.** In a many-to-many matching market with a finite set $W$ of
workers, a finite set $F$ of firms and preferences $P$, the $T$-algorithm iterates the operator
$T$ from a pre-matching $\nu$; it stops at a pre-matching $\nu'$ if $T^k \nu = \nu'$ for all
large $k$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 5.2, Definition 5.1 and the paragraph after it
(the published version, open access, the version read). -/
def StopsAt (ν ν' : PreMatching W F) : Prop :=
  ∃ K, ∀ k, K ≤ k → m.operator^[k] ν = ν'

-- If the `T`-algorithm stops at `ν'`, then `ν'` is a fixed point.
theorem mem_fixPointSet_of_stopsAt {ν ν' : PreMatching W F} (h : m.StopsAt ν ν') :
    ν' ∈ m.fixPointSet := by
  obtain ⟨K, hK⟩ := h
  have h1 := hK K le_rfl
  have h2 := hK (K + 1) (Nat.le_succ K)
  rw [Function.iterate_succ_apply', h1] at h2
  exact h2

/-- **Fixed points of the many-to-many operator are individually rational matchings.** In a
many-to-many matching market with a finite set $W$ of workers, a finite set $F$ of firms and
preferences $P$, every pre-matching $\nu$ in the fix-point set $\mathcal E(P)$, the pre-matchings
with $T\nu = \nu$ for the operator $T$ with $(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and
$(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, is a matching, $f \in \nu(w)$ if and only if
$w \in \nu(f)$, and it is individually rational, $\nu(a) = \mathrm{Ch}(\nu(a), P(a))$ for every
agent $a$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 11, Lemma 11.4 and its proof (the published
version, open access, the version read). -/
theorem exists_matching_of_mem_fixPointSet {ν : PreMatching W F} (hν : ν ∈ m.fixPointSet) :
    ∃ μ : Matching W F, μ.toPreMatching = ν ∧ μ.IsIndividuallyRational m := by
  have hT : m.operator ν = ν := hν
  have hf : ∀ f, ν.workers f = choice (m.prefF f) (m.willingWorkers ν f) := fun f => by
    conv_lhs => rw [← hT]
    rfl
  have hw : ∀ w, ν.firms w = choice (m.prefW w) (m.willingFirms ν w) := fun w => by
    conv_lhs => rw [← hT]
    rfl
  -- individual rationality: a choice is its own choice
  have irf : ∀ f, choice (m.prefF f) (ν.workers f) = ν.workers f := fun f => by
    rw [hf f, choice_choice]
  have irw : ∀ w, choice (m.prefW w) (ν.firms w) = ν.firms w := fun w => by
    rw [hw w, choice_choice]
  -- consistency
  have hcons : ∀ w f, f ∈ ν.firms w ↔ w ∈ ν.workers f := by
    intro w f
    constructor
    · intro hfw
      -- `f` is chosen from the firms willing to hire `w`
      have hfV : f ∈ m.willingFirms ν w := choice_subset _ _ ((hw w).symm ▸ hfw)
      have hwC : w ∈ choice (m.prefF f) (insert w (ν.workers f)) := (mem_filter.mp hfV).2
      -- `w` is willing to add `f`, since `f` already belongs to `ν(w) = Ch(ν(w))`
      have hwU : w ∈ m.willingWorkers ν f := by
        refine mem_filter.mpr ⟨mem_univ w, ?_⟩
        rw [insert_eq_of_mem hfw, irw w]
        exact hfw
      have hsub : insert w (ν.workers f) ⊆ m.willingWorkers ν f := by
        refine insert_subset hwU ?_
        rw [hf f]
        exact choice_subset _ _
      have hch : choice (m.prefF f) (m.willingWorkers ν f) ⊆ insert w (ν.workers f) := by
        rw [← hf f]
        exact subset_insert _ _
      have heq := choice_eq_of_subset (m.prefF f) hch hsub
      rw [heq, ← hf f] at hwC
      exact hwC
    · intro hwf
      have hwU : w ∈ m.willingWorkers ν f := choice_subset _ _ ((hf f).symm ▸ hwf)
      have hfC : f ∈ choice (m.prefW w) (insert f (ν.firms w)) := (mem_filter.mp hwU).2
      have hfV : f ∈ m.willingFirms ν w := by
        refine mem_filter.mpr ⟨mem_univ f, ?_⟩
        rw [insert_eq_of_mem hwf, irf f]
        exact hwf
      have hsub : insert f (ν.firms w) ⊆ m.willingFirms ν w := by
        refine insert_subset hfV ?_
        rw [hw w]
        exact choice_subset _ _
      have hch : choice (m.prefW w) (m.willingFirms ν w) ⊆ insert f (ν.firms w) := by
        rw [← hw w]
        exact subset_insert _ _
      have heq := choice_eq_of_subset (m.prefW w) hch hsub
      rw [heq, ← hw w] at hfC
      exact hfC
  exact ⟨⟨ν.firms, ν.workers, hcons⟩, rfl, irw, irf⟩

end Market

end MathlibExt.GameTheory.ManyToManyMatching
