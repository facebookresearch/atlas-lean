/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.WithBot
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Panel selection instances, selection algorithms and leximin optimality

A panel selection instance has a finite pool of people, a panel size `k`, a finite set of
features, the set `N_f` of people having each feature `f`, and a lower and an upper quota `ℓ_f`
and `u_f` for each feature; a panel is a set of `k` people that meets every quota, and an
instance is required to have at least one panel. A selection algorithm outputs a random panel on
every instance. The selection probability of a person is the probability that the person is on
that panel, and the probability allocation maps each person to their selection probability. A
fairness measure scores the probability allocations of each instance in `ℝ ∪ {-∞}`, and the
leximin order compares two probability allocations through their vectors of selection
probabilities sorted in increasing order.

## Main definitions

* `PanelInstance Person Feature`: a panel selection instance with pool `Person` and features
  `Feature`.
* `PanelInstance.IsPanel` and `PanelInstance.Panel`: the panels of an instance.
* `SelectionAlgorithm`, `selectionProbability` and `IsProbabilityAllocation`: selection
  algorithms, given by their output distributions; selection probabilities; and the probability
  allocations of an instance.
* `FairnessMeasure` and `IsOptimal`: fairness measures and optimal selection algorithms.
* `sortedAllocation`, `LeximinLE` and `IsLeximinOptimal`: the leximin order and leximin-optimal
  probability allocations.

## Conventions

The pool of an instance is the finite type `Person`, so `n = Fintype.card Person`, and its
features form the finite type `Feature`. Selection algorithms, fairness measures and optimality
quantify over every instance with pool `Person` and features `Feature`; the source's
quantification over all instances corresponds to taking these definitions for every pair of
finite types. A selection algorithm is represented by its output distributions, one for each
instance. The value `-∞` of a fairness measure is the bottom element `⊥` of `WithBot ℝ`.

## References

* B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting
  citizens' assemblies", Nature 596 (2021) 548–552: "Algorithmic framework" ("Definitions") and
  "Deployable selection algorithm"; Supplementary Information, Sections 1, 2 and 9.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PanelSelection

open Finset

/-! ### Instances and panels -/

/-- **Panel selection instance.** Fix a finite pool $N$ and a finite set of features.
An instance specifies a panel size $k$ and, for each feature $f$, its set of members
$N_f\subseteq N$ and natural-number quotas $\ell_f$ and $u_f$. It requires at least one
subset $P$ of size $k$ satisfying $\ell_f\leq |P\cap N_f|\leq u_f$ for every feature $f$.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article), where the pool is
$N=\{1,\ldots,n\}$ and the features form a finite set. -/
structure PanelInstance (Person Feature : Type*) [Fintype Person] [DecidableEq Person]
    [Fintype Feature] where
  /-- The number of people required on a panel. -/
  k : ℕ
  /-- The set of people having a given feature. -/
  featureSet : Feature → Finset Person
  /-- The lower quota for a given feature. -/
  lower : Feature → ℕ
  /-- The upper quota for a given feature. -/
  upper : Feature → ℕ
  /-- The instance has at least one panel. -/
  exists_panel : ∃ P : Finset Person, #P = k ∧
    ∀ f, lower f ≤ #(P ∩ featureSet f) ∧ #(P ∩ featureSet f) ≤ upper f

namespace PanelInstance

variable {Person Feature : Type*} [Fintype Person] [DecidableEq Person] [Fintype Feature]

/-- **Panel.** In a panel selection instance with panel size $k$, a panel is a subset $P$ of
size $k$ such that, for each feature, the number of its members in $P$ lies between that
feature's lower and upper quotas, inclusive.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
def IsPanel (I : PanelInstance Person Feature) (P : Finset Person) : Prop :=
  #P = I.k ∧ ∀ f, I.lower f ≤ #(P ∩ I.featureSet f) ∧ #(P ∩ I.featureSet f) ≤ I.upper f

-- The panels of `I`, as a type.
abbrev Panel (I : PanelInstance Person Feature) : Type _ :=
  {P : Finset Person // I.IsPanel P}

instance (I : PanelInstance Person Feature) : DecidablePred I.IsPanel :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance (I : PanelInstance Person Feature) : Nonempty I.Panel :=
  let ⟨P, hP⟩ := I.exists_panel
  ⟨⟨P, hP⟩⟩

end PanelInstance

open PanelInstance

variable {Person Feature : Type*} [Fintype Person] [DecidableEq Person] [Fintype Feature]

/-! ### Selection algorithms and probability allocations -/

/-- **Selection algorithm.** Fix a finite pool and a finite set of features. A selection
algorithm is represented by a family of output distributions: for every panel selection
instance on that pool and those features, it assigns a probability distribution on its panels.

Source: introduced here, for the selection algorithms of B. Flanigan, P. Gölz, A. Gupta, B. Hennig
and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", Nature 596 (2021)
548–552 (the version read: the copy in PubMed Central), "Algorithmic framework", "Definitions", and
Supplementary Information, Section 2 (the version read: the Supplementary Information file of the
published article), which are stated there as algorithms that take every instance as input. -/
def SelectionAlgorithm (Person Feature : Type*) [Fintype Person] [DecidableEq Person]
    [Fintype Feature] : Type _ :=
  (I : PanelInstance Person Feature) → PMF I.Panel

/-- **Selection probability.** For a distribution on the panels of an instance, a person's
selection probability is the probability that a panel drawn from the distribution contains
that person.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
noncomputable def selectionProbability {I : PanelInstance Person Feature} (D : PMF I.Panel)
    (i : Person) : ℝ :=
  (D.toOuterMeasure {P | i ∈ (P : Finset Person)}).toReal

/-- **Probability allocation.** A real-valued function on the people in an instance is a
probability allocation if there is one distribution on its panels under which each person's
selection probability equals the value of the function at that person.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
def IsProbabilityAllocation (I : PanelInstance Person Feature) (p : Person → ℝ) : Prop :=
  ∃ D : PMF I.Panel, ∀ i, selectionProbability D i = p i

/-- **Probability allocation of a selection algorithm.** For a selection algorithm $A$ and a panel
selection instance $I$, the probability allocation of $A$ on $I$ is the probability allocation of
$I$ realized by the distribution $A(I)$ on the panels of $I$: it gives each person $i$ of the pool
the probability that a panel drawn from $A(I)$ contains $i$.

Source: as defined on the repository page `is-probability-allocation.md` in the folder
`panel-selection-by-sortition/` of
`graph/roadmap/GameTheory/social-choice/computational-social-choice/`, which credits
[B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, *Fair algorithms for selecting
citizens' assemblies*][flanigan2021fair] ("Algorithmic framework", "Definitions", and
Supplementary Information, §2) (not read; unverified). -/
noncomputable def SelectionAlgorithm.allocation (A : SelectionAlgorithm Person Feature)
    (I : PanelInstance Person Feature) : {p : Person → ℝ // IsProbabilityAllocation I p} :=
  ⟨fun i => selectionProbability (A I) i, A I, fun _ => rfl⟩

/-! ### Fairness measures and optimality -/

/-- **Fairness measure.** Fix a finite pool and a finite set of features. A fairness measure
assigns to every instance on them a function from its attainable probability allocations to
$\mathbb{R}\cup\{-\infty\}$, with larger scores preferred.

Source: introduced here, for functions on the probability allocations of each instance, after
B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting
citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed Central),
"Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the version
read: the Supplementary Information file of the published article), which is stated there for a
family of functions $[0,1]^n\to\mathbb{R}\cup\{-\infty\}$, where $n$ is the pool size, one for each
instance, applied to the probability allocations of that instance. -/
def FairnessMeasure (Person Feature : Type*) [Fintype Person] [DecidableEq Person]
    [Fintype Feature] : Type _ :=
  (I : PanelInstance Person Feature) → {p : Person → ℝ // IsProbabilityAllocation I p} → WithBot ℝ

/-- **Optimal selection algorithm.** Fix a finite pool, a finite set of features and a fairness
measure. A selection algorithm is optimal if, on each instance on those types, the score of
its allocation is at least the score of every other algorithm's allocation on the same instance.

Source: introduced here, for the optimal selection algorithms of B. Flanigan, P. Gölz, A. Gupta,
B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", Nature 596
(2021) 548–552 (the version read: the copy in PubMed Central), "Algorithmic framework",
"Definitions", which are stated there for all instances at once. -/
def IsOptimal (F : FairnessMeasure Person Feature) (A : SelectionAlgorithm Person Feature) :
    Prop :=
  ∀ (I : PanelInstance Person Feature) (B : SelectionAlgorithm Person Feature),
    F I (B.allocation I) ≤ F I (A.allocation I)

/-! ### The leximin order -/

/-- **Sorted allocation.** Given a real-valued score function on a finite pool, list one score
per person in nondecreasing order, retaining repetitions.

Source: introduced here, for the sorted allocations of B. Flanigan, P. Gölz, A. Gupta, B. Hennig
and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", Nature 596 (2021)
548–552, Supplementary Information, Section 9 (the version read: the Supplementary Information
file of the published article), which are stated there for probability allocations. -/
noncomputable def sortedAllocation (p : Person → ℝ) : List ℝ :=
  (univ.val.map p).sort (· ≤ ·)

/-- **Leximin order.** For two real-valued score functions on the same finite pool, the first
is no fairer than the second if their nondecreasing lists of scores are equal or the first
list precedes the second in strict lexicographic order.

Source: introduced here, for the leximin order of B. Flanigan, P. Gölz, A. Gupta, B. Hennig and
A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", Nature 596 (2021) 548–552
(the version read: the copy in PubMed Central), "Deployable selection algorithm", and
Supplementary Information, Section 9 (the version read: the Supplementary Information file of the
published article), which is stated there for probability allocations. -/
def LeximinLE (p q : Person → ℝ) : Prop :=
  sortedAllocation p = sortedAllocation q ∨
    List.Lex (· < ·) (sortedAllocation p) (sortedAllocation q)

/-- **Leximin-optimal allocation.** A real-valued function on the people in an instance is
leximin-optimal if it is an attainable probability allocation and the nondecreasing list of
its values is lexicographically at least that of every attainable allocation of the instance.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Deployable selection algorithm", and Supplementary Information, Section 9 (the version
read: the Supplementary Information file of the published article). -/
def IsLeximinOptimal (I : PanelInstance Person Feature) (p : Person → ℝ) : Prop :=
  IsProbabilityAllocation I p ∧ ∀ q, IsProbabilityAllocation I q → LeximinLE q p

end MathlibExt.GameTheory.SocialChoice.PanelSelection
