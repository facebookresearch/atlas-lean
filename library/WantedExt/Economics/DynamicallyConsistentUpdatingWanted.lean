/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions

/-!
# Dynamically consistent Bayesian update rules for multiple priors

A maxmin expected utility preference evaluates an act by the worst expected utility over a
convex compact set of priors. After an event `E` is observed, a *Bayesian* update rule
replaces that set by a set of Bayesian conditionals of some of its members, keeping the
utility index. Dynamic consistency asks that an act optimal before the event stay optimal
after it, among the feasible acts that agree with it off the event.

`dynamicallyConsistent_iff_supportingPrior_attains` states that a Bayesian update rule is
dynamically consistent exactly when, at every choice problem, the conditional evaluation of
the chosen act is attained at the conditional of a prior under which that act already beat
every such alternative.

**This module states the source's Proposition 1 for a finite state space and a finite prize
set**, a narrowing of the source, which takes an arbitrary state space with an algebra `Σ`,
`Σ`-measurable bounded acts into the simple lotteries on an arbitrary consequence set, and
finitely additive priors. With `S` and `Z` finite, a prior is a point of `StdSimplex ℝ S`, so
it is automatically a finitely additive probability whose integral is linear, monotone and
constant-preserving; a utility index on prizes induces an affine evaluation of lotteries
through `expectedUtility`. On finite `S` take `Σ` to be the full powerset, so every act is
measurable and bounded. An event is a `Finset`, and
the source's sup metric on acts induces the product topology, so compactness of a set of
acts is compactness of its set of weight profiles in `S → Z → ℝ`.

The source's compactness and convexity hypotheses on the set of priors, on the feasible set
and on the posterior set are stated here rather than left to the proof. Without them the
characterization is false: the infimum defining the maxmin value need not be attained, so a
rule can be dynamically consistent while no posterior prior attains the posterior value.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1 (the Anscombe–Aumann framework, `P^W`, `P^MEU`, `N(≿)`,
`Δ(E)`, Bayesian conditionals, feasible sets, quadruples and update rules, Definitions 1–2
with footnote 9) and §2.2 (Axiom DC, Definitions 3–4, Proposition 1), pp. 266–269.
-/

@[expose] public section

namespace WantedExt.Economics.DynamicallyConsistentUpdatingWanted

open Convexity MathlibExt.Economics.ExpectedUtility

variable {S Z : Type*} [Fintype S] [DecidableEq S] [Fintype Z]

/-- A lottery on the prize set: a point of the standard simplex, so a finitely supported
probability distribution on `Z`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the set `X` of simple lotteries on `Z`. -/
abbrev Lottery (Z : Type*) := StdSimplex ℝ Z

/-- An act assigns a lottery to each state. On finite `S` take `Σ` to be the full
powerset. Every act is then `Σ`-measurable and bounded.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the set `𝒜` of acts. -/
abbrev Act (S Z : Type*) := S → Lottery Z

/-- A prior: a probability distribution on the finite state space, hence a finitely additive
probability whose integral is linear, monotone and constant-preserving.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the finitely additive probabilities of the
representation. -/
abbrev Prior (S : Type*) := StdSimplex ℝ S

/-- The weight profile of a prior, as a plain function on the finite state space. Convexity
and compactness of a set of priors are stated through this map, since `StdSimplex` carries
no topology of its own. -/
def priorWeights (q : Prior S) : S → ℝ := fun s => q.weights s

/-- The weight profile of an act. Convexity and compactness of a feasible set are stated
through this map; with `S` and `Z` finite the product topology on `S → Z → ℝ` is the topology
of the source's sup metric on acts. -/
def actWeights (f : Act S Z) : S → Z → ℝ := fun s z => (f s).weights z

/-- The expectation of a real state function under a prior. -/
abbrev expect (q : Prior S) (φ : S → ℝ) : ℝ := expectedUtility φ q

/-- The probability a prior gives an event. -/
def probOf (q : Prior S) (E : Finset S) : ℝ := ∑ s ∈ E, q.weights s

/-- The expected utility of an act under a prior, for a utility index on prizes: the source's
inner integral `∫ u ∘ f dq`. It is affine in the lottery at each state, because
`expectedUtility` is.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the representation. -/
def actUtility (u : Z → ℝ) (q : Prior S) (f : Act S Z) : ℝ :=
  expect q fun s => expectedUtility u (f s)

/-- The data of a nondegenerate maxmin expected utility preference: a utility index and a
nonempty convex compact set of priors.

The source's `C` is nonempty, convex and compact and is unique, and `u` is unique up to
positive affine transformations. Convexity and compactness are stated here because the
minimum of the representation need not be attained without them.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the representation of a member of `P^MEU`. -/
structure MEU (S Z : Type*) [Fintype S] [Fintype Z] where
  /-- The von Neumann–Morgenstern utility index on prizes. -/
  u : Z → ℝ
  /-- The set of priors. -/
  C : Set (Prior S)
  /-- The source's `C` is nonempty. -/
  C_nonempty : C.Nonempty
  /-- The source's `C` is convex. -/
  C_convex : Convex ℝ (priorWeights '' C)
  /-- The source's `C` is compact. -/
  C_compact : IsCompact (priorWeights '' C)
  /-- Nondegeneracy: the utility index is not constant. -/
  nondegenerate : ∃ z z' : Z, u z ≠ u z'

/-- The maxmin value of an act: the least expected utility over the priors. The infimum is
attained, because `C` is nonempty and its weight profiles form a compact set on which the
expected utility of an act is continuous; so the junk value `⨅` would take on an unbounded
set does not arise here.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the displayed representation. -/
noncomputable def MEU.value (m : MEU S Z) (f : Act S Z) : ℝ :=
  ⨅ q : m.C, actUtility m.u (q : Prior S) f

/-- The preference represented by `m`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
def MEU.pref (m : MEU S Z) (f g : Act S Z) : Prop := m.value g ≤ m.value f

/-- `qE` is the Bayesian conditional of `q` on `E`: it gives the complement of `E` weight
zero and rescales `q` on `E` by `q E`, which is positive.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, `Δ(E)` and the Bayesian conditional `q_E`. -/
def IsBayesConditional (E : Finset S) (q qE : Prior S) : Prop :=
  0 < probOf q E ∧ (∀ s ∉ E, qE.weights s = 0) ∧
    ∀ s ∈ E, qE.weights s * probOf q E = q.weights s

/-- Every prior of `m` gives `E` positive probability: the source's `N(≿)`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
def MEU.IsNonNull (m : MEU S Z) (E : Finset S) : Prop := ∀ q ∈ m.C, 0 < probOf q E

/-- A choice problem: the source's quadruple `(≿, E, g, B)`, with `E` non-null, `B` nonempty
convex and compact as the source's `ℬ` requires, and `g` feasible and optimal in `B`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the set `ℬ` and the set `T` of quadruples. -/
structure Problem (S Z : Type*) [Fintype S] [DecidableEq S] [Fintype Z] where
  /-- The ex ante preference. -/
  m : MEU S Z
  /-- The conditioning event. -/
  E : Finset S
  /-- `E` is non-null. -/
  nonNull : m.IsNonNull E
  /-- The feasible set. -/
  B : Set (Act S Z)
  /-- `B` is nonempty. -/
  B_nonempty : B.Nonempty
  /-- `B` is convex. -/
  B_convex : Convex ℝ (actWeights '' B)
  /-- `B` is compact. -/
  B_compact : IsCompact (actWeights '' B)
  /-- The chosen act. -/
  g : Act S Z
  /-- The chosen act is feasible. -/
  g_mem : g ∈ B
  /-- The chosen act is optimal in `B`. -/
  g_optimal : ∀ f ∈ B, m.pref g f

/-- The priors under which the chosen act beat every feasible act agreeing with it off `E`:
the source's `Q_{E,g,B}`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, the display defining `Q_{E,g,B}`. -/
def Problem.supportingPriors (P : Problem S Z) : Set (Prior S) :=
  {q ∈ P.m.C | ∀ f ∈ P.B, (∀ s ∉ P.E, f s = P.g s) →
    actUtility P.m.u q f ≤ actUtility P.m.u q P.g}

/-- The Bayesian conditionals on `E` of the supporting priors: the source's `Q^E_{E,g,B}`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2. -/
def Problem.conditionedSupportingPriors (P : Problem S Z) : Set (Prior S) :=
  {qE | ∃ q ∈ P.supportingPriors, IsBayesConditional P.E q qE}

/-- An update rule assigns a posterior preference to each choice problem.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, Definition 1. -/
abbrev UpdateRule (S Z : Type*) [Fintype S] [DecidableEq S] [Fintype Z] :=
  Problem S Z → MEU S Z

/-- A *Bayesian* update rule: the posterior keeps the utility index, and its set of priors is
a closed set of Bayesian conditionals of the ex ante priors. Nonemptiness, convexity and
compactness of the posterior set come with `MEU`; closedness is stated here.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, Definition 2 with footnote 9, the class `𝒰^Bayes`. -/
def IsBayesRule (U : UpdateRule S Z) : Prop :=
  ∀ P : Problem S Z,
    (U P).u = P.m.u ∧
      IsClosed (priorWeights '' (U P).C) ∧
      (∀ qE ∈ (U P).C, ∃ q ∈ P.m.C, IsBayesConditional P.E q qE)

/-- **Dynamic consistency.** The chosen act stays optimal after conditioning, among the
feasible acts that agree with it off the event.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, Axiom DC. -/
def IsDynamicallyConsistent (U : UpdateRule S Z) : Prop :=
  ∀ P : Problem S Z, ∀ f ∈ P.B, (∀ s ∉ P.E, f s = P.g s) → (U P).pref P.g f

/-- **Proposition 1 of the source, for a finite state space and a finite prize set.**
A Bayesian update rule is dynamically consistent if and only if, at every choice problem,
some Bayesian conditional of a supporting prior attains the posterior evaluation of the
chosen act:

`Q^E_{E,g,B} ∩ arg min_{q ∈ C_{E,g,B}} ∫ u ∘ g dq ≠ ∅`.

The minimizing set is written out as the posterior priors at which the expected utility of
`g` equals the posterior value of `g`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, Definitions 3–4 and Proposition 1, pp. 268–269. The
source's proof is in its Appendix B.1 and its converse uses the separation argument of its
Lemma 3; neither is stated here. -/
theorem_wanted dynamicallyConsistent_iff_supportingPrior_attains
    (U : UpdateRule S Z) (hU : IsBayesRule U) :
    IsDynamicallyConsistent U ↔
      ∀ P : Problem S Z,
        (P.conditionedSupportingPriors ∩
          {qE ∈ (U P).C | actUtility (U P).u qE P.g = (U P).value P.g}).Nonempty

end WantedExt.Economics.DynamicallyConsistentUpdatingWanted
