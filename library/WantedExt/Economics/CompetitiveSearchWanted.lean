/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Economics.CompetitiveSearchWanted

open MeasureTheory
open scoped ENNReal NNReal

/-- Matching probabilities, continuous on the extended nonnegative reals with their
order topology as in the source, with accounting imposed at finite market tightness. -/
structure Matching where
  agent : ℝ≥0∞ → ℝ≥0
  principal : ℝ≥0∞ → ℝ≥0
  agent_continuous : Continuous agent
  principal_continuous : Continuous principal
  agent_le_one : ∀ θ, agent θ ≤ 1
  principal_le_one : ∀ θ, principal θ ≤ 1
  agent_monotone : Monotone agent
  principal_antitone : Antitone principal
  accounting : ∀ θ : ℝ≥0, agent θ = θ * principal θ
  principal_zero_pos : 0 < principal 0
  principal_top : principal ⊤ = 0
  agent_top_pos : 0 < agent ⊤

/-- A unit population of privately informed agents and identical contract-posting principals. -/
structure Economy (n : ℕ) (Y : Type*) [TopologicalSpace Y] where
  share : Fin n → ℝ≥0
  share_pos : ∀ i, 0 < share i
  share_sum : ∑ i, share i = 1
  cost : ℝ
  cost_pos : 0 < cost
  utility : Fin n → Y → ℝ
  value : Fin n → Y → ℝ
  utility_continuous : ∀ i, Continuous (utility i)
  value_continuous : ∀ i, Continuous (value i)
  matching : Matching

/-- Net payoff of a principal who posts, whether matched or unmatched. -/
def postedPrincipalPayoff {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (E : Economy n Y) (i : Fin n) (outcome : Option Y) : ℝ :=
  match outcome with
  | some y => E.value i y - E.cost
  | none => -E.cost

/-- An agent's payoff, with zero as the unmatched outside option. -/
def agentPayoff {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (E : Economy n Y) (i : Fin n) (outcome : Option Y) : ℝ :=
  match outcome with
  | some y => E.utility i y
  | none => 0

/-- Revelation mechanisms in which truthful reporting is optimal for every type. -/
abbrev Contract (n : ℕ) (Y : Type*) (utility : Fin n → Y → ℝ) :=
  {C : Fin n → Y // ∀ i j, utility i (C j) ≤ utility i (C i)}

/-- Actions that cover posting cost at zero tightness and give nonnegative utility. -/
def viableActions {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (E : Economy n Y) (i : Fin n) : Set Y :=
  {y | E.cost ≤ (E.matching.principal 0 : ℝ) * E.value i y ∧ 0 ≤ E.utility i y}

/-- Monotonicity, local non-satiation, and sorting on the indicated viable-action sets. -/
def standingAssumptions {n : ℕ} {Y : Type*} [MetricSpace Y]
    (E : Economy n Y) : Prop :=
  (∀ y, (∃ i, y ∈ viableActions E i) →
    ∀ i j, i ≤ j → E.value i y ≤ E.value j y) ∧
  (∀ i y, y ∈ viableActions E i → ∀ ε : ℝ, 0 < ε →
    ∃ y', dist y' y < ε ∧ E.value i y < E.value i y' ∧
      ∀ j, j < i → E.utility j y' ≤ E.utility j y) ∧
  (∀ i y, y ∈ viableActions E i → ∀ ε : ℝ, 0 < ε →
    ∃ y', dist y' y < ε ∧
      (∀ j, i ≤ j → E.utility j y < E.utility j y') ∧
      (∀ j, j < i → E.utility j y' < E.utility j y))

/-- Candidate payoffs, posting measure, tightness, and simplex-valued applicant composition. -/
structure SearchCandidate {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (E : Economy n Y) where
  payoff : Fin n → ℝ≥0
  postings : Measure (Contract n Y E.utility)
  tightness : Contract n Y E.utility → ℝ≥0∞
  composition : Contract n Y E.utility → Fin n → ℝ≥0
  composition_sum : ∀ C, ∑ i, composition C i = 1

/-- A type's matching-adjusted utility at a mechanism. -/
def opportunity {n : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (E : Economy n Y) (e : SearchCandidate E) (i : Fin n)
    (C : Contract n Y E.utility) : ℝ :=
  (E.matching.agent (e.tightness C) : ℝ) * E.utility i (C.val i)

/-- Probability that a posting principal meets an agent of the specified type. -/
def principalTypeMatchProbability {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (E : Economy n Y) (e : SearchCandidate E)
    (C : Contract n Y E.utility) (i : Fin n) : ℝ≥0 :=
  E.matching.principal (e.tightness C) * e.composition C i

/-- Expected gross revenue before the posting cost. -/
def grossRevenue {n : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (E : Economy n Y) (e : SearchCandidate E) (C : Contract n Y E.utility) : ℝ :=
  (E.matching.principal (e.tightness C) : ℝ) *
    ∑ i, (e.composition C i : ℝ) * E.value i (C.val i)

/-- Applicant demand per posting, using extended nonnegative division. -/
noncomputable def applicantDemand {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (E : Economy n Y) (e : SearchCandidate E) (i : Fin n)
    (C : Contract n Y E.utility) : ℝ≥0∞ :=
  (e.composition C i : ℝ≥0∞) / e.tightness C

/-- The constraint set of problem (P-i), given the lower-type payoff vector. -/
def recursiveFeasible {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (E : Economy n Y) (U : Fin n → ℝ) (i : Fin n) : Set (ℝ≥0∞ × Y) :=
  {p | E.cost ≤ (E.matching.principal p.1 : ℝ) * E.value i p.2 ∧
    ∀ j, j < i → (E.matching.agent p.1 : ℝ) * E.utility j p.2 ≤ U j}

/-- The objective of problem (P-i). -/
def recursiveObjective {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (E : Economy n Y) (i : Fin n) (p : ℝ≥0∞ × Y) : ℝ :=
  (E.matching.agent p.1 : ℝ) * E.utility i p.2

/-- **Competitive search with adverse selection: equilibrium and recursive problem.**
Construct the two predicates specified below for an economy satisfying A1--A3.
The first is competitive search equilibrium with posted revelation mechanisms; the
second is solution of the recursive problem (P). This definition asserts no existence
or uniqueness of an equilibrium or of a recursive solution.

There are `n > 0` types; `Fin n` index `i` represents source type `i + 1`.
Actions form a nonempty compact metric space with its Borel measurable structure.
Shares are positive and sum to one, posting cost is positive, utilities and values
are continuous, and contracts are incentive compatible. Principal and agent payoffs
are `postedPrincipalPayoff` and `agentPayoff`; the probability of meeting a type is
`principalTypeMatchProbability`. Matching probabilities lie in `[0,1]`,
are respectively nonincreasing and nondecreasing, and satisfy finite-ratio accounting.
Both are continuous on `ℝ≥0∞` with its order topology, as required by the source;
in particular, the agent's probability at infinity is its limit along finite tightness,
and the principal's probability is continuous at zero. At infinity the principal's
probability is zero and the agent's is strictly positive; `∞ * 0` is not used to
define the latter. The principal's probability at zero is positive.

Posted mechanisms are exactly the support of the posting measure. Optimal posted
search is the least upper bound of the posted opportunities together with zero,
so an empty support gives zero without requiring a maximum to be attained.
Market clearing uses the nonnegative extended integral over that support. Demand
is assumed almost everywhere measurable for the restricted posting measure.
Extended division means `0 / 0 = 0`, positive finite demand divided by zero is
infinite, and finite demand divided by infinity is zero. A1 concerns the union of
viable-action sets; the nearby actions in A2 and A3 need not themselves be viable.
For (P-i), feasibility is separate from `IsMaxOn`. Active types are exactly those
with a feasible attained positive maximum, with choices indexed only by that set;
all other payoffs are zero.

Source: V. Guerrieri, R. Shimer and R. Wright, "Adverse selection in competitive
search equilibrium", Econometrica 78(6):1823--1862 (2010),
https://doi.org/10.3982/ECTA8535. Locators refer to the authors' final revision,
May 18, 2010: Sections 2.1--2.2, pp. 6--8 (economy and A1--A3), Definition 4 in
the Appendix, p. 33 (posted mechanisms), Definition 1, p. 10 (contract posting),
and Section 3, p. 12 (problems (P-i) and (P)). -/
def_wanted competitiveSearchEquilibrium_and_recursiveProblem
    (n : ℕ) [NeZero n] (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (E : Economy n Y)
    (hstanding : standingAssumptions E) :
    {predicates : (SearchCandidate E → Prop) ×
        ((Fin n → ℝ) → (active : Set (Fin n)) → (active → ℝ≥0∞ × Y) → Prop) //
      (∀ e, predicates.1 e ↔
        (∀ C, grossRevenue E e C ≤ E.cost) ∧
        (∀ C ∈ e.postings.support, grossRevenue E e C = E.cost) ∧
        (∀ i, IsLUB
          {r : ℝ | r = 0 ∨ ∃ C ∈ e.postings.support, r = opportunity E e i C}
          (e.payoff i : ℝ)) ∧
        (∀ i C, opportunity E e i C ≤ (e.payoff i : ℝ)) ∧
        (∀ i C, e.tightness C < ⊤ → 0 < e.composition C i →
          (e.payoff i : ℝ) = opportunity E e i C) ∧
        (∀ i C, E.utility i (C.val i) < 0 →
          e.tightness C = ⊤ ∨ e.composition C i = 0) ∧
        (∀ i, AEMeasurable (applicantDemand E e i)
          (e.postings.restrict e.postings.support)) ∧
        (∀ i, (∫⁻ C in e.postings.support, applicantDemand E e i C ∂e.postings) ≤
          (E.share i : ℝ≥0∞)) ∧
        (∀ i, 0 < e.payoff i →
          (∫⁻ C in e.postings.support, applicantDemand E e i C ∂e.postings) =
            (E.share i : ℝ≥0∞))) ∧
      (∀ U active choice, predicates.2 U active choice ↔
        (∀ i, i ∈ active ↔ ∃ p ∈ recursiveFeasible E U i,
          IsMaxOn (recursiveObjective E i) (recursiveFeasible E U i) p ∧
            0 < recursiveObjective E i p) ∧
        (∀ i : active,
          choice i ∈ recursiveFeasible E U i.val ∧
          IsMaxOn (recursiveObjective E i.val) (recursiveFeasible E U i.val) (choice i) ∧
          U i.val = recursiveObjective E i.val (choice i)) ∧
        (∀ i, i ∉ active → U i = 0))}

end MathlibExt.Economics.CompetitiveSearchWanted
