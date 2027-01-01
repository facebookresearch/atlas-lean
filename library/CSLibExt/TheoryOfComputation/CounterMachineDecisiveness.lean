/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.TheoryOfComputation.ProbabilisticCounterMachines
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.PartrecCode

/-!
# Decisiveness for countable Markov chains and probabilistic counter machines

The effective family data describe access to targets, reachability and transitions. The machine
classes and decision problems use the same notion of decisiveness on the associated chain.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticCounterMachinesWanted

open Cslib.Probabilistic MeasureTheory
open scoped ENNReal

/-- Some finite path from `s`, possibly of length zero, ends in `A`. -/
def Reaches {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S) (A : Set S) : Prop :=
  ∃ n : ℕ, ∃ p : D.FinitePath s n, p.states (Fin.last n) ∈ A

/-- The paths from `s` that always stay outside `A` but can reach `A` from every visited
state have measure zero. -/
def Decisive {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S) (A : Set S) : Prop :=
  D.pathMeasure s {ω | ∀ n : ℕ, ω.states n ∉ A ∧ Reaches D (ω.states n) A} = 0

theorem decisive_iff_ae_eventually {S AP : Type*} [Countable S]
    (D : DTMC S AP) (s : S) (A : Set S) :
    Decisive D s A ↔
      ∀ᵐ ω ∂D.pathMeasure s, ∃ n : ℕ, ω.states n ∈ A ∨ ¬ Reaches D (ω.states n) A := by
  rw [Decisive, ae_iff]
  simp only [not_exists, not_or, not_not]

/-- The event that a path eventually reaches a target set. -/
def reachabilityEvent {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S)
    (A : Set S) : Set (D.InfinitePath s) :=
  {ω | ∃ n : ℕ, ω.states n ∈ A}

/-- The probability that a path from `s` eventually reaches `A`. -/
noncomputable def reachabilityProbability {S AP : Type*} [Countable S]
    (D : DTMC S AP) (s : S) (A : Set S) : ℝ≥0∞ :=
  D.pathMeasure s (reachabilityEvent D s A)

/-- A code `(a, b)` for the nonnegative rational number `a / (b + 1)`. -/
abbrev NonnegativeRationalCode := ℕ × ℕ

/-- The nonnegative rational represented by a numerator and a predecessor of its denominator. -/
def NonnegativeRationalCode.value (r : NonnegativeRationalCode) : ℚ :=
  (r.1 : ℚ) / (r.2 + 1 : ℕ)

/-- Uniform effective data used by finite exploration of a family of countable Markov
chains: decidable target membership and reachability, a computable finite successor list, and exact
computable rational transition probabilities agreeing with each chain.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§2.1, Definition 1; §2.2, Algorithm 1)][finkel2023decisiveness];
[P. A. Abdulla, N. Ben Henda, and R. Mayr, *Decisive Markov Chains*
(§7, Algorithm 1)][abdulla2007decisive]. -/
structure EffectiveReachabilityFamilyData {ι S AP : Type*} [Countable S] [Primcodable ι]
    [Primcodable S] (D : ι → DTMC S AP) (A : ι → Set S) where
  /-- The Boolean test for membership of a state in the indexed target set. -/
  target : ι × S → Bool
  target_computable : Computable target
  mem_target_iff : ∀ i s, target (i, s) = true ↔ s ∈ A i
  /-- A list with exactly the positive-probability successors as members; repeats are allowed. -/
  successors : ι × S → List S
  successors_computable : Computable successors
  mem_successors_iff : ∀ i s t, t ∈ successors (i, s) ↔ 0 < (D i).transition s t
  /-- The rational code for the probability of moving from the given state to the next one. -/
  probability : (ι × S) × S → NonnegativeRationalCode
  probability_computable : Computable probability
  probability_eq : ∀ i s t,
    ENNReal.ofReal ((probability ((i, s), t)).value : ℝ) = (D i).transition s t
  /-- The Boolean test for existence of a finite path to the indexed target. -/
  canReach : ι × S → Bool
  canReach_computable : Computable canReach
  canReach_iff : ∀ i s, canReach (i, s) = true ↔ Reaches (D i) s (A i)

/-- Each transition has a positive integer weight independent of all counter values. -/
def IsStatic (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ w : ℕ+, ∀ m : Counters d, M.weight q d z o t m = w

/-- For each transition, a polynomial with natural coefficients and positive constant term
evaluates to the transition weight at every counter vector. -/
def IsNatPolynomial (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ p : MvPolynomial (Fin d) ℕ,
    0 < p.constantCoeff ∧
      ∀ m : Counters d, M.weight q d z o t m = MvPolynomial.eval m p

/-- The source's polynomial-weight class. Each positive integer weight is the evaluation of a
multivariate rational polynomial whose coefficients are nonnegative and whose constant term is
positive.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§3, notations after Definition 10)][finkel2023decisiveness]. -/
def IsPolynomial (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ p : MvPolynomial (Fin d) ℚ,
    (∀ e, 0 ≤ p.coeff e) ∧ 0 < p.constantCoeff ∧
      ∀ m : Counters d,
        (M.weight q d z o t m : ℚ) = MvPolynomial.eval (fun i ↦ (m i : ℚ)) p

/-- Every ordinary transition of the one-counter machine has `pre 0 = 1` and `post 0 ≤ 2`. -/
def IsSafeOneCounter (q z o : ℕ) (M : Machine q 1 z o) : Prop :=
  ∀ i : Fin o, (M.ordinary i).pre 0 = 1 ∧ (M.ordinary i).post 0 ≤ 2

/-- There exists a chain associated with `M` and `s₀` that is decisive from `s₀` for `A`. -/
noncomputable def DecisivenessProblem (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) (A : Set (Configuration q d)) : Prop :=
  ∃ D : DTMC (Configuration q d) Empty, AssociatedChain q d z o M s₀ D ∧ Decisive D s₀ A

/-- A probabilistic counter machine with an initial configuration and a finite list of
target configurations. -/
structure FiniteTargetInput where
  /-- The number of control states. -/
  controls : ℕ
  /-- The number of counters. -/
  counters : ℕ
  /-- The number of zero-test transitions. -/
  zeroTests : ℕ
  /-- The number of ordinary transitions. -/
  ordinary : ℕ
  /-- The machine with the specified numbers of states, counters and transitions. -/
  machine : Machine controls counters zeroTests ordinary
  /-- The initial configuration of the machine. -/
  initial : Configuration controls counters
  /-- The list of target configurations. -/
  target : List (Configuration controls counters)

/-- An associated chain is decisive from the initial configuration for the set of
configurations in the target list. -/
noncomputable def FiniteTargetInput.answer (I : FiniteTargetInput) : Prop :=
  DecisivenessProblem I.controls I.counters I.zeroTests I.ordinary I.machine I.initial
    {c | c ∈ I.target}

end Cslib.ProbabilisticCounterMachinesWanted
