/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.TheoryOfComputation.ProbabilisticCounterMachines
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.PartrecCode

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticCounterMachinesWanted

open Cslib.Probabilistic MeasureTheory
open scoped ENNReal

def Reaches {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S) (A : Set S) : Prop :=
  ∃ n : ℕ, ∃ p : D.FinitePath s n, p.states (Fin.last n) ∈ A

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
  target : ι × S → Bool
  target_computable : Computable target
  mem_target_iff : ∀ i s, target (i, s) = true ↔ s ∈ A i
  successors : ι × S → List S
  successors_computable : Computable successors
  mem_successors_iff : ∀ i s t, t ∈ successors (i, s) ↔ 0 < (D i).transition s t
  probability : (ι × S) × S → NonnegativeRationalCode
  probability_computable : Computable probability
  probability_eq : ∀ i s t,
    ENNReal.ofReal ((probability ((i, s), t)).value : ℝ) = (D i).transition s t
  canReach : ι × S → Bool
  canReach_computable : Computable canReach
  canReach_iff : ∀ i s, canReach (i, s) = true ↔ Reaches (D i) s (A i)

/-- **Uniform finite exploration approximates decisive reachability.** Take a family of countable
Markov chains and target sets, indexed by a computably encoded type, with uniformly decidable
target membership and reachability, computable finite successor lists, and exact computable
rational transition probabilities. One partial computable procedure takes an index, an initial
state and a positive rational precision. Whenever the indexed chain is decisive with respect to
that initial state and the indexed target, the procedure halts with rational lower and upper
bounds, at most the precision apart, on the probability of eventually reaching the target from
that state. It need not halt on other inputs.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§2.2, Proposition 7 and Algorithm 1)][finkel2023decisiveness];
[P. A. Abdulla, N. Ben Henda, and R. Mayr, *Decisive Markov Chains*
(§7, Algorithm 1 and Lemmas 7.1–7.2)][abdulla2007decisive]. -/
def_wanted decisiveReachabilityApproximation {ι S AP : Type*} [Countable S] [Primcodable ι]
    [Primcodable S] (D : ι → DTMC S AP) (A : ι → Set S)
    (effective : EffectiveReachabilityFamilyData D A) :
    {approx : (ι × S) → NonnegativeRationalCode →.
        NonnegativeRationalCode × NonnegativeRationalCode //
      Partrec₂ approx ∧ ∀ i s ε, Decisive (D i) s (A i) → 0 < ε.value →
        ∃ bounds, approx (i, s) ε = Part.some bounds ∧
          let low := bounds.1.value
          let up := bounds.2.value
          low ≤ up ∧ ENNReal.ofReal (low : ℝ) ≤ reachabilityProbability (D i) s (A i) ∧
            reachabilityProbability (D i) s (A i) ≤ ENNReal.ofReal (up : ℝ) ∧
            up - low ≤ ε.value}

def IsStatic (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ w : ℕ+, ∀ m : Counters d, M.weight q d z o t m = w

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

def IsSafeOneCounter (q z o : ℕ) (M : Machine q 1 z o) : Prop :=
  ∀ i : Fin o, (M.ordinary i).pre 0 = 1 ∧ (M.ordinary i).post 0 ≤ 2

noncomputable def DecisivenessProblem (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) (A : Set (Configuration q d)) : Prop :=
  ∃ D : DTMC (Configuration q d) Empty, AssociatedChain q d z o M s₀ D ∧ Decisive D s₀ A

structure FiniteTargetInput where
  controls : ℕ
  counters : ℕ
  zeroTests : ℕ
  ordinary : ℕ
  machine : Machine controls counters zeroTests ordinary
  initial : Configuration controls counters
  target : List (Configuration controls counters)

noncomputable def FiniteTargetInput.answer (I : FiniteTargetInput) : Prop :=
  DecisivenessProblem I.controls I.counters I.zeroTests I.ordinary I.machine I.initial
    {c | c ∈ I.target}

end Cslib.ProbabilisticCounterMachinesWanted
