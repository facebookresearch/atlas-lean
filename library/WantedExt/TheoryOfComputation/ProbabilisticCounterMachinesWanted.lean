/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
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

abbrev Counters (d : ℕ) := Fin d → ℕ

abbrev Configuration (q d : ℕ) := Fin q × Counters d

abbrev Transition (z o : ℕ) := Fin z ⊕ Fin o

structure ZeroTest (q d : ℕ) where
  source : Fin q
  counter : Fin d
  post : Counters d
  target : Fin q

structure Ordinary (q d : ℕ) where
  source : Fin q
  pre : Counters d
  post : Counters d
  target : Fin q

/-- Natural-number coefficient data for a polynomial with a positive constant term. -/
structure PolynomialWeight (d : ℕ) where
  coefficients : MvPolynomial (Fin d) ℕ
  positiveConstant : 0 < coefficients.constantCoeff

/-- Nonnegative rational-coefficient polynomial data whose constant term is positive and whose
values at natural counter vectors are positive integers. The last field is the representation
certificate needed because pCM weights themselves are positive integers.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§3, notations after Definition 10)][finkel2023decisiveness]. -/
structure RationalPolynomialWeight (d : ℕ) where
  coefficients : MvPolynomial (Fin d) ℚ
  coefficients_nonnegative : ∀ e, 0 ≤ coefficients.coeff e
  positiveConstant : 0 < coefficients.constantCoeff
  evaluatesPositive : ∀ m : Counters d, ∃ w : ℕ+,
    MvPolynomial.eval (fun i ↦ (m i : ℚ)) coefficients = (w : ℚ)

def weightArgument (d z o : ℕ) (t : Transition z o) (m : Counters d) : ℕ :=
  Encodable.encode (t, List.ofFn m)

/-- Finite weight data; polynomial weights have a positive constant term and either natural
coefficients or nonnegative rational coefficients with positive integer values. The program
certificate guarantees termination and positivity on every encoded transition/counter-vector
input. -/
inductive WeightData (d z o : ℕ) where
  | static (constants : Transition z o → ℕ+)
  | polynomial (coefficients : Transition z o → PolynomialWeight d)
  | rationalPolynomial (coefficients : Transition z o → RationalPolynomialWeight d)
  | program (code : Nat.Partrec.Code)
      (returnsPositive : ∀ (t : Transition z o) (m : Counters d),
        ∃ w : ℕ, 0 < w ∧ code.eval (weightArgument d z o t m) = Part.some w)

noncomputable def WeightData.value (d z o : ℕ) (data : WeightData d z o)
    (t : Transition z o) (m : Counters d) : ℕ :=
  match data with
  | .static constants => constants t
  | .polynomial coefficients => MvPolynomial.eval m (coefficients t).coefficients
  | .rationalPolynomial coefficients =>
      ((Classical.choose ((coefficients t).evaluatesPositive m) : ℕ+) : ℕ)
  | .program _ returnsPositive => Classical.choose (returnsPositive t m)

theorem WeightData.value_pos (d z o : ℕ) (data : WeightData d z o)
    (t : Transition z o) (m : Counters d) : 0 < data.value d z o t m := by
  cases data with
  | static constants => simp [WeightData.value]
  | polynomial coefficients =>
      classical
      let p := (coefficients t).coefficients
      have hc : 0 < p.coeff 0 := (coefficients t).positiveConstant
      have hmem : (0 : Fin d →₀ ℕ) ∈ p.support :=
        MvPolynomial.mem_support_iff.mpr (Nat.ne_of_gt hc)
      have hle : p.coeff 0 ≤ MvPolynomial.eval m p := by
        rw [MvPolynomial.eval_eq]
        simpa using (Finset.single_le_sum
          (f := fun e => p.coeff e * ∏ i ∈ e.support, m i ^ e i)
          (fun e _ => Nat.zero_le _) hmem)
      simpa [WeightData.value] using lt_of_lt_of_le hc hle
  | rationalPolynomial coefficients => simp [WeightData.value]
  | program code returnsPositive =>
      simpa [WeightData.value] using (Classical.choose_spec (returnsPositive t m)).1

structure Machine (q d z o : ℕ) where
  zeroTests : Fin z → ZeroTest q d
  ordinary : Fin o → Ordinary q d
  weights : WeightData d z o

noncomputable def Machine.weight (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (m : Counters d) : ℕ :=
  M.weights.value d z o t m

def Enabled (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (c : Configuration q d) : Prop :=
  match t with
  | .inl i => c.1 = (M.zeroTests i).source ∧ c.2 (M.zeroTests i).counter = 0
  | .inr i => c.1 = (M.ordinary i).source ∧ ∀ p, (M.ordinary i).pre p ≤ c.2 p

def successor (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (c : Configuration q d) : Configuration q d :=
  match t with
  | .inl i => ((M.zeroTests i).target, fun p => c.2 p + (M.zeroTests i).post p)
  | .inr i =>
      ((M.ordinary i).target, fun p => c.2 p - (M.ordinary i).pre p + (M.ordinary i).post p)

noncomputable def totalWeight (q d z o : ℕ) (M : Machine q d z o)
    (c : Configuration q d) : ℕ := by
  classical
  exact ∑ t : Transition z o, if Enabled q d z o M t c then M.weight q d z o t c.2 else 0

noncomputable def transitionProbability (q d z o : ℕ) (M : Machine q d z o)
    (c c' : Configuration q d) : ℝ≥0∞ := by
  classical
  exact if ∃ t : Transition z o, Enabled q d z o M t c then
    ∑ t : Transition z o,
      if Enabled q d z o M t c ∧ successor q d z o M t c = c' then
        (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
      else 0
    else if c' = c then 1 else 0

def AssociatedChain (q d z o : ℕ) (M : Machine q d z o) (s₀ : Configuration q d)
    (D : DTMC (Configuration q d) Empty) : Prop :=
  D.initial = s₀ ∧ D.label = (fun _ => ∅) ∧
    ∀ c c', D.transition c c' = transitionProbability q d z o M c c'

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

/-- **The Markov chain of a probabilistic counter machine.** Finite control, counter, and
transition sets are enumerated by `Fin`; zero tests and ordinary transitions have disjoint
indices. Weights are positive computable integers, represented by constants, polynomials with
natural coefficients, polynomials with nonnegative rational coefficients and positive constant term
that evaluate to positive integers, or a program certified to return a positive weight on every
input.

The chain on control/counter configurations uses `transitionProbability`: enabled transitions
fire in proportion to their weights, contributions to the same successor are added, and a
deadlock has a probability-one self-loop. The supplied initial configuration ensures the
state space is nonempty. Empty labels express the source's unlabeled chain.

Source: [A. Finkel, S. Haddad, and L. Ye, *About decisiveness of dynamic probabilistic models*
(§§2–4, Definitions 6 and 11)][finkel2023decisiveness]. -/
def_wanted probabilisticCounterMachineChain (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) :
    {D : DTMC (Configuration q d) Empty // AssociatedChain q d z o M s₀ D}

end Cslib.ProbabilisticCounterMachinesWanted
