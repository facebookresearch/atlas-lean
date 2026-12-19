/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.PartrecCode

/-!
# Probabilistic counter machines and their Markov chains

A probabilistic counter machine has finite sets of control states, counters, zero-test transitions,
and ordinary transitions, together with a positive computable weight for each transition and
counter vector. In each configuration, enabled transitions fire with probabilities proportional to
their weights, summing over transitions that reach the same successor configuration; a deadlock
configuration transitions to itself with probability one.

## Main definitions

* `Cslib.ProbabilisticCounterMachinesWanted.Machine`: a probabilistic counter machine with finite
  control, counter, and transition sets and positive computable weight data.
* `Cslib.ProbabilisticCounterMachinesWanted.transitionProbability`: the one-step transition
  probability kernel on configurations.
* `Cslib.ProbabilisticCounterMachinesWanted.AssociatedChain`: the specification of the unlabeled
  discrete-time Markov chain associated with a probabilistic counter machine and initial state.
* `Cslib.ProbabilisticCounterMachinesWanted.probabilisticCounterMachineChain`: construction of the
  associated discrete-time Markov chain of a probabilistic counter machine.

## Main results

* `Cslib.ProbabilisticCounterMachinesWanted.totalWeight_pos`: when at least one transition is
  enabled at a configuration, the total enabled weight is strictly positive.
* `Cslib.ProbabilisticCounterMachinesWanted.hasSum_transitionProbability`: at every configuration,
  the one-step transition probabilities sum to `1`.
* `Cslib.ProbabilisticCounterMachinesWanted.AssociatedChain.unique`: the associated discrete-time
  Markov chain of a probabilistic counter machine and initial configuration is unique.

## References

* [A. Finkel, S. Haddad, and L. Ye, *About Decisiveness of Dynamic Probabilistic Models*
  (§3, Definitions 10 and 11, pp. 14:7–14:8)][finkel2023decisiveness].
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticCounterMachinesWanted

open Cslib.Probabilistic
open scoped ENNReal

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

-- When at least one transition is enabled at a configuration, the total enabled weight is
-- strictly positive.
theorem totalWeight_pos (q d z o : ℕ) (M : Machine q d z o) (c : Configuration q d)
    (h : ∃ t : Transition z o, Enabled q d z o M t c) :
    0 < totalWeight q d z o M c := by
  classical
  rcases h with ⟨t, ht⟩
  unfold totalWeight
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun t => if Enabled q d z o M t c then M.weight q d z o t c.2 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  simp only [ht, ite_true]
  exact WeightData.value_pos d z o M.weights t c.2

-- At every configuration, the one-step transition probabilities of a probabilistic counter
-- machine sum to `1`.
theorem hasSum_transitionProbability (q d z o : ℕ) (M : Machine q d z o)
    (c : Configuration q d) :
    HasSum (transitionProbability q d z o M c) 1 := by
  classical
  unfold transitionProbability
  split_ifs with h
  · have hW_pos : 0 < totalWeight q d z o M c := totalWeight_pos q d z o M c h
    have hW_ne_zero : (totalWeight q d z o M c : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hW_pos.ne'
    have hW_ne_top : (totalWeight q d z o M c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : HasSum
        (fun c' : Configuration q d =>
          ∑ t : Transition z o,
            if Enabled q d z o M t c ∧ successor q d z o M t c = c' then
              (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
            else 0)
        (∑ t : Transition z o,
          if Enabled q d z o M t c then
            (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
          else 0) := by
      refine hasSum_sum fun t _ => ?_
      by_cases ht : Enabled q d z o M t c
      · simp only [ht, true_and, ite_true]
        refine (hasSum_ite_eq (successor q d z o M t c)
          ((M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞))).congr_fun ?_
        intro c'
        by_cases hc' : c' = successor q d z o M t c
        · subst hc'
          simp
        · simp [hc', Ne.symm hc']
      · simp only [ht, false_and, ite_false]
        exact hasSum_zero
    convert hsum using 1
    have htotal :
        (∑ t : Transition z o,
          if Enabled q d z o M t c then
            (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
          else 0) =
        (totalWeight q d z o M c : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞) := by
      have hterm :
          (∑ t : Transition z o,
            if Enabled q d z o M t c then
              (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
            else 0) =
          (∑ t : Transition z o,
            if Enabled q d z o M t c then (M.weight q d z o t c.2 : ℝ≥0∞) else 0) *
            (totalWeight q d z o M c : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp [div_eq_mul_inv]
      rw [hterm, div_eq_mul_inv]
      congr 1
      unfold totalWeight
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [htotal, ENNReal.div_self hW_ne_zero hW_ne_top]
  · exact hasSum_ite_eq c 1

-- An associated Markov chain of a probabilistic counter machine is uniquely determined.
theorem AssociatedChain.unique {q d z o : ℕ} {M : Machine q d z o} {s₀ : Configuration q d}
    {D₁ D₂ : DTMC (Configuration q d) Empty}
    (h₁ : AssociatedChain q d z o M s₀ D₁) (h₂ : AssociatedChain q d z o M s₀ D₂) :
    D₁ = D₂ := by
  rcases D₁ with ⟨init₁, trans₁, lab₁⟩
  rcases D₂ with ⟨init₂, trans₂, lab₂⟩
  rcases h₁ with ⟨rfl, rfl, ht₁⟩
  rcases h₂ with ⟨hinit, hlab, ht₂⟩
  subst hinit
  subst hlab
  congr 1
  funext c
  exact PMF.ext fun c' => (ht₁ c c').trans (ht₂ c c').symm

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
noncomputable def probabilisticCounterMachineChain (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) :
    {D : DTMC (Configuration q d) Empty // AssociatedChain q d z o M s₀ D} :=
  ⟨{ initial := s₀
     transition := fun c =>
       ⟨transitionProbability q d z o M c, hasSum_transitionProbability q d z o M c⟩
     label := fun _ => ∅ },
    ⟨rfl, rfl, fun _ _ => rfl⟩⟩

-- Supporting types, projections, and helper definitions without standalone docstrings.
attribute [nolint docBlame]
  Counters Configuration Transition ZeroTest ZeroTest.source ZeroTest.counter ZeroTest.post
  ZeroTest.target Ordinary Ordinary.source Ordinary.pre Ordinary.post Ordinary.target
  PolynomialWeight.coefficients RationalPolynomialWeight.coefficients weightArgument
  WeightData.value Machine Machine.zeroTests Machine.ordinary Machine.weights Machine.weight
  Enabled successor totalWeight transitionProbability AssociatedChain

end Cslib.ProbabilisticCounterMachinesWanted
