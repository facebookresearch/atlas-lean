/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.MarkovChainConstruction

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.MarkovChainConstruction

namespace MarkovChain

abbrev DriftFunction (X : Type*) [MeasurableSpace X] :=
  {V : X → ℝ≥0∞ // Measurable V ∧ ∀ x, 1 ≤ V x}

structure IrreducibilityPetiteSetsAperiodicity (X : Type*) [MeasurableSpace X] where
  hittingProbability : X → Set X → ℝ≥0∞
  phiIrreducible : Measure X → Prop
  maximalIrreducibilityMeasure : Measure X → Prop
  psiIrreducible : Measure X → Prop
  positiveSets : Measure X → Set (Set X)
  small : Measure X → Set X → Prop
  petite : Measure X → Set X → Prop
  cycle : Measure X → (d : ℕ) → (Fin d → Set X) → Prop
  period : Measure X → ℕ → Prop
  aperiodic : Measure X → Prop
  invariantProbability : Measure X → Prop
  positiveRecurrent : Measure X → Prop
  drift : DriftFunction X → X → Option EReal
  returnTime : {C : Set X // MeasurableSet C} → (ℕ → X) → WithTop ℕ

/-- **Irreducibility, petite sets and aperiodicity.** For a Markov kernel `P`, the
bundled definitions have the formulas below: `L(x, A)` is the probability of a visit
at some time `n ≥ 1`; nonzero `φ` is an irreducibility measure exactly when every
measurable `φ`-positive set has positive `L(x, A)` from every `x`. A maximal measure
`ψ` is a probability irreducibility measure for which nonzero `φ'` is irreducible
exactly when `φ' ≪ ψ`; `ψ`-irreducibility also requires an irreducibility measure
to exist, and the positive sets are the measurable `ψ`-positive sets.

A measurable set is `ν`-small when `ν ≠ 0` and `ν ≤ P^m(x, ·)` on the set for some
`m ≥ 1`, and `ν`-petite when `ν ≠ 0` and `ν ≤ ∑ n, a(n) P^n(x, ·)` there for some
probability mass function on `ℕ`. For a `ψ`-irreducible chain (the cycle predicate
requires `ψ`-irreducibility), cycles have positive length, disjoint measurable sets,
cyclic transitions of probability one, and a `ψ`-full union. The period predicate
says its argument is the greatest cycle length; aperiodicity means it holds at one.
Both predicates therefore require `ψ`-irreducibility. This defines the period
without asserting maximal-cycle existence.

Invariant probabilities satisfy `π.bind P = π`; positive recurrence means
`ψ`-irreducibility and existence of an invariant probability. For measurable
`V : X → [1, ∞]`, drift is the signed extended difference `∫ P(x, dy) V(y) - V(x)`,
represented by `none` only for `∞ - ∞`. Return time is the first visit at time
`n ≥ 1`, with value `⊤` if there is no visit. All set predicates require
measurability. Cyclic indices use `Fin d`, starting at zero.

Source: S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*,
Springer, 1993, https://doi.org/10.1007/978-1-4471-3267-7, authors' September 2005
online edition http://probability.ca/MT, §4.2, §§5.2 and 5.5.2, §5.4.3,
and Chapters 10 and 14–15. -/
def_wanted irreducibilityPetiteSetsAperiodicity (X : Type*) [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] :
    {N : IrreducibilityPetiteSetsAperiodicity X //
      (∀ x A, N.hittingProbability x A =
        markovChainMeasure P (Measure.dirac x)
          {ω | ∃ n : ℕ, 1 ≤ n ∧ ω n ∈ A}) ∧
      (∀ φ, N.phiIrreducible φ ↔ φ ≠ 0 ∧
        ∀ A, MeasurableSet A → 0 < φ A → ∀ x, 0 < N.hittingProbability x A) ∧
      (∀ ψ, N.maximalIrreducibilityMeasure ψ ↔ IsProbabilityMeasure ψ ∧
        N.phiIrreducible ψ ∧
        ∀ φ', φ' ≠ 0 → (N.phiIrreducible φ' ↔ φ'.AbsolutelyContinuous ψ)) ∧
      (∀ ψ, N.psiIrreducible ψ ↔
        (∃ φ, N.phiIrreducible φ) ∧ N.maximalIrreducibilityMeasure ψ) ∧
      (∀ ψ, N.positiveSets ψ = {A | MeasurableSet A ∧ 0 < ψ A}) ∧
      (∀ ν C, N.small ν C ↔ MeasurableSet C ∧ ν ≠ 0 ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ C, ν ≤ (P ^ m) x) ∧
      (∀ ν C, N.petite ν C ↔ MeasurableSet C ∧ ν ≠ 0 ∧
        ∃ a : PMF ℕ, ∀ x ∈ C, ν ≤ Measure.sum (fun n => a n • (P ^ n) x)) ∧
      (∀ ψ d D, N.cycle ψ d D ↔ N.psiIrreducible ψ ∧ 0 < d ∧
        (∀ i, MeasurableSet (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
        (∀ i x, x ∈ D i →
          P x (D ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1) ∧
        ψ (⋃ i, D i)ᶜ = 0) ∧
      (∀ ψ d, N.period ψ d ↔ IsGreatest {e : ℕ | ∃ D, N.cycle ψ e D} d) ∧
      (∀ ψ, N.aperiodic ψ ↔ N.period ψ 1) ∧
      (∀ π, N.invariantProbability π ↔ IsProbabilityMeasure π ∧ Kernel.Invariant P π) ∧
      (∀ ψ, N.positiveRecurrent ψ ↔ N.psiIrreducible ψ ∧
        ∃ π, N.invariantProbability π) ∧
      (∀ V x, N.drift V x =
        if (∫⁻ y, V.val y ∂P x) = ∞ ∧ V.val x = ∞ then none
        else some (((∫⁻ y, V.val y ∂P x) : EReal) - (V.val x : EReal))) ∧
      (∀ C, N.returnTime C =
        hittingAfter (fun n (ω : ℕ → X) => ω n) C.val 1)}

end MarkovChain
